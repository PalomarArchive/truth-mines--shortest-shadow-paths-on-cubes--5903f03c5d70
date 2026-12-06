module

public import ShortestShadowPathsOnCubes.ChallengeDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {X : Type*} {S : Set X}

theorem single_winner {f : X → ℝ} {x : X} :
    winners S f = {x} ↔ x ∈ S ∧ ∀ y ∈ S, y ≠ x → f y < f x := by
  constructor
  · intro h
    have H : x ∈ winners S f := h.symm ▸ Set.mem_singleton x
    refine ⟨H.1, fun y hy hne => lt_of_le_of_ne (H.2 y hy) ?_⟩
    intro he
    have : y ∈ winners S f := ⟨hy, fun z hz => (H.2 z hz).trans_eq he.symm⟩
    rw [h] at this
    exact hne this
  · rintro ⟨hx, h⟩
    ext y
    change (y ∈ S ∧ ∀ z ∈ S, f z ≤ f y) ↔ y = x
    constructor
    · rintro ⟨hy, H⟩
      by_contra hn
      exact (h y hy hn).not_ge (H x hx)
    · rintro rfl
      refine ⟨hx, fun z hz => ?_⟩
      by_cases he : z = y
      · simp [he]
      · exact (h z hz he).le

theorem winner_exists [Finite X] {S : Set X} (hs : S.Nonempty) (f : X → ℝ) :
    (winners S f).Nonempty := by
  classical
  let s := S.toFinite.toFinset
  obtain ⟨z, hz, H⟩ := s.exists_max_image f (by simpa [s] using hs)
  exact ⟨z, by simpa [s] using hz, fun y hy => H y (by simpa [s] using hy)⟩

theorem finite_majorant [Fintype X] (f : X → ℝ) : ∃ M : ℝ, ∀ x, f x < M := by
  classical
  refine ⟨(∑ x, |f x|) + 1, fun x => ?_⟩
  have h : |f x| ≤ ∑ y, |f y| :=
    Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  linarith [le_abs_self (f x)]

/-- Positivity of an affine function at both ends suffices on a closed interval. -/
theorem affine_compare {x y z w a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (A : x + a*y < z + a*w) (B : x + b*y < z + b*w) : x + t*y < z + t*w := by
  rcases le_total y w with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

/-- Add an exposing functional with a common coefficient. Every point in its exposed set
strictly beats every point outside throughout an entire bounded parameter interval. -/
theorem finite_tilt [Fintype X] (n f g : X → ℝ) (T : ℝ) :
    ∃ M : ℝ, ∀ x y, n y < n x → ∀ t, 0 ≤ t → t ≤ T →
      f y + M*n y + t*g y < f x + M*n x + t*g x := by
  obtain ⟨M,hM⟩ := finite_majorant (fun p : X × X =>
    max ((f p.2-f p.1)/(n p.1-n p.2))
      ((f p.2+T*g p.2-(f p.1+T*g p.1))/(n p.1-n p.2)))
  refine ⟨M, fun x y h t ht hT => affine_compare ht hT ?_ ?_⟩
  · have H := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_left _ _).trans_lt (hM (x,y)))
    linarith only [H]
  · have H := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt (hM (x,y)))
    linarith only [H]

/-- An exposed face of an exposed face is exposed in the full polytope. -/
theorem expose_inside {d : ℕ} (P : Cube d) {S : Set (Vertex d)} (hs : S.Nonempty)
    {n : Objective d} (hn : winners Set.univ (fun x => n (P.point x)) = S)
    (f : Objective d) : ∃ a : Objective d,
      winners Set.univ (fun x => a (P.point x)) = winners S (fun x => f (P.point x)) := by
  let N := fun x => n (P.point x)
  have top (x) (hx : x ∈ S) : ∀ y, N y ≤ N x := fun y =>
    (show x ∈ winners Set.univ N from hn.symm ▸ hx).2 y trivial
  have strict (x) (hx : x ∈ S) (y) (hy : y ∉ S) : N y < N x := by
    refine lt_of_le_of_ne (top x hx y) ?_
    intro eq
    exact hy (hn ▸ (show y ∈ winners Set.univ N from
      ⟨trivial, fun z _ => (top x hx z).trans_eq eq.symm⟩))
  obtain ⟨M,H⟩ := finite_tilt N (fun x => f (P.point x)) (fun _ => 0) 0
  have sep x hx y hy := H x y (strict x hx y hy) 0 le_rfl le_rfl
  refine ⟨f + M • n, ?_⟩
  ext x
  change (_ ∧ ∀ y, _ → f (P.point y) + M*N y ≤ f (P.point x) + M*N x) ↔ _
  constructor
  · rintro ⟨_, h⟩
    have hx : x ∈ S := by
      by_contra ho
      obtain ⟨y,hy⟩ := hs
      have := sep y hy x ho
      linarith [h y trivial]
    refine ⟨hx, fun y hy => ?_⟩
    have eq := le_antisymm (top x hx y) (top y hy x)
    simpa only [eq, add_le_add_iff_right] using h y trivial
  · rintro ⟨hx, h⟩
    refine ⟨trivial, fun y _ => ?_⟩
    by_cases hy : y ∈ S
    · exact add_le_add (h y hy) (by rw [le_antisymm (top x hx y) (top y hy x)])
    · have := sep x hx y hy
      linarith

end ShortestShadowPathsOnCubes
