module

public import ShortestShadowPathsOnCubes.Windows
public import ShortestShadowPathsOnCubes.CubicalFaces

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {P : Cube d} {A S : Set (Vertex d)} {w c : Objective d}
    {u x y : Vertex d} {l : List (Fin d)}

/-- Retain a prescribed finite prefix on an exposed subface of a larger face by
a single change of the initial objective. The target objective is fixed. -/
theorem lift_prefix (hSA : S ⊆ A) (hs : S.Nonempty)
    (hex : ∃ n : Objective d, winners Set.univ (fun z => n (P.point z)) = S)
    (h : Shadows P S w c u x l) :
    ∃ w' T, 0 ≤ T ∧ Trace (fun t => winners A (pencil P w' c t)) 0 T u x l := by
  obtain ⟨T,hT,run,_⟩ := h
  obtain ⟨n,hn⟩ := hex
  let N := fun z => n (P.point z)
  have top z (hz : z ∈ S) (v) : N v ≤ N z :=
    (show z ∈ winners Set.univ N from hn.symm ▸ hz).2 v trivial
  have strict z (hz : z ∈ S) v (hv : v ∉ S) : N v < N z := by
    refine lt_of_le_of_ne (top z hz v) ?_
    intro eq
    exact hv (hn ▸ (show v ∈ winners Set.univ N from
      ⟨trivial, fun a _ => (top z hz a).trans_eq eq.symm⟩))
  obtain ⟨M,HM⟩ := finite_tilt N (fun z => w (P.point z)) (fun z => c (P.point z)) T
  let w' := w + M • n
  refine ⟨w',T,hT,run.transfer ?_⟩
  intro t h₀ h₁
  have score (v) : pencil P w' c t v = pencil P w c t v + M*N v := by
    change w _ + M*N v + t*c _ = w _ + t*c _ + M*N v
    ring
  have sep z hz v hv : pencil P w' c t v < pencil P w' c t z :=
    HM z v (strict z hz v hv) t h₀ h₁
  ext z
  constructor
  · rintro ⟨hz,H⟩
    refine ⟨hSA hz,fun v _ => ?_⟩
    by_cases hv : v ∈ S
    · rw [score, score, le_antisymm (top z hz v) (top v hv z)]
      exact add_le_add (H v hv) le_rfl
    · exact (sep z hz v hv).le
  · rintro ⟨_,H⟩
    have hz : z ∈ S := by
      by_contra h
      obtain ⟨v,hv⟩ := hs
      exact (sep v hv z h).not_ge (H v (hSA hv))
    refine ⟨hz,fun v hv => ?_⟩
    have e := H v (hSA hv)
    rwa [score, score, le_antisymm (top z hz v) (top v hv z), add_le_add_iff_right] at e

theorem stable_from {T : ℝ} (h : winners A (pencil P w c T) = {x})
    (hmax : ∀ z ∈ A, c (P.point z) ≤ c (P.point x)) :
    ∀ t, T ≤ t → winners A (pencil P w c t) = {x} := by
  obtain ⟨hx,h⟩ := single_winner.mp h
  intro t ht
  refine single_winner.mpr ⟨hx, fun z hz hne => ?_⟩
  have s := h z hz hne
  unfold pencil at s ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hmax z hz))]

theorem append_runner {T : ℝ} {i : Fin d}
    (hT : 0 ≤ T) (run : Trace (fun t => winners A (pencil P w c t)) 0 T u x l)
    (hy : y ∈ A) (edge : Flip i x y) (lt : c (P.point x) < c (P.point y))
    (second : ∀ z ∈ A, z ≠ y → c (P.point z) ≤ c (P.point x)) :
    Shadows P A w c u y (l ++ [i]) := by
  obtain ⟨hx,h⟩ := single_winner.mp run.terminal
  let f := fun z => w (P.point z)
  let g := fun z => c (P.point z)
  have dpos : 0 < g y - g x := sub_pos.mpr lt
  let B := max T ((f x-f y)/(g y-g x)) + 1
  have hTB : T ≤ B := by dsimp [B]; linarith [le_max_left T ((f x-f y)/(g y-g x))]
  have hB : (f x-f y)/(g y-g x) < B := by
    dsimp [B]; linarith [le_max_right T ((f x-f y)/(g y-g x))]
  have ne : y ≠ x := fun e => edge.1 (congrFun e.symm i)
  have step : Trace (fun t => winners A (pencil P w c t)) T B x y [i] := by
    apply crossing (f := f) (g := g) edge hx hy hTB (h y hy ne)
    · have := (div_lt_iff₀ dpos).mp hB
      linarith only [this]
    · intro t hₜ _ z hz hzx hzy
      apply lt_of_lt_of_le _ (le_max_left _ _)
      have old : f z+T*g z < f x+T*g x := h z hz hzx
      have slope : g z ≤ g x := second z hz hzy
      nlinarith [mul_nonneg (sub_nonneg.mpr hₜ) (sub_nonneg.mpr slope)]
  refine ⟨B,hT.trans hTB,run.join step,stable_from step.terminal ?_⟩
  intro z hz
  by_cases e : z = y
  · simp [e]
  · exact (second z hz e).trans lt.le

end ShortestShadowPathsOnCubes
