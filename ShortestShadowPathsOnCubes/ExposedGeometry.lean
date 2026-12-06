module

public import ShortestShadowPathsOnCubes.CubicalFaces

@[expose] public section

namespace ShortestShadowPathsOnCubes

/-- Vertex argmax recovers the entire maximizing face of the actual convex hull,
including every point of each maximizing edge. -/
theorem maximizing_face {d : ℕ} (P : Cube d) (a : Objective d) :
    winners P.body a = convexHull ℝ (P.point '' winners Set.univ (fun x => a (P.point x))) := by
  classical
  let F := winners Set.univ (fun x => a (P.point x))
  let K := convexHull ℝ (P.point '' F)
  obtain ⟨u,hu⟩ := winner_exists (S := (Set.univ : Set (Vertex d)))
    ⟨fun _ => false,trivial⟩ (fun x => a (P.point x))
  let m := a (P.point u)
  have bound x : a (P.point x) ≤ m := hu.2 x trivial
  have inF x : x ∈ F ↔ a (P.point x) = m :=
    ⟨fun h => le_antisymm (bound x) (h.2 u trivial),fun h => ⟨trivial,fun y _ => (bound y).trans_eq h.symm⟩⟩
  let C : Set (Space d) := {z | a z ≤ m ∧ (a z = m → z ∈ K)}
  have gen : Set.range P.point ⊆ C := by
    rintro _ ⟨x,rfl⟩
    exact ⟨bound x,fun h => subset_convexHull ℝ _ ⟨x,(inF x).mpr h,rfl⟩⟩
  have cv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst
    change a x ≤ m ∧ _ at hx
    change a y ≤ m ∧ _ at hy
    change a (s • x + t • y) ≤ m ∧ _
    have lin : a (s • x + t • y) = s*a x + t*a y := by simp
    rw [lin]
    have eq : s*m+t*m = m := by rw [← add_mul,hst,one_mul]
    refine ⟨(add_le_add (mul_le_mul_of_nonneg_left hx.1 hs)
      (mul_le_mul_of_nonneg_left hy.1 ht)).trans_eq eq,?_⟩
    intro h
    rcases hs.eq_or_lt with rfl | hs
    · have : t = 1 := by linarith
      subst t
      simpa using hy.2 (by simpa using h)
    rcases ht.eq_or_lt with rfl | ht
    · have : s = 1 := by linarith
      subst s
      simpa using hx.2 (by simpa using h)
    have ex : a x = m := by
      apply le_antisymm hx.1
      by_contra! lo
      nlinarith [mul_lt_mul_of_pos_left lo hs,mul_le_mul_of_nonneg_left hy.1 ht.le]
    have ey : a y = m := by
      apply le_antisymm hy.1
      by_contra! lo
      nlinarith [mul_lt_mul_of_pos_left lo ht,mul_le_mul_of_nonneg_left hx.1 hs.le]
    exact convex_convexHull ℝ _ (hx.2 ex) (hy.2 ey) hs.le ht.le hst
  have bodyC : P.body ⊆ C := convexHull_min gen cv
  have KB : K ⊆ P.body := convexHull_mono (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  have level : K ⊆ {z | a z = m} := by
    apply convexHull_min
    · rintro _ ⟨x,hx,rfl⟩
      exact (inF x).mp hx
    · intro x hx y hy s t _ _ hst
      change a x = m at hx
      change a y = m at hy
      change a (s • x + t • y) = m
      simp [hx,hy,← add_mul,hst]
  ext z
  constructor
  · rintro ⟨hz,h⟩
    exact (bodyC hz).2 (le_antisymm (bodyC hz).1 (h _ (subset_convexHull ℝ _ ⟨u,rfl⟩)))
  · intro hz
    exact ⟨KB hz,fun y hy => (bodyC hy).1.trans_eq (level hz).symm⟩

end ShortestShadowPathsOnCubes
