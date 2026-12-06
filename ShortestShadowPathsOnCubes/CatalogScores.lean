module

public import ShortestShadowPathsOnCubes.FacetWeights
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {P : Cube d}

def sourcePower (j : Fin d) := 2*d+2*j.val+2
def targetPower (j : Fin d) := 2*d-2*j.val

noncomputable def catalog (D : FacetData P) (order : Fin d ≃ Fin d) (M : ℝ)
    (e : Fin d → ℕ) (u : Vertex d) : Objective d :=
  ∑ j, M^(e j) • D.normal (order j) (u (order j))

theorem catalog_unique (D : FacetData P) (o : Fin d ≃ Fin d) {M : ℝ} (hM : 0 < M)
    (e : Fin d → ℕ) (u : Vertex d) :
    winners Set.univ (fun x => catalog D o M e u (P.point x)) = {u} := by
  refine single_winner.mpr ⟨trivial,fun z _ hzu => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ u i := by by_contra! h; exact hzu (funext h)
  have atU (j) : D.normal (o j) (u (o j)) (P.point u) = D.bound (o j) (u (o j)) :=
    (sub_eq_zero.mp (D.zero (o j) _ u rfl)).symm
  simp only [catalog,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_lt_sum
  · intro j _
    rw [atU]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (D.nonneg _ _ _)) (pow_nonneg hM.le _)
  · refine ⟨o.symm i,Finset.mem_univ _,?_⟩
    rw [atU, o.apply_symm_apply]
    have h := D.one i _ z hi
    exact mul_lt_mul_of_pos_left (by linarith only [h]) (pow_pos hM _)

/-- Scores at one sampled time. The two families of weights have integral exponents
after a common scaling of the objectives. -/
noncomputable def sampled {d : ℕ} (P : Cube d) (D : FacetData P) (o : Fin d ≃ Fin d)
    (M : ℝ) (u v : Vertex d) (k : ℕ) : Vertex d → ℝ :=
  pencil P (catalog D o M sourcePower u) (catalog D o M targetPower v) (M^k)

theorem sampled_compare (D : FacetData P) (o : Fin d ≃ Fin d)
    {M : ℝ} (hM : 1 ≤ M) (large : (Fintype.card (Fin d ⊕ Fin d) : ℝ)*D.cap < M)
    (u v x y : Vertex d) (m k : ℕ)
    (sx : ∀ j, m < sourcePower j → x (o j) = u (o j))
    (tx : ∀ j, m < k + targetPower j → x (o j) = v (o j))
    (miss : ∃ j, (m < sourcePower j ∧ y (o j) ≠ u (o j)) ∨
      (m < k + targetPower j ∧ y (o j) ≠ v (o j))) :
    sampled P D o M u v k y < sampled P D o M u v k x := by
  classical
  let e : Fin d ⊕ Fin d → ℕ := Sum.elim sourcePower (fun j => k + targetPower j)
  let I : Fin d ⊕ Fin d → Fin d := Sum.elim o o
  let B : Fin d ⊕ Fin d → Bool := Sum.elim (fun j => u (o j)) (fun j => v (o j))
  let loss z (j : Fin d ⊕ Fin d) := D.bound (I j) (B j) - D.normal (I j) (B j) (P.point z)
  have H := power_separates e (loss x) (loss y) M D.cap m hM large
    (fun j => D.upper _ _ _) (fun j => D.nonneg _ _ _) D.cap_pos.le
    (fun j h => D.zero _ _ _ (by cases j with
      | inl j => exact sx j h
      | inr j => exact tx j h))
    (by
      obtain ⟨j,h | h⟩ := miss
      · exact ⟨Sum.inl j,h.1,D.one _ _ _ h.2⟩
      · exact ⟨Sum.inr j,h.1,D.one _ _ _ h.2⟩)
  have identity (z) : (∑ j, M^(e j)*loss z j) =
      (∑ j, M^(e j)*D.bound (I j) (B j)) - sampled P D o M u v k z := by
    simp only [loss,mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [I,e,B,Sum.elim_inl,Sum.elim_inr,sampled,pencil,catalog,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,pow_add,Finset.mul_sum,mul_assoc]
  rw [identity,identity] at H
  linarith

end ShortestShadowPathsOnCubes
