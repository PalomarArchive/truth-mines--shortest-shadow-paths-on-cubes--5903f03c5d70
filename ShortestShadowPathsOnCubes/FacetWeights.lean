module

public import ShortestShadowPathsOnCubes.CubicalFaces
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ}

/-- Actual supporting inequalities normalized so every nonincident vertex has slack at
least one. Boundedness uses only the finitely many vertex-facet incidences. -/
structure FacetData (P : Cube d) where
  normal : Fin d → Bool → Objective d
  bound : Fin d → Bool → ℝ
  cap : ℝ
  cap_pos : 0 < cap
  nonneg : ∀ i b x, 0 ≤ bound i b - normal i b (P.point x)
  upper : ∀ i b x, bound i b - normal i b (P.point x) ≤ cap
  zero : ∀ i b x, x i = b → bound i b - normal i b (P.point x) = 0
  one : ∀ i b x, x i ≠ b → 1 ≤ bound i b - normal i b (P.point x)

theorem facetData_exists (P : Cube d) : Nonempty (FacetData P) := by
  classical
  have facet (i : Fin d) (b : Bool) :
      ∃ a : Objective d, winners Set.univ (fun x => a (P.point x)) = {x | x i = b} := by
    obtain ⟨a,ha⟩ := box_exposed P (fun _ => b) (Finset.univ.erase i)
    refine ⟨a,ha.trans ?_⟩
    ext x
    exact ⟨fun h => h i (Finset.notMem_erase i _), fun h j hj => by
      have e : j = i := by simpa using hj
      rw [e]; exact h⟩
  choose a ha using facet
  let bnd i b := a i b (P.point (fun _ => b))
  let gap i b x := bnd i b - a i b (P.point x)
  have le i b x : a i b (P.point x) ≤ bnd i b :=
    (show (fun _ => b) ∈ winners Set.univ (fun z => a i b (P.point z)) by rw [ha]; exact rfl).2 x trivial
  have zero i b x (h : x i = b) : gap i b x = 0 := by
    have hz : x ∈ winners Set.univ (fun z => a i b (P.point z)) := by rw [ha]; exact h
    exact sub_eq_zero.mpr (le_antisymm (hz.2 _ trivial) (le i b x))
  have pos i b x (h : x i ≠ b) : 0 < gap i b x := by
    refine sub_pos.mpr (lt_of_le_of_ne (le i b x) ?_)
    intro eq
    have hx : x ∈ winners Set.univ (fun z => a i b (P.point z)) :=
      ⟨trivial,fun z _ => (le i b z).trans_eq eq.symm⟩
    rw [ha] at hx
    exact h hx
  obtain ⟨A,hA⟩ := finite_majorant (fun q : Fin d × Bool × Vertex d => 1 / gap q.1 q.2.1 q.2.2)
  let K := max 1 A
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨B,hB⟩ := finite_majorant (fun q : Fin d × Bool × Vertex d => K*gap q.1 q.2.1 q.2.2)
  refine ⟨⟨fun i b => K • a i b,fun i b => K*bnd i b,max 1 B,
    zero_lt_one.trans_le (le_max_left _ _),?_,?_,?_,?_⟩⟩
  · intro i b x
    change 0 ≤ K*_ - K*_
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le i b x) hK)
  · intro i b x
    change K*_ - K*_ ≤ _
    rw [← mul_sub]
    exact (hB (i,b,x)).le.trans (le_max_right _ _)
  · intro i b x hx
    change K*_ - K*_ = 0
    rw [← mul_sub,show bnd i b - a i b (P.point x) = 0 from zero i b x hx,mul_zero]
  · intro i b x hx
    change 1 ≤ K*_ - K*_
    rw [← mul_sub]
    exact ((div_lt_iff₀ (pos i b x hx)).mp ((hA (i,b,x)).trans_le (le_max_right _ _))).le

/-- A single missed high-weight facet outweighs all lower-weight losses together. -/
theorem power_separates {I : Type*} [Fintype I] (e : I → ℕ) (a b : I → ℝ)
    (M K : ℝ) (m : ℕ) (hM : 1 ≤ M) (large : Fintype.card I * K < M)
    (aK : ∀ j, a j ≤ K) (b0 : ∀ j, 0 ≤ b j) (K0 : 0 ≤ K)
    (fit : ∀ j, m < e j → a j = 0)
    (miss : ∃ j, m < e j ∧ 1 ≤ b j) :
    (∑ j, M^(e j) * a j) < ∑ j, M^(e j) * b j := by
  classical
  obtain ⟨j,hj,hb⟩ := miss
  have M0 := zero_lt_one.trans_le hM
  have A : (∑ j, M^(e j)*a j) ≤ ∑ _j : I, M^m * K := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : e i ≤ m
    · exact (mul_le_mul_of_nonneg_left (aK i) (pow_nonneg M0.le _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM h) K0)
    · rw [fit i (lt_of_not_ge h),mul_zero]
      exact mul_nonneg (pow_nonneg M0.le _) K0
  have B : M^(e j)*b j ≤ ∑ i, M^(e i)*b i := Finset.single_le_sum
    (f := fun i => M^(e i)*b i) (fun i _ => mul_nonneg (pow_nonneg M0.le _) (b0 i)) (Finset.mem_univ j)
  have bound : (∑ _j : I, M^m*K) < M^(m+1) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left large (pow_pos M0 m)]
  exact A.trans_lt (bound.trans_le ((pow_le_pow_right₀ hM hj).trans
    ((le_mul_of_one_le_right (pow_nonneg M0.le _) hb).trans B)))

end ShortestShadowPathsOnCubes
