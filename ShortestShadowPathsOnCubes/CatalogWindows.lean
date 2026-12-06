module

public import ShortestShadowPathsOnCubes.CatalogScores
public import ShortestShadowPathsOnCubes.Windows

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {P : Cube d}

def prefixVertex (o : Fin d ≃ Fin d) (u v : Vertex d) (k : ℕ) : Vertex d :=
  fun i => if (o.symm i).val < k then v i else u i

theorem prefix_at (o : Fin d ≃ Fin d) (u v : Vertex d) (k : ℕ) (j : Fin d) :
    prefixVertex o u v k (o j) = if j.val < k then v (o j) else u (o j) := by
  simp [prefixVertex]

theorem prefix_unique (D : FacetData P) (o : Fin d ≃ Fin d)
    {M : ℝ} (hM : 1 ≤ M) (large : (Fintype.card (Fin d ⊕ Fin d) : ℝ)*D.cap < M)
    (u v : Vertex d) (r m k : ℕ) (src : ∀ j : Fin d, m < sourcePower j ↔ r ≤ j.val)
    (tgt : ∀ j : Fin d, m < k + targetPower j ↔ j.val < r) :
    winners Set.univ (sampled P D o M u v k) = {prefixVertex o u v r} := by
  apply single_winner.mpr
  refine ⟨trivial,fun y _ ne => sampled_compare D o hM large u v _ y m k ?_ ?_ ?_⟩
  · intro j h
    simp [prefix_at,not_lt.mpr ((src j).mp h)]
  · intro j h
    simp [prefix_at,(tgt j).mp h]
  · by_contra! no
    apply ne
    funext i
    obtain ⟨j,rfl⟩ := o.surjective i
    rw [prefix_at]
    split
    next h => exact (no j).2 ((tgt j).mpr h)
    next h => exact (no j).1 ((src j).mpr (le_of_not_gt h))

/-- During a switching window both endpoints dominate every off-edge vertex. -/
theorem edge_sample (D : FacetData P) (o : Fin d ≃ Fin d)
    {M : ℝ} (hM : 1 ≤ M) (large : (Fintype.card (Fin d ⊕ Fin d) : ℝ)*D.cap < M)
    (u v : Vertex d) (i : Fin d) (m k r : ℕ) (hr : r = i.val ∨ r = i.val+1)
    (ne : u (o i) ≠ v (o i))
    (src : ∀ j : Fin d, m < sourcePower j ↔ i.val < j.val)
    (tgt : ∀ j : Fin d, m < k + targetPower j ↔ j.val < i.val)
    (y : Vertex d) (hn : y ≠ prefixVertex o u v i.val)
    (hn' : y ≠ prefixVertex o u v (i.val+1)) :
    sampled P D o M u v k y < sampled P D o M u v k (prefixVertex o u v r) := by
  apply sampled_compare D o hM large u v _ y m k
  · intro j h
    have := (src j).mp h
    simp [prefix_at,show ¬j.val < r by omega]
  · intro j h
    have := (tgt j).mp h
    simp [prefix_at,show j.val < r by omega]
  · by_contra! no
    have same (j : Fin d) (hj : j ≠ i) (s : ℕ) (hs : s = i.val ∨ s = i.val+1) :
        y (o j) = prefixVertex o u v s (o j) := by
      rw [prefix_at]
      have neq : j.val ≠ i.val := fun e => hj (Fin.ext e)
      by_cases lo : j.val < i.val
      · simpa [show j.val < s by omega] using (no j).2 ((tgt j).mpr lo)
      · simpa [show ¬j.val < s by omega] using (no j).1 ((src j).mpr (by omega))
    by_cases eq : y (o i) = u (o i)
    · apply hn
      funext j
      obtain ⟨j,rfl⟩ := o.surjective j
      by_cases h : j = i
      · subst j; simpa [prefix_at] using eq
      · exact same j h _ (Or.inl rfl)
    · have e : y (o i) = v (o i) := by
        cases h : y (o i) <;> cases h' : u (o i) <;> cases h'' : v (o i) <;> simp_all
      apply hn'
      funext j
      obtain ⟨j,rfl⟩ := o.surjective j
      by_cases h : j = i
      · subst j; simpa [prefix_at] using e
      · exact same j h _ (Or.inr rfl)

theorem prefix_flip (o : Fin d ≃ Fin d) (u v : Vertex d) (i : Fin d) :
    (u (o i) = v (o i) → prefixVertex o u v i.val = prefixVertex o u v (i.val+1)) ∧
    (u (o i) ≠ v (o i) → Flip (o i) (prefixVertex o u v i.val) (prefixVertex o u v (i.val+1))) := by
  have same (j : Fin d) (ne : j ≠ o i) :
      prefixVertex o u v i.val j = prefixVertex o u v (i.val+1) j := by
    obtain ⟨j,rfl⟩ := o.surjective j
    have h : j.val ≠ i.val := fun e => ne (congrArg o (Fin.ext e))
    simp only [prefix_at,show (j.val < i.val+1) ↔ (j.val < i.val) by omega]
  constructor
  · intro eq
    funext j
    by_cases h : j = o i
    · subst j; simpa [prefix_at] using eq
    · exact same j h
  · intro ne
    exact ⟨by simpa [prefix_at] using ne,same⟩

end ShortestShadowPathsOnCubes
