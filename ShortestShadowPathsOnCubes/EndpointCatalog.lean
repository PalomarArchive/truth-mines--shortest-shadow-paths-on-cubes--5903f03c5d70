module

public import ShortestShadowPathsOnCubes.CatalogWindows
public import ShortestShadowPathsOnCubes.Extension

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {P : Cube d}

theorem dwell_between {w c : Objective d} {a b : ℝ} {u : Vertex d}
    (hab : a ≤ b) (ha : winners Set.univ (pencil P w c a) = {u})
    (hb : winners Set.univ (pencil P w c b) = {u}) :
    Trace (fun t => winners Set.univ (pencil P w c t)) a b u u [] := by
  refine .dwell hab (fun t ht ht' => single_winner.mpr ⟨trivial, fun z _ h => ?_⟩)
  exact affine_compare ht ht' ((single_winner.mp ha).2 z trivial h)
    ((single_winner.mp hb).2 z trivial h)

private theorem one_window (D : FacetData P) (o : Fin d ≃ Fin d)
    {M : ℝ} (hM : 1 ≤ M) (large : (Fintype.card (Fin d ⊕ Fin d) : ℝ) * D.cap < M)
    (u v : Vertex d) (i : Fin d) :
    Trace (fun t => winners Set.univ (pencil P (catalog D o M sourcePower u)
      (catalog D o M targetPower v) t)) (M ^ (4 * i.val + 1)) (M ^ (4 * i.val + 3))
      (prefixVertex o u v i.val) (prefixVertex o u v (i.val + 1))
      ([o i].filter (fun j => u j != v j)) := by
  let x := prefixVertex o u v i.val
  let y := prefixVertex o u v (i.val + 1)
  let k := 4 * i.val + 1
  let k' := 4 * i.val + 3
  have hk : M ^ k ≤ M ^ k' := pow_le_pow_right₀ hM (by dsimp [k, k']; omega)
  have L : winners Set.univ (sampled P D o M u v k) = {x} := by
    apply prefix_unique D o hM large u v i.val (2 * d + 2 * i.val + 1)
    · intro j; unfold sourcePower; omega
    · intro j; dsimp [k, targetPower]; omega
  have R : winners Set.univ (sampled P D o M u v k') = {y} := by
    apply prefix_unique D o hM large u v (i.val + 1) (2 * d + 2 * i.val + 2)
    · intro j; unfold sourcePower; omega
    · intro j; dsimp [k', targetPower]; omega
  by_cases eq : u (o i) = v (o i)
  · have same := (prefix_flip o u v i).1 eq
    have nil : [o i].filter (fun j => u j != v j) = [] := by simp [eq]
    rw [nil, same]
    exact dwell_between hk (same ▸ L) R
  · have edge := (prefix_flip o u v i).2 eq
    have ne : x ≠ y := fun e => edge.1 (congrFun e (o i))
    have s : [o i].filter (fun j => u j != v j) = [o i] := by simp [eq]
    rw [s]
    apply crossing edge (Set.mem_univ x) (Set.mem_univ y) hk
      ((single_winner.mp L).2 y trivial ne.symm) ((single_winner.mp R).2 x trivial ne)
    intro t ht ht' z _ hzx hzy
    apply lt_of_lt_of_le _ (le_max_left _ _)
    apply affine_compare ht ht'
    · apply edge_sample D o hM large u v i (2 * d + 2 * i.val + 2) k i.val (Or.inl rfl) eq _ _ z hzx hzy
      · intro j; dsimp [sourcePower]; omega
      · intro j; dsimp [k, targetPower]; omega
    · apply edge_sample D o hM large u v i (2 * d + 2 * i.val + 3) k' i.val (Or.inl rfl) eq _ _ z hzx hzy
      · intro j; dsimp [sourcePower]; omega
      · intro j; dsimp [k', targetPower]; omega

/-- **Theorem 2 (Simultaneous endpoint catalogs):**
For every dimension `d`, every realized combinatorial `d`-cube `P`, and every prescribed ordering
`order : Fin d ≃ Fin d` of the coordinate directions, there exist two catalogs
`w, c : Vertex d → Objective d` such that each `w u` uniquely exposes `u`, each `c v` uniquely
exposes `v`, and for every ordered pair `(u, v)` simultaneously, the pencil `w u + t • c v`
traces the exact geodesic flipping the differing coordinates of `u` and `v` in the prescribed
`order`. -/
theorem endpointCatalog (d : ℕ) (P : Cube d) (order : Fin d ≃ Fin d) :
    ∃ w c : Vertex d → Objective d,
      (∀ u, winners Set.univ (fun x => w u (P.point x)) = {u}) ∧
      (∀ v, winners Set.univ (fun x => c v (P.point x)) = {v}) ∧
      ∀ u v, Shadows P Set.univ (w u) (c v) u v
        ((List.ofFn order).filter (fun i => u i != v i)) := by
  classical
  obtain ⟨D⟩ := facetData_exists P
  let M := max 1 ((Fintype.card (Fin d ⊕ Fin d) : ℝ) * D.cap) + 1
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [le_max_left (1 : ℝ) ((Fintype.card (Fin d ⊕ Fin d) : ℝ) * D.cap)]
  have large : (Fintype.card (Fin d ⊕ Fin d) : ℝ) * D.cap < M := by
    dsimp [M]
    linarith [le_max_right (1 : ℝ) ((Fintype.card (Fin d ⊕ Fin d) : ℝ) * D.cap)]
  let w := catalog D order M sourcePower
  let c := catalog D order M targetPower
  have W := catalog_unique D order (zero_lt_one.trans_le hM) sourcePower
  have C := catalog_unique D order (zero_lt_one.trans_le hM) targetPower
  refine ⟨w, c, W, C, fun u v => ?_⟩
  let Q := fun t => winners Set.univ (pencil P (w u) (c v) t)
  let time (k : ℕ) : ℝ := if k = 0 then 0 else M ^ (4 * k - 1)
  let path k := ((List.ofFn order).take k).filter (fun j => u j != v j)
  have start : Q 0 = {u} := by
    have he : pencil P (w u) (c v) 0 = fun z => w u (P.point z) :=
      funext fun z => by simp [pencil]
    simpa only [Q, he] using (show winners Set.univ (fun z => w u (P.point z)) = {u} from W u)
  have run (k : ℕ) (hk : k ≤ d) : Trace Q 0 (time k) u (prefixVertex order u v k) (path k) := by
    induction k with
    | zero =>
      have e : prefixVertex order u v 0 = u := by ext j; simp [prefixVertex]
      simp only [e, time, ite_eq_left rfl, path, List.take_zero, List.filter_nil]
      exact .dwell le_rfl (fun t ht ht' => le_antisymm ht' ht ▸ start)
    | succ k ih =>
      let i : Fin d := ⟨k, by omega⟩
      have left := ih (by omega)
      have win := one_window D order hM large u v i
      have gap : time k ≤ M ^ (4 * k + 1) := by
        dsimp [time]; split
        · exact pow_nonneg (zero_le_one.trans hM) _
        · exact pow_le_pow_right₀ hM (by omega)
      have dwell := dwell_between gap left.terminal win.initial
      have full := (left.join dwell).join win
      have hk' : k < (List.ofFn order).length := by rw [List.length_ofFn]; omega
      have endtime : time (k + 1) = M ^ (4 * i.val + 3) := by
        simp only [time, Nat.succ_ne_zero, ite_false, i]
        congr 1
      rw [endtime]
      simpa [path, List.take_succ_eq_append_getElem hk', List.filter_append, i] using full
  have endv : prefixVertex order u v d = v := by
    ext j
    simp [prefixVertex, (order.symm j).isLt]
  have tr := run d le_rfl
  rw [endv] at tr
  have lens : path d = (List.ofFn order).filter (fun j => u j != v j) := by
    unfold path
    rw [List.take_of_length_le (by simp)]
  rw [lens] at tr
  exact ⟨time d, tr.ordered, tr, stable_from tr.terminal (fun z _ =>
    (show v ∈ winners Set.univ (fun x => c v (P.point x)) from
      (C v).symm ▸ Set.mem_singleton v).2 z trivial)⟩

end ShortestShadowPathsOnCubes
