module

public import ShortestShadowPathsOnCubes.Extension

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ}

/-- Coordinates where two cube vertices disagree. -/
def differs {d : ℕ} (u v : Vertex d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => u i ≠ v i)

/-- Shortest shadow for a prescribed objective in Hamming-distance form. -/
def FixedObjectiveStatement : Prop :=
  ∀ (d : ℕ) (P : Cube d) (u : Vertex d) (c : Objective d),
    let F := winners Set.univ (fun x => c (P.point x))
    ∃ (v : Vertex d) (w : Objective d) (steps : List (Fin d)),
      v ∈ F ∧ (∀ x ∈ F, x ≠ v → (differs u v).card < (differs u x).card) ∧
      winners Set.univ (fun x => w (P.point x)) = {u} ∧
      Shadows P Set.univ w c u v steps ∧ steps.length = (differs u v).card ∧
      steps.length ≤ d

private theorem antipodal_path (P : Cube d) (u : Vertex d) (c : Objective d)
    (s : Finset (Fin d)) (v : Vertex d) (hv : v ∈ box s u)
    (opp : ∀ i ∈ s, u i ≠ v i)
    (unique : ∀ z ∈ box s u, z ≠ v → c (P.point z) < c (P.point v)) :
    ∃ w l, Shadows P (box s u) w c u v l ∧ l.length = s.card := by
  classical
  induction s using Finset.strongInduction generalizing v with
  | H s ih =>
    by_cases he : s = ∅
    · subst s
      have ev : v = u := by rwa [empty_box] at hv
      subst v
      have h (t : ℝ) : winners (box ∅ u) (pencil P 0 c t) = {u} := by
        rw [empty_box]
        exact single_winner.mpr ⟨rfl, fun z hz ne => (ne hz).elim⟩
      exact ⟨0, [], ⟨0, le_rfl, .dwell le_rfl (fun t _ _ => h t), fun t _ => h t⟩, by simp⟩
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have uv : u ≠ v := fun e => opp j hj (congrFun e j)
    let A := box s u
    let R : Set (Vertex d) := {z | z ∈ A ∧ z ≠ v}
    obtain ⟨x, hx⟩ := winner_exists (show R.Nonempty from ⟨u, center_mem u s, uv⟩)
      (fun z => c (P.point z))
    obtain ⟨⟨hxA, hxv⟩, second'⟩ := hx
    have second z (hz : z ∈ A) (ne : z ≠ v) := second' z ⟨hz, ne⟩
    have lt := unique x hxA hxv
    obtain ⟨i, edge⟩ := runner_flip P hxA hv (box_exposed P u s) lt second
    have hi : i ∈ s := by
      by_contra no
      exact edge.1 ((hxA i no).trans (hv i no).symm)
    have xi : x i = u i := by
      have h := opp i hi
      have h' := edge.1
      cases a : x i <;> cases b : v i <;> cases e : u i <;> simp_all
    let s' := s.erase i
    have sub : box s' u ⊆ A := fun _ hz k hk => hz k (fun m => hk (Finset.mem_of_mem_erase m))
    have hxS : x ∈ box s' u := by
      intro k hk
      by_cases eq : k = i
      · simpa [eq] using xi
      · exact hxA k (fun m => hk (Finset.mem_erase.mpr ⟨eq, m⟩))
    have opp' k (hk : k ∈ s') : u k ≠ x k := by
      rw [edge.2 k (Finset.ne_of_mem_erase hk)]
      exact opp k (Finset.mem_of_mem_erase hk)
    have unique' z (hz : z ∈ box s' u) (zx : z ≠ x) : c (P.point z) < c (P.point x) := by
      have zi := hz i (Finset.notMem_erase i s)
      have zv : z ≠ v := fun e => opp i hi (zi.symm.trans (congrFun e i))
      refine lt_of_le_of_ne (second z (sub hz) zv) ?_
      intro eq
      obtain ⟨k, ek⟩ := runner_flip P (sub hz) hv (box_exposed P u s) (eq.trans_lt lt)
        (fun a ha ne => (second a ha ne).trans_eq eq.symm)
      have ki : i = k := by
        by_contra h
        exact opp i hi (zi.symm.trans (ek.2 i h))
      apply zx
      funext a
      by_cases ai : a = i
      · simpa [ai] using zi.trans xi.symm
      · exact (ek.2 a (ki ▸ ai)).trans (edge.2 a ai).symm
    obtain ⟨w, l, run, hl⟩ := ih s' (Finset.erase_ssubset hi) x hxS opp' unique'
    obtain ⟨w', T, hT, hTrace⟩ := lift_prefix sub ⟨u, center_mem u s'⟩ (box_exposed P u s') run
    refine ⟨w', l ++ [i], append_runner hT hTrace hv edge lt second, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hl]
    exact Finset.card_erase_add_one hi

theorem fixedObjective : FixedObjectiveStatement := by
  classical
  intro d P u c
  let f := fun x => c (P.point x)
  let F := winners Set.univ f
  have hF : F.Nonempty := winner_exists (S := Set.univ) ⟨u, trivial⟩ f
  obtain ⟨r, b, eq⟩ := (P.faces F hF).mp ⟨c, rfl⟩
  let v : Vertex d := fun i => if i ∈ r then u i else b i
  have vF : v ∈ F := eq ▸ (show v ∈ box r b from fun i hi => by simp [v, hi])
  let s := differs u v
  have mems i : i ∈ s ↔ u i ≠ v i := by simp [s, differs]
  have hv : v ∈ box s u := fun i hi => (not_ne_iff.mp (fun h => hi ((mems i).mpr h))).symm
  have nearest (x) (hx : x ∈ F) (ne : x ≠ v) : s.card < (differs u x).card := by
    have hxb : x ∈ box r b := eq ▸ hx
    have sub : s ⊆ differs u x := by
      intro i hi
      have hir : i ∉ r := fun ir => (mems i).mp hi (by simp [v, ir])
      simpa [differs, hxb i hir] using (show u i ≠ b i by simpa [v, hir] using (mems i).mp hi)
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩)
    intro e
    apply ne
    funext i
    by_cases ir : i ∈ r
    · have ns : i ∉ s := fun h => (mems i).mp h (by simp [v, ir])
      rw [e] at ns
      simpa [differs, v, ir, eq_comm] using ns
    · simpa [v, ir] using hxb i ir
  have unique z (hz : z ∈ box s u) (zv : z ≠ v) : f z < f v := by
    refine lt_of_le_of_ne (vF.2 z trivial) ?_
    intro ef
    have zF : z ∈ F := ⟨trivial, fun a _ => (vF.2 a trivial).trans_eq ef.symm⟩
    have less := nearest z zF zv
    have sub : differs u z ⊆ s := by
      intro i hi
      by_contra hs
      have neq : u i ≠ z i := by simpa [differs] using hi
      exact neq (hz i hs).symm
    exact less.not_ge (Finset.card_le_card sub)
  obtain ⟨w, l, H, hl⟩ := antipodal_path P u c s v hv (fun i h => (mems i).mp h) unique
  obtain ⟨w', T, hT, tr⟩ := lift_prefix (Set.subset_univ _) ⟨u, center_mem u s⟩ (box_exposed P u s) H
  refine ⟨v, w', l, vF, nearest, ?_, ⟨T, hT, tr, stable_from tr.terminal vF.2⟩, hl, ?_⟩
  · simpa [show pencil P w' c 0 = (fun x => w' (P.point x)) from funext (fun x => by simp [pencil])] using tr.initial
  · rw [hl]
    simpa using Finset.card_le_univ s

end ShortestShadowPathsOnCubes
