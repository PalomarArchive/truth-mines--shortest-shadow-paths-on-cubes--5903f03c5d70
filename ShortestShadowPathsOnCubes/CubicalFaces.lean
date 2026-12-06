module

public import ShortestShadowPathsOnCubes.FinitePencils

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ}

theorem center_mem (u : Vertex d) (s) : u ∈ box s u := fun _ _ => rfl

theorem empty_box (u : Vertex d) : box ∅ u = {u} := by
  ext x
  exact ⟨fun h => funext (fun i => h i (Finset.notMem_empty i)), fun e => e ▸ center_mem u ∅⟩

theorem box_exposed (P : Cube d) (u : Vertex d) (s) :
    ∃ a : Objective d, winners Set.univ (fun x => a (P.point x)) = box s u :=
  (P.faces _ ⟨u,center_mem u s⟩).mpr ⟨s,u,rfl⟩

theorem vertex_exposed (P : Cube d) (u : Vertex d) :
    ∃ a : Objective d, winners Set.univ (fun x => a (P.point x)) = {u} := by
  simpa only [empty_box] using box_exposed P u ∅

/-- The exposed two-vertex faces are edges in the cube graph. -/
theorem flip_of_pair (P : Cube d) {x y : Vertex d} (hne : x ≠ y)
    (H : ∃ a : Objective d, winners Set.univ (fun z => a (P.point z)) = {x,y}) :
    ∃ i, Flip i x y := by
  obtain ⟨s,u,eq⟩ := (P.faces _ ⟨x,Set.mem_insert _ _⟩).mp H
  have hx : x ∈ box s u := eq ▸ Set.mem_insert _ _
  have hy : y ∈ box s u := eq ▸ (show y ∈ ({x,y} : Set _) by simp)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  refine ⟨i,hi,fun j hj => ?_⟩
  let z : Vertex d := Function.update x i (y i)
  have hz : z ∈ box s u := by
    intro k hk
    by_cases he : k = i
    · subst k
      simpa [z] using hy i hk
    · simpa [z, Function.update_of_ne he] using hx k hk
  have hz' : z = x ∨ z = y := by rwa [← eq] at hz
  rcases hz' with h | h
  · exact False.elim (hi (by simpa [z] using (congrFun h i).symm))
  · simpa [z, Function.update_of_ne hj] using congrFun h j

/-- A runner-up and the strict winner span an exposed edge even when several vertices
tie for second. Tilt a strict exposing objective for the runner until the winner ties. -/
theorem runner_flip (P : Cube d) {S : Set (Vertex d)} {x y : Vertex d}
    {c : Objective d} (hx : x ∈ S) (hy : y ∈ S)
    (hex : ∃ a : Objective d, winners Set.univ (fun z => a (P.point z)) = S)
    (lt : c (P.point x) < c (P.point y))
    (second : ∀ z ∈ S, z ≠ y → c (P.point z) ≤ c (P.point x)) : ∃ i, Flip i x y := by
  have ne : x ≠ y := fun e => (ne_of_lt lt) (congrArg (fun z => c (P.point z)) e)
  obtain ⟨w,hw⟩ := vertex_exposed P x
  have win := (single_winner.mp hw).2
  let t := (w (P.point x)-w (P.point y))/(c (P.point y)-c (P.point x))
  have ht : 0 < t := div_pos (sub_pos.mpr (win y trivial ne.symm)) (sub_pos.mpr lt)
  have he := div_mul_cancel₀ (w (P.point x)-w (P.point y)) (ne_of_gt (sub_pos.mpr lt))
  change t*(c (P.point y)-c (P.point x)) = _ at he
  let f := w + t • c
  have eq : f (P.point x) = f (P.point y) := by
    change w _ + t*c _ = w _ + t*c _
    linarith only [he]
  have other z (hz : z ∈ S) (zx : z ≠ x) (zy : z ≠ y) : f (P.point z) < f (P.point x) :=
    add_lt_add_of_lt_of_le (win z trivial zx) (mul_le_mul_of_nonneg_left (second z hz zy) ht.le)
  have bound z (hz : z ∈ S) : f (P.point z) ≤ f (P.point x) := by
    by_cases h : z = x
    · simp [h]
    by_cases h' : z = y
    · simp [h',eq]
    · exact (other z hz h h').le
  apply flip_of_pair P ne
  obtain ⟨n,hn⟩ := hex
  obtain ⟨a,ha⟩ := expose_inside P ⟨x,hx⟩ hn f
  refine ⟨a, ha.trans ?_⟩
  ext z
  change (_ ∧ _) ↔ z = x ∨ z = y
  constructor
  · rintro ⟨hz, h⟩
    by_contra! hh
    exact (other z hz hh.1 hh.2).not_ge (h x hx)
  · rintro (rfl | rfl)
    · exact ⟨hx,bound⟩
    · exact ⟨hy,fun z hz => (bound z hz).trans_eq eq⟩

end ShortestShadowPathsOnCubes
