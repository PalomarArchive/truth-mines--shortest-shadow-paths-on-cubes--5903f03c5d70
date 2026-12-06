module

public import ShortestShadowPathsOnCubes.FixedObjective
public import ShortestShadowPathsOnCubes.ExposedGeometry
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace ShortestShadowPathsOnCubes

variable {d : ℕ} {P : Cube d}

theorem flip_adj {i : Fin d} {u v : Vertex d} (h : Flip i u v) : P.graph.Adj u v := by
  refine ⟨fun eq => h.1 (congrFun eq i), ?_⟩
  obtain ⟨a, ha⟩ := box_exposed P u {i}
  refine ⟨a, ha.trans ?_⟩
  ext z
  change (∀ j, j ∉ ({i} : Finset (Fin d)) → z j = u j) ↔ z = u ∨ z = v
  constructor
  · intro hz
    by_cases hi : z i = u i
    · exact Or.inl (funext (fun j => by by_cases e : j = i <;> simp_all))
    · have eq : z i = v i := by
        have ne := h.1
        cases a : z i <;> cases b : u i <;> cases c : v i <;> simp_all
      refine Or.inr (funext (fun j => ?_))
      by_cases e : j = i
      · simpa [e] using eq
      · exact (hz j (by simpa using e)).trans (h.2 j e)
  · rintro (rfl | rfl)
    · exact fun _ _ => rfl
    · exact fun j hj => (h.2 j (by simpa using hj)).symm

theorem Trace.graphWalk {Q : ℝ → Set (Vertex d)} {a b u v l} (h : Trace Q a b u v l) :
    ∃ path : P.graph.Walk u v, path.length = l.length := by
  induction h with
  | dwell _ _ => exact ⟨.nil, rfl⟩
  | pivot edge _ _ _ _ _ _ => exact ⟨(flip_adj edge).toWalk, rfl⟩
  | join _ _ ih ih' =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ih'
    exact ⟨p.append q, by simp [hp, hq]⟩

theorem graph_distance (P : Cube d) (u v : Vertex d) : P.graph.dist u v = (differs u v).card := by
  obtain ⟨a, ha⟩ := vertex_exposed P v
  obtain ⟨v', w, l, hv, _, _, ⟨_, _, run, _⟩, hl, _⟩ := fixedObjective d P u a
  have e : v' = v := by rwa [ha] at hv
  subst v'
  obtain ⟨p, hp⟩ := run.graphWalk (P := P)
  have low {x y} (q : P.graph.Walk x y) : hammingDist x y ≤ q.length := by
    induction q with
    | nil => simp
    | @cons x y z edge _ ih =>
      obtain ⟨i, hi⟩ := flip_of_pair P edge.1 edge.2
      have eq : differs x y = {i} := by
        ext j
        simp only [differs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra ne; exact h (hi.2 j ne)
        · rintro rfl; exact hi.1
      have one : hammingDist x y = 1 := by change (differs x y).card = 1; simp [eq]
      have triangle := hammingDist_triangle x y z
      simp only [SimpleGraph.Walk.length_cons]
      omega
  refine le_antisymm ((SimpleGraph.dist_le p).trans_eq (hp.trans hl)) ?_
  obtain ⟨q, hq⟩ := (show P.graph.Reachable u v from ⟨p⟩).exists_walk_length_eq_dist
  exact (low q).trans_eq hq

/-- **Theorem 1 (Fixed-objective shortest shadow path):**
For every dimension `d`, every realized combinatorial `d`-cube `P`, every starting vertex `u`,
and every target linear objective `c` (including degenerate objectives whose maximizing face `F`
has positive dimension), there exist a vertex `v ∈ F`, an auxiliary objective `w` uniquely
maximized on `P.body` at `P.point u`, and a list of coordinate flips `steps` such that `v` is the
unique vertex of `F` nearest to `u` in `P.graph`, the pencil `w + t • c` traces a non-degenerate
shadow path from `u` to `v` along `steps`, and `steps.length = P.graph.dist u v ≤ d`. -/
theorem shortestShadowPaths (d : ℕ) (P : Cube d) (u : Vertex d) (c : Objective d) :
    let F := winners Set.univ (fun x => c (P.point x))
    ∃ (v : Vertex d) (w : Objective d) (steps : List (Fin d)),
      v ∈ F ∧ (∀ x ∈ F, x ≠ v → P.graph.dist u v < P.graph.dist u x) ∧
      winners P.body w = {P.point u} ∧ Shadows P Set.univ w c u v steps ∧
      steps.length = P.graph.dist u v ∧ steps.length ≤ d := by
  obtain ⟨v, w, l, hv, hn, hw, run, len, hd⟩ := fixedObjective d P u c
  refine ⟨v, w, l, hv, fun x hx hne => ?_, ?_, run, ?_, hd⟩
  · simpa only [graph_distance] using hn x hx hne
  · rw [maximizing_face, hw, Set.image_singleton, convexHull_singleton]
  · simpa only [graph_distance] using len

end ShortestShadowPathsOnCubes
