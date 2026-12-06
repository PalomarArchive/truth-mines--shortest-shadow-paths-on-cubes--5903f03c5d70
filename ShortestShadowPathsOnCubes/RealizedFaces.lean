module

public import ShortestShadowPathsOnCubes.ChallengeDefs
public import ShortestShadowPathsOnCubes.ExposedGeometry

@[expose] public section

namespace ShortestShadowPathsOnCubes

/-- On the whole convex body, the nonempty exposed sets in Mathlib's sense are
exactly the convex hulls of the coordinate faces in the labelling. -/
theorem exposed_iff_box_hull {d : ℕ} (P : Cube d) {F : Set (Space d)} (hF : F.Nonempty) :
    IsExposed ℝ P.body F ↔ ∃ s u, F = convexHull ℝ (P.point '' box s u) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h hF
    change F = winners P.body a.toLinearMap at ha
    rw [maximizing_face] at ha
    obtain ⟨x, hx⟩ := winner_exists (S := (Set.univ : Set (Vertex d)))
      ⟨fun _ => false, trivial⟩ (fun z => a (P.point z))
    obtain ⟨s, u, eq⟩ := (P.faces _ ⟨x, hx⟩).mp ⟨a.toLinearMap, rfl⟩
    exact ⟨s, u, ha.trans (congrArg (fun T => convexHull ℝ (P.point '' T)) eq)⟩
  · rintro ⟨s, u, rfl⟩ _
    obtain ⟨a, ha⟩ := box_exposed P u s
    refine ⟨LinearMap.toContinuousLinearMap a, ?_⟩
    change convexHull ℝ (P.point '' box s u) = winners P.body a
    rw [maximizing_face, ha]

/-- The labelled vertices are precisely the Mathlib extreme points of the realization. -/
theorem extremePoints_body {d : ℕ} (P : Cube d) : P.body.extremePoints ℝ = Set.range P.point := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨u, rfl⟩
  apply IsExtreme.mem_extremePoints
  apply IsExposed.isExtreme
  apply (exposed_iff_box_hull P (Set.singleton_nonempty _)).mpr
  exact ⟨∅, u, by rw [empty_box, Set.image_singleton, convexHull_singleton]⟩

/-- Each edge of the graph is exposed as the full geometric segment in the convex body. -/
theorem exposed_edge_segment {d : ℕ} (P : Cube d) {u v : Vertex d} (h : P.graph.Adj u v) :
    IsExposed ℝ P.body (segment ℝ (P.point u) (P.point v)) := by
  obtain ⟨_, a, ha⟩ := h
  intro _
  refine ⟨LinearMap.toContinuousLinearMap a, ?_⟩
  change _ = winners P.body a
  rw [maximizing_face, ha, Set.image_insert_eq, Set.image_singleton, convexHull_pair]

end ShortestShadowPathsOnCubes
