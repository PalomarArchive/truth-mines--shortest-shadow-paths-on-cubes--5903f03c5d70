module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Shortest Shadow Paths and Simultaneous Endpoint Catalogs on Combinatorial Cubes

Alexander E. Black (*Mathematical Programming*, 2026; `arXiv:2403.04886v2`, Open Problem 3.5)
asked whether for each `n ∈ ℕ` there exists an `n`-dimensional combinatorial cube `C_n` for which
every shadow path between a fixed pair of vertices of `C_n` has length exponential in `n`.

This challenge states five theorems answering Open Problem 3.5 in the negative for every
realization of every combinatorial `d`-cube and linking the combinatorial model directly to
Mathlib's convex geometry (`IsExposed`, `extremePoints`, `segment`):

1. **Fixed-objective shortest shadow path (`shortestShadowPaths`)**: for every dimension `d`,
   every geometric realization `P` of a combinatorial `d`-cube, every starting vertex `u`, and
   every linear target objective `c` (including degenerate targets whose maximizing face `F` has
   positive dimension), there exists an auxiliary objective `w` uniquely maximized on `P.body` at
   `P.point u` whose shadow pencil `w + t • c` (`t ≥ 0`) traces a non-degenerate edge path to the
   unique vertex `v ∈ F` nearest to `u` in `P.graph`, making exactly `P.graph.dist u v ≤ d`
   pivots.
2. **Simultaneous endpoint catalogs (`endpointCatalog`)**: for every dimension `d`, every realized
   combinatorial `d`-cube `P`, and every prescribed ordering `order : Fin d ≃ Fin d` of the
   coordinate directions, there exist two vertex-indexed catalogs `w, c : Vertex d → Objective d`
   such that each `w u` uniquely exposes `u`, each `c v` uniquely exposes `v`, and for every
   ordered pair `(u, v)` simultaneously, the pencil `w u + t • c v` traces the exact geodesic
   flipping the differing coordinates of `u` and `v` in the prescribed `order`.
3. **Geometric bridges (`exposed_iff_box_hull`, `extremePoints_body`, `exposed_edge_segment`)**:
   the nonempty Mathlib exposed sets of `P.body` are precisely the convex hulls of the coordinate
   faces `box s u`, the Mathlib extreme points of `P.body` are precisely `Set.range P.point`, and
   every edge of `P.graph` is exposed in Mathlib's sense as the full geometric segment
   `segment ℝ (P.point u) (P.point v)`.
-/

set_option autoImplicit false

@[expose] public section

namespace ShortestShadowPathsOnCubes

section CoreDefs

/-- Bit-string vertex labels of a combinatorial `d`-cube. -/
abbrev Vertex (d : ℕ) := Fin d → Bool

/-- Ambient `d`-dimensional real vector space. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- Real linear objective functional on `Space d`. -/
abbrev Objective (d : ℕ) := Space d →ₗ[ℝ] ℝ

/-- Combinatorial coordinate face: coordinates in `s` may vary, and all others agree with `u`. -/
def box {d : ℕ} (s : Finset (Fin d)) (u : Vertex d) : Set (Vertex d) :=
  {x | ∀ i, i ∉ s → x i = u i}

/-- Complete argmax of `f` over the subset `S`. -/
def winners {X : Type*} (S : Set X) (f : X → ℝ) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x}

/-- Geometric realization of a combinatorial `d`-cube in `ℝ^d`: `2^d` distinct points whose
affine span is `ℝ^d` and whose nonempty exposed vertex sets are precisely the coordinate faces
`box s u`. -/
structure Cube (d : ℕ) where
  point : Vertex d → Space d
  injective : Function.Injective point
  spans : affineSpan ℝ (Set.range point) = ⊤
  faces : ∀ S : Set (Vertex d), S.Nonempty →
    ((∃ a : Objective d, winners Set.univ (fun x => a (point x)) = S) ↔
      ∃ s u, S = box s u)

/-- The realized polytope in its ambient real vector space. -/
def Cube.body {d : ℕ} (P : Cube d) : Set (Space d) :=
  convexHull ℝ (Set.range P.point)

/-- Exposed-edge graph on vertex labels: two distinct vertices are adjacent if and only if
some real linear objective exposes precisely that two-vertex set. -/
def Cube.graph {d : ℕ} (P : Cube d) : SimpleGraph (Vertex d) where
  Adj x y := x ≠ y ∧ ∃ a : Objective d, winners Set.univ (fun z => a (P.point z)) = {x, y}
  symm := ⟨fun _ _ ⟨hne, a, ha⟩ => ⟨hne.symm, a, ha.trans (Set.pair_comm _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Parametric linear objective `w + t • c` evaluated on the vertices of `P`. -/
def pencil {d : ℕ} (P : Cube d) (w c : Objective d) (t : ℝ) (x : Vertex d) : ℝ :=
  w (P.point x) + t * c (P.point x)

/-- Single coordinate flip in direction `i` between two cube vertices. -/
def Flip {d : ℕ} (i : Fin d) (u v : Vertex d) : Prop :=
  u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j

/-- Exact maximizing-set trace over a closed time interval `[a, b]`.
A `dwell` holds a unique maximizer throughout; a `pivot` has a unique interior switching time `τ`
at which precisely the two adjacent edge endpoints maximize; `join` concatenates adjacent
intervals and records each pivot direction once. -/
inductive Trace {d : ℕ} (Q : ℝ → Set (Vertex d)) :
    ℝ → ℝ → Vertex d → Vertex d → List (Fin d) → Prop where
  | dwell {a b u} (hab : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → Q t = {u}) :
      Trace Q a b u u []
  | pivot {a b u v i} (h : Flip i u v) (τ : ℝ) (ha : a < τ) (hb : τ < b)
      (before : ∀ t, a ≤ t → t < τ → Q t = {u})
      (atSwitch : Q τ = {u, v}) (after : ∀ t, τ < t → t ≤ b → Q t = {v}) :
      Trace Q a b u v [i]
  | join {a b c u v z l r} (left : Trace Q a b u v l) (right : Trace Q b c v z r) :
      Trace Q a c u z (l ++ r)

/-- Complete non-degenerate shadow trace of the parametric pencil `w + t • c` over `[0, ∞)`:
a finite-time trace on `[0, T]` followed by constant unique optimality of `v` on `[T, ∞)`. -/
def Shadows {d : ℕ} (P : Cube d) (S : Set (Vertex d)) (w c : Objective d)
    (u v : Vertex d) (steps : List (Fin d)) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ Trace (fun t => winners S (pencil P w c t)) 0 T u v steps ∧
    ∀ t, T ≤ t → winners S (pencil P w c t) = {v}

end CoreDefs

section HeadlineTheorems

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
  sorry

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
  sorry

/-- **Geometric bridge (Exposed faces):**
On the convex body `P.body`, the nonempty exposed sets in Mathlib's sense (`IsExposed ℝ P.body F`)
are precisely the convex hulls of the coordinate faces `box s u`. -/
theorem exposed_iff_box_hull {d : ℕ} (P : Cube d) {F : Set (Space d)} (hF : F.Nonempty) :
    IsExposed ℝ P.body F ↔ ∃ s u, F = convexHull ℝ (P.point '' box s u) := by
  sorry

/-- **Geometric bridge (Extreme points):**
The labelled points `Set.range P.point` are precisely the Mathlib extreme points of `P.body`. -/
theorem extremePoints_body {d : ℕ} (P : Cube d) :
    P.body.extremePoints ℝ = Set.range P.point := by
  sorry

/-- **Geometric bridge (Exposed edges):**
Every edge of the exposed-edge graph `P.graph` is exposed in Mathlib's sense as the full geometric
segment `segment ℝ (P.point u) (P.point v)` in `P.body`. -/
theorem exposed_edge_segment {d : ℕ} (P : Cube d) {u v : Vertex d} (h : P.graph.Adj u v) :
    IsExposed ℝ P.body (segment ℝ (P.point u) (P.point v)) := by
  sorry

end HeadlineTheorems

end ShortestShadowPathsOnCubes
