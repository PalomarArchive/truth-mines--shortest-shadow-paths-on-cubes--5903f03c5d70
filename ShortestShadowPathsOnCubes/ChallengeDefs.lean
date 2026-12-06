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
# Shared Core Definitions for Shortest Shadow Paths on Combinatorial Cubes

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end ShortestShadowPathsOnCubes
