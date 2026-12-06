# Shortest Shadow Paths and Simultaneous Endpoint Catalogs on Combinatorial Cubes (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib answering **Open Problem 3.5** of Alexander E.
Black (*Mathematical Programming*, 2026; `arXiv:2403.04886v2`) in the negative for every geometric
realization of every combinatorial $d$-cube:

> **Open Problem 3.5 (Black, 2026):** For each $n \in \mathbb{N}$, does there exist an
> $n$-dimensional combinatorial cube $C_n$ for which every shadow path between a fixed pair of
> vertices of $C_n$ is of length exponential in $n$?

We prove that the answer is **no** in the strongest possible geometric sense, with no lattice,
parallelism, or non-degeneracy assumptions on the cube realization or target objective:

1. **Theorem 1 (`shortestShadowPaths`) — Fixed-objective shortest shadow paths:** For every
   dimension $d$, every full-dimensional geometric realization $P \subset \mathbb{R}^d$ of a
   combinatorial $d$-cube, every starting vertex $u$, and every linear target objective $c$
   (including degenerate objectives whose maximizing face $F$ has positive dimension), there exists
   an auxiliary linear objective $w$ uniquely maximized on $P.\mathrm{body}$ at $P.\mathrm{point}\ u$
   whose parametric pencil $w + t c$ ($t \ge 0$) traces a non-degenerate shadow path to the unique
   vertex $v \in F$ closest to $u$ in the exposed-edge graph $P.\mathrm{graph}$, making exactly
   $\operatorname{dist}_{P.\mathrm{graph}}(u, v) \le d$ pivots.
2. **Theorem 2 (`endpointCatalog`) — Simultaneous endpoint catalogs:** For every realized
   combinatorial $d$-cube $P$ and every prescribed ordering $\sigma : \mathrm{Fin}\ d \simeq \mathrm{Fin}\ d$
   of the coordinate directions, there exist two vertex-indexed families of strictly exposing linear
   objectives $u \mapsto w_u$ and $v \mapsto c_v$ such that, for **all** ordered pairs $(u, v)$
   simultaneously, the pencil $w_u + t c_v$ ($t \ge 0$) traces the exact geodesic flipping the
   differing coordinates of $u$ and $v$ in the prescribed order $\sigma$.
3. **Geometric bridges (`exposed_iff_box_hull`, `extremePoints_body`, `exposed_edge_segment`):**
   The combinatorial `Cube d` specification directly recovers Mathlib's convex geometry on
   `P.body = convexHull ℝ (Set.range P.point)`: its nonempty `IsExposed ℝ P.body` faces are
   precisely the convex hulls of the coordinate faces `box s u`, its `extremePoints ℝ` are
   precisely `Set.range P.point`, and every edge of `P.graph` is exposed as the full line segment
   `segment ℝ (P.point u) (P.point v)`.

## Headline theorems (`Challenge.lean`)

All five headline theorems are listed in `comparator.json` and checked against `Solution.lean` by
Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `ShortestShadowPathsOnCubes.shortestShadowPaths` | Fixed target `c`, start `u` $\implies$ auxiliary `w` uniquely maximized on `P.body` at `P.point u` whose shadow traces a non-degenerate path of length `P.graph.dist u v ≤ d` to the unique nearest vertex `v ∈ F` |
| `ShortestShadowPathsOnCubes.endpointCatalog` | Prescribed coordinate order `order : Fin d ≃ Fin d` $\implies$ catalogs `w, c : Vertex d → Objective d` routing every ordered pair `(u, v)` along `(List.ofFn order).filter (fun i => u i != v i)` |
| `ShortestShadowPathsOnCubes.exposed_iff_box_hull` | `IsExposed ℝ P.body F ↔ ∃ s u, F = convexHull ℝ (P.point '' box s u)` for every nonempty `F` |
| `ShortestShadowPathsOnCubes.extremePoints_body` | `P.body.extremePoints ℝ = Set.range P.point` |
| `ShortestShadowPathsOnCubes.exposed_edge_segment` | `P.graph.Adj u v → IsExposed ℝ P.body (segment ℝ (P.point u) (P.point v))` |

## Proof overview

- **Fixed-objective construction (`FixedObjective.lean`, `GraphDistance.lean`):** Given $c$ with
  maximizing face $F$, let $v \in F$ be the unique vertex agreeing with $F$ on its fixed
  coordinates and with $u$ on the remaining $k = \operatorname{dist}(u, v) \le d$ coordinates, so
  $v$ uniquely maximizes $c$ on the minimal cubical face $G$ containing $u$ and $v$. Proceeding
  by strong induction on the dimension $k$ of $G$, any runner-up $x \in G \setminus \{v\}$ for $c$
  must be adjacent to $v$ in $G$ (`runner_flip`), flipping one coordinate $i$ to $u_i$. Even when
  several vertices tie for second place on $G$, $x$ is the *unique* maximizer of $c$ on the
  opposite facet $G_i$ containing $u$ and $x$. Recursively obtaining a shortest shadow on $G_i$,
  tilting the initial objective by a large positive multiple of an exposing functional for $G_i$
  (`lift_prefix`) preserves the entire finite prefix on $G$, and `append_runner` appends the single
  non-degenerate pivot $x \to v$. Finally, `graph_distance` identifies `P.graph.dist` with Hamming
  distance and `maximizing_face` upgrades vertex-level exposure to `winners P.body w = {P.point u}`.
- **Simultaneous endpoint catalogs (`FacetWeights.lean`, `CatalogScores.lean`, `CatalogWindows.lean`, `EndpointCatalog.lean`):**
  Normalize supporting facet inequalities so every non-incident vertex has slack in $[1, \mathrm{cap}]$
  (`facetData_exists`). For a sufficiently large scale $M > 2d \cdot \mathrm{cap}$, set
  $$w_u = \sum_{j=0}^{d-1} M^{2d + 2j + 2}\, n_{\sigma(j)}(u), \qquad c_v = \sum_{j=0}^{d-1} M^{2d - 2j}\, n_{\sigma(j)}(v).$$
  Inside each disjoint time window $[M^{4i+1}, M^{4i+3}]$, `power_separates` forces the $d-1$
  dominant facets to isolate the $i$-th edge, switching strictly once at a unique interior crossing
  if $u(\sigma(i)) \ne v(\sigma(i))$ and dwelling strictly otherwise (`one_window`).

## Module layout

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `ShortestShadowPathsOnCubes/ChallengeDefs.lean` — shared core definitions (`Vertex`, `Space`,
  `Objective`, `box`, `winners`, `Cube`, `Cube.body`, `Cube.graph`, `pencil`, `Flip`, `Trace`,
  `Shadows`), byte-identical with `Challenge.lean`.
- `ShortestShadowPathsOnCubes/FinitePencils.lean` — finite-set argmax lemmas, affine interval
  comparison, `finite_tilt`, and `expose_inside`.
- `ShortestShadowPathsOnCubes/CubicalFaces.lean` — coordinate-face exposure and the `runner_flip`
  adjacency lemma.
- `ShortestShadowPathsOnCubes/ExposedGeometry.lean` — `maximizing_face` lifting vertex argmax to
  the full convex hull `P.body`.
- `ShortestShadowPathsOnCubes/RealizedFaces.lean` — proofs of `exposed_iff_box_hull`,
  `extremePoints_body`, and `exposed_edge_segment`.
- `ShortestShadowPathsOnCubes/Windows.lean` — `Trace` combinators and exact interior edge crossing
  (`crossing`).
- `ShortestShadowPathsOnCubes/Extension.lean` — `lift_prefix`, `stable_from`, and `append_runner`.
- `ShortestShadowPathsOnCubes/FixedObjective.lean` — backward runner-up induction (`fixedObjective`).
- `ShortestShadowPathsOnCubes/GraphDistance.lean` — identification of `P.graph.dist` with Hamming
  distance and proof of `shortestShadowPaths`.
- `ShortestShadowPathsOnCubes/FacetWeights.lean` — normalized supporting facet data (`FacetData`)
  and power-separation lemma (`power_separates`).
- `ShortestShadowPathsOnCubes/CatalogScores.lean` — source/target catalog objectives and sampled
  score dominance (`sampled_compare`).
- `ShortestShadowPathsOnCubes/CatalogWindows.lean` — prefix vertices, window endpoint uniqueness,
  and off-edge separation (`edge_sample`).
- `ShortestShadowPathsOnCubes/EndpointCatalog.lean` — proof of `endpointCatalog`.
- `ShortestShadowPathsOnCubes.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

All proofs use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Prior-art search summary

On 2026-12-05 and 2026-12-06, we ran structured searches across 12 public venues (GitHub
issues/PRs/repos/code, `google-deepmind/formal-conjectures`, Palomar Registry API,
`lefttosolve2/open-math-agents`, arXiv, OpenAlex, Hexagon Math, Zenodo, `isitsolved.com`, and five
watched public AI-math/Lean repositories) using 11 query strings, plus a live OpenAlex
forward-citation audit of all 7 works citing Black (`10.1007/s10107-026-02325-5` /
`arXiv:2403.04886`). No prior negative resolution of Open Problem 3.5 or simultaneous endpoint
catalog theorem on combinatorial cubes was found in the searched venues. Zero hits in public APIs
do not prove absolute priority; unpublished work, conference talks, or literature outside the
searched venues cannot be ruled out.

## References

- A. E. Black, *Exponential Lower Bounds for Many Pivot Rules for the Simplex Method*, Mathematical
  Programming (2026), [DOI:10.1007/s10107-026-02325-5](https://doi.org/10.1007/s10107-026-02325-5)
  ([arXiv:2403.04886](https://arxiv.org/abs/2403.04886)).
- S. Gass and T. Saaty, *The computational algorithm for the parametric objective function*, Naval
  Research Logistics Quarterly 2(1–2) (1955), 39–45,
  [DOI:10.1002/nav.3800020106](https://doi.org/10.1002/nav.3800020106).
- M. Blanchard, J. A. De Loera, and Q. Louveaux, *On the Length of Monotone Paths in Polyhedra*,
  SIAM Journal on Discrete Mathematics 35(3) (2021), 1746–1768,
  [DOI:10.1137/20m1315646](https://doi.org/10.1137/20m1315646)
  ([arXiv:2001.09575](https://arxiv.org/abs/2001.09575)).
- A. E. Black, *Small Shadows of Lattice Polytopes*,
  [arXiv:2204.09129](https://arxiv.org/abs/2204.09129) (2022).
- A. E. Black and R. Steiner, *Finding Short Paths on Simple Polytopes*,
  [arXiv:2603.05482](https://arxiv.org/abs/2603.05482) (2026).
- A. E. Black and L. Xue, *Any Proof of Polynomial Hirsch Must be Completely Incoherent*,
  [arXiv:2607.11628](https://arxiv.org/abs/2607.11628) (2026).

## License

MIT License (see `LICENSE`).
