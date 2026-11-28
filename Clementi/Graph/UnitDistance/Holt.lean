/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Holt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

/-!
# The Holt graph is a unit-distance graph

I discovered this embedding (which has no vertices lying on non-incident edges) in April 2021:
https://github.com/Parcly-Taxel/Shibuya/commit/9fef98b849656d219d103ca955735b266169e666

Let `r₀ = 0.674645...`, `r₁ = 0.630229...` and `r₂ = 0.384270...` be the square roots of
the three (positive) roots of `3x^3 - 3x^2 + (3-³√9)x + 2-³√9`. Then `(0, 0), (0, 1), (0, 2)` in
`holtGraph` are placed at `(r₀, 0), (-r₁, 0), (-r₂, 0)` respectively.
`(a, b)` is the rotation by `2π/9 * 4^b` about the origin of `(0, b)`.
-/

public section

/-- Notation for the Euclidean plane. -/
notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace SimpleGraph

/-- A unit-distance embedding of the Holt graph. -/
def holtUnitDistEmbedding : holtGraph.UnitDistEmbedding E2 where
  p := sorry
  unit_dist := sorry

end SimpleGraph
