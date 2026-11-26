/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Common.Fin
public import Clementi.Graph.Transitive

/-!
# The Holt graph
-/

public section

namespace SimpleGraph

open Fin Finset

/-- The Holt graph on 27 vertices. -/
def holtGraph : SimpleGraph (Fin 9 × Fin 3) where
  Adj | (a₁, b₁), (a₂, b₂) =>
        (4 * a₁ + 1 = a₂ ∨ 4 * a₁ - 1 = a₂) ∧ b₁ = b₂ + 1 ∨
        (4 * a₂ + 1 = a₁ ∨ 4 * a₂ - 1 = a₁) ∧ b₂ = b₁ + 1
  symm.symm := by tauto

@[simp] lemma holtGraph_adj {a₁ a₂ : Fin 9} {b₁ b₂ : Fin 3} :
    (holtGraph).Adj (a₁, b₁) (a₂, b₂) ↔
    (4 * a₁ + 1 = a₂ ∨ 4 * a₁ - 1 = a₂) ∧ b₁ = b₂ + 1 ∨
    (4 * a₂ + 1 = a₁ ∨ 4 * a₂ - 1 = a₁) ∧ b₂ = b₁ + 1 := Iff.rfl

instance : DecidableRel holtGraph.Adj := fun _ _ ↦ by
  rw [holtGraph_adj]; infer_instance

end SimpleGraph
