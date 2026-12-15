/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # The Hoffman–Singleton graph -/

public section

namespace SimpleGraph

open Fin Finset

/-- The Hoffman–Singleton graph on 50 vertices. -/
def hoffmanSingletonGraph : SimpleGraph (Bool × Fin 5 × Fin 5) where
  Adj
  | (false, i₁, j₁), (false, i₂, j₂) => i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)
  | (true, i₁, j₁), (true, i₂, j₂) => i₁ = i₂ ∧ (j₁ + 2 = j₂ ∨ j₂ + 2 = j₁)
  | (false, i₁, j₁), (true, i₂, j₂) | (true, i₂, j₂), (false, i₁, j₁) => i₁ * i₂ + j₁ = j₂
  symm.symm := by lia

variable {i₁ i₂ j₁ j₂ : Fin 5}

@[simp] lemma hoffmanSingletonGraph_adj_false_false :
    hoffmanSingletonGraph.Adj (false, i₁, j₁) (false, i₂, j₂) ↔
    i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) := Iff.rfl

@[simp] lemma hoffmanSingletonGraph_adj_false_true :
    hoffmanSingletonGraph.Adj (false, i₁, j₁) (true, i₂, j₂) ↔ i₁ * i₂ + j₁ = j₂ := Iff.rfl

@[simp] lemma hoffmanSingletonGraph_adj_true_false :
    hoffmanSingletonGraph.Adj (true, i₁, j₁) (false, i₂, j₂) ↔ i₂ * i₁ + j₂ = j₁ := Iff.rfl

@[simp] lemma hoffmanSingletonGraph_adj_true_true :
    hoffmanSingletonGraph.Adj (true, i₁, j₁) (true, i₂, j₂) ↔
    i₁ = i₂ ∧ (j₁ + 2 = j₂ ∨ j₂ + 2 = j₁) := Iff.rfl

end SimpleGraph
