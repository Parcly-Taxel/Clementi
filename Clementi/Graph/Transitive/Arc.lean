/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Arcs and `k`-arc-transitivity -/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- A walk is a `k`-arc if it has length `k` and does not immediately backtrack
(adjacent edges are different, but the arc as a whole can repeat edges). -/
structure Walk.IsArc {u v : V} (p : G.Walk u v) (k : ℕ) : Prop where
  /-- The walk has length `k` -/
  length : p.length = k
  /-- Adjacent edges in the walk are different -/
  isChain_ne : p.edges.IsChain (· ≠ ·)

/-- A graph is `k`-arc-transitive if every two `k`-arcs are related by an automorphism. -/
def IsArcTransitive (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {u₁ v₁ u₂ v₂} (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂),
    p₁.IsArc k → p₂.IsArc k → ∃ f : G ≃g G, p₁.support.map f = p₂.support

lemma isArcTransitive_iff :
    G.IsArcTransitive k ↔ ∀ {u₁ v₁ u₂ v₂} (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂),
      p₁.IsArc k → p₂.IsArc k → ∃ f : G ≃g G, p₁.support.map f = p₂.support := .rfl

alias ⟨IsArcTransitive.exists_iso, _⟩ := isArcTransitive_iff

protected lemma IsArcTransitive.congr (arct : G.IsArcTransitive k) (f : G ≃g H) :
    H.IsArcTransitive k := fun {u₁ v₁ u₂ v₂} p₁ p₂ hp₁ hp₂ ↦ by
  sorry

@[simp] lemma isArcTransitive_zero : G.IsArcTransitive 0 ↔ G.IsVertexTransitive := by
  sorry

@[simp] lemma isArcTransitive_one : G.IsArcTransitive 1 ↔ G.IsSymmetric := by
  sorry

end SimpleGraph
