/-
Copyright (c) 2027 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Specific.Haar
public import Clementi.Graph.Transitive.Arc
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Clementi.Graph.Girth.Lemmas

/-! # The Heawood graph -/

public section

namespace SimpleGraph

/-- The *Heawood graph*. -/
abbrev heawoodGraph : SimpleGraph (Fin 2 × Fin 7) := haarGraph {0, 1, 3}

theorem girth_heawoodGraph : heawoodGraph.girth = 6 := by
  suffices heawoodGraph.girth ≠ 4 by
    let p : heawoodGraph.Walk (0, 0) (0, 0) :=
      .ofSupport [(0, 0), (1, 1), (0, 1), (1, 2), (0, 2), (1, 3), (0, 0)] (by simp) (by simp)
    have cp : p.IsCycle := ⟨⟨by simp [p], by simp [p]⟩, by simp [p]⟩
    have nac := not_isAcyclic_iff_exists_isCycle.mpr ⟨_, _, cp⟩
    have ub : heawoodGraph.girth ≤ 6 := cp.girth_le_length
    have ev : Even heawoodGraph.girth := isBipartiteWith_haarGraph.isBipartite.even_girth
    grind [heawoodGraph.three_le_girth nac]
  suffices ∀ v w, v ≠ w → ¬(heawoodGraph.commonNeighbors v w).Nontrivial by
    contrapose! this
    exact exists_nontrivial_commonNeighbors_of_girth_eq_four this
  unfold Set.Nontrivial
  decide

theorem isArcTransitive_heawoodGraph : heawoodGraph.IsArcTransitive 4 := by
  sorry

end SimpleGraph
