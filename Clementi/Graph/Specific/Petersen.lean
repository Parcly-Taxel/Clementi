/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Specific.I
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Petersen graph and its salient properties
-/

public section

namespace SimpleGraph

/-- The **Petersen graph**. -/
abbrev petersenGraph : SimpleGraph (Fin 2 × Fin 5) := iGraph 1 2

theorem isSRGWith_petersenGraph : petersenGraph.IsSRGWith 10 3 0 1 where
  card := by simp
  regular := isRegularOfDegree_iGraph _ (by lia) (by lia)
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

theorem girth_petersenGraph : petersenGraph.girth = 5 := by
  let p : petersenGraph.Walk (0, 0) (0, 0) :=
    .ofSupport [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 0)] (by simp) (by simp)
  have cp : p.IsCycle := ⟨⟨by simp [p], by simp [p]⟩, by simp [p]⟩
  have nac := not_isAcyclic_iff_exists_isCycle.mpr ⟨_, _, cp⟩
  suffices petersenGraph.girth ≠ 3 ∧ petersenGraph.girth ≠ 4 by
    have ub : petersenGraph.girth ≤ 5 := cp.girth_le_length
    lia [petersenGraph.three_le_girth nac]
  rw [← exists_girth_eq_length] at nac
  obtain ⟨v₀, w, cw, hg⟩ := nac
  constructor <;> by_contra eg <;> rw [eg] at hg
  · -- A triangle would mean two adjacent vertices have a common neighbour,
    -- but any two adjacent vertices in the Petersen graph have no common neighbours.
    have sv := w.length_support
    rw [← hg, List.length_eq_four] at sv
    obtain ⟨v₀', v₁, v₂, v₀'', cs⟩ := sv
    have : v₀' = v₀ := by grind [w.head_support]
    have : v₀'' = v₀ := by grind [w.getLast_support]
    subst v₀' v₀''
    obtain ⟨a₀₁, a₁₂, a₂₀⟩ : petersenGraph.Adj v₀ v₁ ∧ petersenGraph.Adj v₁ v₂ ∧
        petersenGraph.Adj v₂ v₀ := by grind [w.isChain_adj_support]
    have key := isSRGWith_petersenGraph.of_adj _ _ a₀₁
    rw [Fintype.card_eq_zero_iff, Set.isEmpty_coe_sort] at key
    grind [petersenGraph.mem_commonNeighbors.mpr ⟨a₂₀.symm, a₁₂⟩]
  · -- A quadrilateral would mean two vertices have two common neighbours,
    -- but any two vertices in the Petersen graph have at most one common neighbour.
    have sv := w.length_support
    simp_rw [← hg, List.length_eq_succ_iff, List.length_eq_zero_iff, existsAndEq, and_true] at sv
    obtain ⟨v₀', v₁, v₂, v₃, v₀'', cs⟩ := sv
    have : v₀' = v₀ := by grind [w.head_support]
    have : v₀'' = v₀ := by grind [w.getLast_support]
    subst v₀' v₀''
    obtain ⟨a₀₁, a₁₂, a₂₃, a₃₀⟩ : petersenGraph.Adj v₀ v₁ ∧ petersenGraph.Adj v₁ v₂ ∧
        petersenGraph.Adj v₂ v₃ ∧ petersenGraph.Adj v₃ v₀ := by grind [w.isChain_adj_support]
    obtain ⟨n₀₂, n₁₃⟩ : v₀ ≠ v₂ ∧ v₁ ≠ v₃ := by grind [cw.support_nodup]
    by_cases a₀₂ : petersenGraph.Adj v₀ v₂
    · have key := isSRGWith_petersenGraph.of_adj _ _ a₀₂
      rw [Fintype.card_eq_zero_iff, Set.isEmpty_coe_sort] at key
      grind [petersenGraph.mem_commonNeighbors.mpr ⟨a₀₁, a₁₂.symm⟩]
    · have key := isSRGWith_petersenGraph.of_not_adj n₀₂ a₀₂
      rw [Set.fintypeCard_eq_ncard] at key
      refine absurd key (ne_of_gt ?_)
      rw [Set.one_lt_ncard_iff]
      exact ⟨_, _, petersenGraph.mem_commonNeighbors.mpr ⟨a₀₁, a₁₂.symm⟩,
        petersenGraph.mem_commonNeighbors.mpr ⟨a₃₀.symm, a₂₃⟩, n₁₃⟩

/-- An explicit 3-colouring of the Petersen graph. -/
def petersenGraph3Col : petersenGraph.Coloring (Fin 3) where
  toFun | (0, 0) | (1, 2) | (1, 3) => 0
        | (0, 1) | (0, 3) | (1, 4) => 1
        | _ => 2
  map_rel' := by decide

theorem chromaticNumber_petersenGraph : petersenGraph.chromaticNumber = 3 := by
  let p : petersenGraph.Walk (0, 0) (0, 0) :=
    .ofSupport [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 0)] (by simp) (by simp)
  have c : petersenGraph.Colorable 3 := ⟨petersenGraph3Col⟩
  exact le_antisymm c.chromaticNumber_le (p.three_le_chromaticNumber_of_odd_loop (by decide))

end SimpleGraph
