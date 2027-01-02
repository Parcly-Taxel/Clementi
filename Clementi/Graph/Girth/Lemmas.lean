/-
Copyright (c) 2027 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # Extra lemmas on graph girth -/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma girth_eq_three_iff_exists_nonempty_commonNeighbors :
    G.girth = 3 ↔ ∃ v w, G.Adj v w ∧ (G.commonNeighbors v w).Nonempty := by
  refine ⟨fun gG ↦ ?_, ?_⟩
  · have nac : ¬G.IsAcyclic := by simp [gG, ← girth_eq_zero]
    rw [← exists_girth_eq_length] at nac
    obtain ⟨v₀, w, cw, hg⟩ := nac
    have sv := w.length_support
    rw [← hg, gG, List.length_eq_four] at sv
    obtain ⟨v₀', v₁, v₂, v₀'', cs⟩ := sv
    have : v₀' = v₀ := by grind [w.head_support]
    have : v₀'' = v₀ := by grind [w.getLast_support]
    subst v₀' v₀''
    obtain ⟨a₀₁, a₁₂, a₂₀⟩ : G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₀ := by
      grind [w.isChain_adj_support]
    exact ⟨_, _, a₀₁, _, a₂₀.symm, a₁₂⟩
  · rintro ⟨v, w, avw, nec⟩
    obtain ⟨x, avx : G.Adj v x, awx : G.Adj w x⟩ := nec
    let t : G.Walk v v := .ofSupport [v, w, x, v] (by simp) (by grind [adj_comm])
    have ct : t.IsCycle := ⟨⟨by simp [t, avw.ne', avx.ne, awx.ne], by simp [t]⟩,
      by simp [t, avw.ne', avx.ne', awx.ne]⟩
    simpa [t, girth_eq_iff_egirth_eq] using le_antisymm ct.egirth_le_length three_le_egirth

lemma exists_nontrivial_commonNeighbors_of_girth_eq_four (gG : G.girth = 4) :
    ∃ v w, v ≠ w ∧ (G.commonNeighbors v w).Nontrivial := by
  have nac : ¬G.IsAcyclic := by simp [gG, ← girth_eq_zero]
  rw [← exists_girth_eq_length] at nac
  obtain ⟨v₀, w, cw, hg⟩ := nac
  have sv := w.length_support
  simp_rw [← hg, gG, List.length_eq_succ_iff, List.length_eq_zero_iff, existsAndEq, and_true] at sv
  obtain ⟨v₀', v₁, v₂, v₃, v₀'', cs⟩ := sv
  have : v₀' = v₀ := by grind [w.head_support]
  have : v₀'' = v₀ := by grind [w.getLast_support]
  subst v₀' v₀''
  obtain ⟨a₀₁, a₁₂, a₂₃, a₃₀⟩ : G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ := by
    grind [w.isChain_adj_support]
  obtain ⟨n₀₂, n₁₃⟩ : v₀ ≠ v₂ ∧ v₁ ≠ v₃ := by grind [cw.support_nodup]
  exact ⟨_, _, n₀₂, _, ⟨a₀₁, a₁₂.symm⟩, _, ⟨a₃₀.symm, a₂₃⟩, n₁₃⟩

lemma IsBipartite.even_girth (bG : G.IsBipartite) : Even G.girth := by
  by_cases nac : G.IsAcyclic
  · grind [girth_eq_zero]
  contrapose bG
  rw [← exists_girth_eq_length] at nac
  obtain ⟨v₀, w, cw, hg⟩ := nac
  have χ : (2 + 1 : ℕ∞) ≤ _ := w.three_le_chromaticNumber_of_odd_loop (by grind)
  rw [ENat.add_one_le_iff (by simp)] at χ
  rwa [← chromaticNumber_le_two_iff_isBipartite, not_le]

end SimpleGraph
