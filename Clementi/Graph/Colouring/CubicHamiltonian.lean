/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Clementi.Common.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# A cubic Hamiltonian graph is 3-edge-colourable

We use this intuitive (use two colours for the Hamiltonian cycle and the third for the leftover
matching) but slightly tricky to formalise fact to show that the Petersen graph is non-Hamiltonian.
If it were Hamiltonian there would be a 3-edge-colouring, but we can show there is none.

## LLM usage

Codex produced a first draft of the proof, which was then heavily refactored and golfed.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- Construct an edge colouring of `G` from a symmetric function on vertex pairs that assigns
different colours to the incident edges at each vertex. -/
def lineGraphColoring {α : Type*} (c : V → V → α)
    (sc : ∀ x y, c x y = c y x) (ic : ∀ o, (G.neighborSet o).InjOn (c o)) :
    G.lineGraph.Coloring α := by
  refine .mk (·.val.lift ⟨c, sc⟩) ?_
  intro ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ inc
  cases e₁ using Sym2.inductionOn with | _ v₁ w₁
  cases e₂ using Sym2.inductionOn with | _ v₂ w₂
  simp_rw [Sym2.lift_mk]
  rw [lineGraph_adj_iff_exists] at inc
  obtain ⟨hn, o, mo₁, mo₂⟩ := inc
  rw [Sym2.mem_iff] at mo₁ mo₂
  obtain rfl | rfl := mo₁ <;> obtain rfl | rfl := mo₂
  all_goals simp only [← Subtype.coe_ne_coe, Sym2.eq_swap, Sym2.congr_left.ne] at hn
  · exact (ic o).ne a₁ a₂ hn
  · exact sc o v₂ ▸ (ic o).ne a₁ a₂.symm hn
  · exact sc o v₁ ▸ (ic o).ne a₁.symm a₂ hn
  · exact sc o v₁ ▸ sc o v₂ ▸ (ic o).ne a₁.symm a₂.symm hn

lemma colorable_lineGraph_of_symm_of_injOn {n : ℕ} (c : V → V → Fin n)
    (sc : ∀ x y, c x y = c y x) (ic : ∀ o, (G.neighborSet o).InjOn (c o)) :
    G.lineGraph.Colorable n := ⟨G.lineGraphColoring c sc ic⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

open Finset in
/-- A cubic Hamiltonian graph is 3-edge-colourable ("class 1" of Vizing's theorem). -/
theorem class_1_of_cubic_of_isHamiltonian (cub : G.IsRegularOfDegree 3) (ham : G.IsHamiltonian) :
    G.lineGraph.Colorable 3 := by
  -- If there are no vertices the result is trivial, else `Fintype.card V` is even and `≥ 4`
  obtain _ | nzV := isEmpty_or_nonempty V
  · exact Colorable.of_isEmpty 3
  have eV := G.even_card_odd_degree_vertices
  rw [filter_true_of_mem fun v _ ↦ by lia [cub v], card_univ] at eV
  have cV : 4 ≤ Fintype.card V := by
    rw [← Fintype.card_pos_iff] at nzV
    grind [show Fintype.card V ≠ 2 from fun h ↦ not_isHamiltonian_of_card_eq_two h ham]
  -- From the Hamiltonian cycle construct a suitable enumeration of the vertices and `c` itself
  rw [isHamiltonian_iff_cycleGraph_isContained (by lia)] at ham
  obtain ⟨f⟩ := ham
  have bf := (Fintype.bijective_iff_injective_and_card f).mpr (by simpa using f.injective)
  let e := Equiv.ofBijective _ bf
  let c v w : Fin 3 :=
    if e.symm v + 1 = e.symm w then ⟨(e.symm v) % 2, by lia⟩ else
    if e.symm w + 1 = e.symm v then ⟨(e.symm w) % 2, by lia⟩ else 2
  -- Prove `c`'s required properties
  have n20 : (2 : Fin (Fintype.card V)) ≠ 0 := by
    rw [← Fin.val_ne_zero_iff, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by lia)]
    exact two_ne_zero
  refine colorable_lineGraph_of_symm_of_injOn c (fun _ _ ↦ by apply ite_ite_comm; grind)
    fun o x ax y ay cxy ↦ ?_
  have fe v : f (e.symm v) = v := e.apply_symm_apply v
  have l4 : #{x, y, f (e.symm o + 1), f (e.symm o - 1)} ≤ #(G.neighborFinset o) := by
    apply card_le_card
    simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset]
    have m1 := @Nat.mod_eq_of_lt 1 (Fintype.card V) (by lia)
    replace fe {i} (adj : (cycleGraph _).Adj (e.symm o) i) : G.Adj o (f i) := by
      simpa [fe] using f.toHom.map_adj adj
    refine ⟨ax, ay, fe ?_, fe ?_⟩ <;> simp [cycleGraph_adj', m1]
  by_contra nxy
  have c4 : #{x, y, f (e.symm o + 1), f (e.symm o - 1)} = 4 := by
    rw [← fe x, ← fe y]
    have nn : e.symm x ≠ e.symm o + 1 ∧ e.symm x ≠ e.symm o - 1 ∧ e.symm y ≠ e.symm o + 1 ∧
        e.symm y ≠ e.symm o - 1 ∧ e.symm o + 1 ≠ e.symm o - 1 := by
      grind [Fin.not_succ_modEq_self_of_even]
    simp [bf.injective.eq_iff, nxy, nn]
  lia [card_neighborFinset_eq_degree, cub o]

end SimpleGraph
