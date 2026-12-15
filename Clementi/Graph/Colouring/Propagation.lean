/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Propagation of known colours across colourings -/

public section

namespace SimpleGraph.Coloring

section

variable {V α : Type*} {G : SimpleGraph V} (C : G.Coloring α) (v : V)

lemma propagate_set (s : Set α) (h : ∀ a ∉ s, ∃ w, G.Adj v w ∧ C w = a) : C v ∈ s := by
  grind [C.valid]

/-- "Unit propagation" for graph colouring. If a vertex's neighbours use all colours but one,
the vertex has the last colour. -/
lemma propagate_unit (a : α) (h : ∀ b ≠ a, ∃ w, G.Adj v w ∧ C w = b) : C v = a :=
  C.propagate_set v {a} (by simpa)

/-- A vertex's neighbours cannot use every colour available. -/
lemma not_forall_exists_adj_apply_eq : ¬∀ a, ∃ w, G.Adj v w ∧ C w = a := fun h ↦ by
  simpa using C.propagate_set v ∅ (by simpa)

end

/-- When `cycleGraph 5` is 3-coloured, the colours are some permutation of `01212`
starting from some vertex. -/
theorem exists_of_cycleGraph_five_three (C : (cycleGraph 5).Coloring (Fin 3)) :
    ∃ a, ∃ p : Equiv.Perm (Fin 3),
    C a = p 0 ∧ C (a + 1) = p 1 ∧ C (a + 2) = p 2 ∧ C (a + 3) = p 1 ∧ C (a + 4) = p 2 := by
  obtain ⟨c₀, ua⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul C (n := 2) (by simp)
  have χ := (chromaticNumber_cycleGraph_of_odd 5 (by lia) (by lia)).ge
  rw [ENat.ofNat_eq_natCast_ofNat, le_chromaticNumber_iff_forall_surjective] at χ
  obtain ⟨a, Ca⟩ := χ C c₀
  replace ua (x) (Cx : C x = c₀) : x = a := by
    contrapose! ua
    simp_rw [Nat.succ_le_iff, Finset.one_lt_card, Finset.mem_filter_univ]
    exact ⟨x, Cx, a, Ca, ua⟩
  let f : Fin 3 → Fin 3 | 0 => C a | 1 => C (a + 1) | 2 => C (a + 2)
  have bf : f.Injective := by
    suffices C (a + 1) ≠ C (a + 2) by intro; grind
    exact C.valid (by simp [cycleGraph])
  rw [Finite.injective_iff_bijective] at bf
  refine ⟨a, Equiv.ofBijective f bf, by simp [f], by simp [f], by simp [f], ?_⟩
  have n₂₃ : C (a + 2) ≠ C (a + 3) := C.valid (by simp [cycleGraph])
  have n₃₄ : C (a + 3) ≠ C (a + 4) := C.valid (by simp [cycleGraph])
  grind [Equiv.apply_eq_iff_eq]

end SimpleGraph.Coloring
