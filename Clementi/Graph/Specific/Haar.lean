/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

/-!
# Haar graphs

Milan Hladnik, Dragan Marušič and Tomaž Pisanski, "Cyclic Haar graphs",
_Discrete Mathematics_ *244* (1), pp. 137–152, 2002.
doi:[10.1016/S0012-365X(01)00064-4](https://doi.org/10.1016/S0012-365X(01)00064-4)
-/

public section

namespace SimpleGraph

variable {X : Type*} [AddCommGroup X] {s : Finset X} {x y : X}

variable (s) in
/-- The Haar graph `H(s)` where `s : Finset X`, consisting of two sets of `|X|` vertices each.
`(0, x) ~ (1, y)` when `y - x ∈ s`. -/
def haarGraph : SimpleGraph (Fin 2 × X) where
  Adj | (0, x), (1, y) | (1, y), (0, x) => y - x ∈ s
      | _, _ => False
  symm.symm := by grind

@[simp, grind .] lemma haarGraph_adj_00 : ¬(haarGraph s).Adj (0, x) (0, y) := id
@[simp, grind =] lemma haarGraph_adj_01 : (haarGraph s).Adj (0, x) (1, y) ↔ y - x ∈ s := Iff.rfl
@[simp, grind =] lemma haarGraph_adj_10 : (haarGraph s).Adj (1, x) (0, y) ↔ x - y ∈ s := Iff.rfl
@[simp, grind .] lemma haarGraph_adj_11 : ¬(haarGraph s).Adj (1, x) (1, y) := id

instance [DecidableEq X] : DecidableRel (haarGraph s).Adj := fun v w ↦
  match v, w with
  | (0, _), (0, _) => inferInstanceAs (Decidable False)
  | (0, _), (1, _) => decidable_of_decidable_of_iff haarGraph_adj_01.symm
  | (1, _), (0, _) => decidable_of_decidable_of_iff haarGraph_adj_10.symm
  | (1, _), (1, _) => inferInstanceAs (Decidable False)

lemma isBipartiteWith_haarGraph : (haarGraph s).IsBipartiteWith {v | v.1 = 0} {v | v.1 = 1} where
  disjoint := by simp [Set.disjoint_left]
  mem_of_adj v w adj := by
    obtain ⟨a, _⟩ := v; obtain ⟨b, _⟩ := w
    fin_cases a <;> fin_cases b <;> simp_all

lemma neighborSet_haarGraph_0 : (haarGraph s).neighborSet (0, x) = {(1, x + k) | k ∈ s} := by
  ext ⟨b, y⟩
  fin_cases b <;> simp [← eq_sub_iff_add_eq']

lemma neighborSet_haarGraph_1 : (haarGraph s).neighborSet (1, y) = {(0, y - k) | k ∈ s} := by
  ext ⟨a, x⟩
  fin_cases a <;> simp [sub_eq_iff_comm]

instance [DecidableEq X] : (haarGraph s).LocallyFinite := fun v ↦
  .subtype (s.image fun k ↦ (v.1 + 1, match v.1 with | 0 => v.2 + k | 1 => v.2 - k)) fun w ↦ by
    obtain ⟨a, x⟩ := v; obtain ⟨b, y⟩ := w
    fin_cases a <;> fin_cases b <;> simp [neighborSet_haarGraph_0, neighborSet_haarGraph_1]

open Finset in
theorem isRegularOfDegree_haarGraph [DecidableEq X] : (haarGraph s).IsRegularOfDegree #s := by
  intro (a, x)
  rw [← card_neighborFinset_eq_degree, neighborFinset_def]
  fin_cases a
  all_goals simp only [Set.toFinset_card, Fintype.card_ofFinset]
  · exact card_image_of_injective _ ((Prod.mk_right_injective _).comp (add_right_injective x))
  · exact card_image_of_injective _ ((Prod.mk_right_injective _).comp sub_right_injective)

/-- The Haar graph automorphism adding `t` to every vertex. -/
def haarAdd (t : X) : haarGraph s ≃g haarGraph s where
  toFun | (a, x) => (a, x + t)
  invFun | (a, x) => (a, x - t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp

@[simp] lemma haarAdd_apply {t : X} {v : Fin 2 × X} : haarAdd (s := s) t v = (v.1, v.2 + t) := (rfl)

/-- The Haar graph involution swapping `(0, 0)` and `(1, 0)`. -/
def haarNeg : haarGraph s ≃g haarGraph s where
  toFun | (a, x) => (a.rev, -x)
  invFun | (a, x) => (a.rev, -x)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [← sub_eq_neg_add]

@[simp] lemma haarNeg_apply {v : Fin 2 × X} : haarNeg (s := s) v = (v.1.rev, -v.2) := (rfl)

theorem isVertexTransitive_haarGraph : (haarGraph s).IsVertexTransitive :=
  .of_exists_iso_apply (0, 0) fun (a, x) ↦ by
    fin_cases a
    · exact ⟨haarAdd x, by simp⟩
    · exact ⟨haarNeg.trans (haarAdd x), by simp⟩

/-- The Pappus graph (Levi graph of the eponymous configuration). -/
abbrev pappusGraph : SimpleGraph (Fin 2 × Fin 3 × Fin 3) := haarGraph {(0, 0), (0, 1), (1, 0)}

/-- The only cubic symmetric graph on 26 vertices. -/
abbrev cubeSym26 : SimpleGraph (Fin 2 × Fin 13) := haarGraph {0, 1, 4}

/-- The Dyck graph (the only cubic symmetric graph on 32 vertices). -/
abbrev dyckGraph : SimpleGraph (Fin 2 × Fin 4 × Fin 4) := haarGraph {(0, 0), (0, 1), (1, 0)}

/-- The only cubic symmetric graph on 38 vertices. -/
abbrev cubeSym38 : SimpleGraph (Fin 2 × Fin 19) := haarGraph {0, 1, 8}

/-- The only cubic symmetric graph on 42 vertices. -/
abbrev cubeSym42 : SimpleGraph (Fin 2 × Fin 21) := haarGraph {0, 1, 5}

/-- The only cubic symmetric graph on 54 vertices. -/
abbrev cubeSym54 : SimpleGraph (Fin 2 × Fin 3 × Fin 9) := haarGraph {(0, 0), (0, 1), (1, 2)}

/-- F56A in the Foster census (1-arc-transitive). -/
abbrev cubeSym56A : SimpleGraph (Fin 2 × Fin 2 × Fin 14) := haarGraph {(0, 0), (0, 1), (1, 3)}

/-- F98A in the Foster census (2-arc-transitive). -/
abbrev cubeSym98A : SimpleGraph (Fin 2 × Fin 7 × Fin 7) := haarGraph {(0, 0), (0, 1), (1, 0)}

/-- F98B in the Foster census (1-arc-transitive). -/
abbrev cubeSym98B : SimpleGraph (Fin 2 × Fin 49) := haarGraph {0, 1, 19}

end SimpleGraph
