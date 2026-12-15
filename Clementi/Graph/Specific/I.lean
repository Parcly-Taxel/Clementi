/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # I-graphs -/

public section

namespace SimpleGraph

variable {n : ℕ}

/-- The I-graph `I(n,j,k)`, consisting of two rings of `n` vertices each.
`(0, x + j) ~ (0, x) ~ (1, x) ~ (1, x + k)`. -/
def iGraph (j k : Fin n) (_ := j.neZero) (hj : j ≠ 0 := by lia) (hk : k ≠ 0 := by lia) :
    SimpleGraph (Fin 2 × Fin n) where
  Adj | (0, x), (0, y) => x + j = y ∨ y + j = x
      | (1, x), (1, y) => x + k = y ∨ y + k = x
      | (0, x), (1, y) | (1, y), (0, x) => x = y
  symm.symm := by lia

variable {j k x y : Fin n} (_ := j.neZero) {hj : j ≠ 0} {hk : k ≠ 0}

@[simp, grind =] lemma iGraph_adj_00 :
    (iGraph j k _ hj hk).Adj (0, x) (0, y) ↔ x + j = y ∨ y + j = x := Iff.rfl

@[simp, grind =] lemma iGraph_adj_01 : (iGraph j k _ hj hk).Adj (0, x) (1, y) ↔ x = y := Iff.rfl

@[simp, grind =] lemma iGraph_adj_10 : (iGraph j k _ hj hk).Adj (1, y) (0, x) ↔ x = y := Iff.rfl

@[simp, grind =] lemma iGraph_adj_11 :
    (iGraph j k _ hj hk).Adj (1, x) (1, y) ↔ x + k = y ∨ y + k = x := Iff.rfl

instance : DecidableRel (iGraph j k _ hj hk).Adj := fun (a, x) (b, y) ↦
  match a, b with
  | 0, 0 => inferInstanceAs <| Decidable (x + j = y ∨ y + j = x)
  | 0, 1 => inferInstanceAs <| Decidable (x = y)
  | 1, 0 => inferInstanceAs <| Decidable (y = x)
  | 1, 1 => inferInstanceAs <| Decidable (x + k = y ∨ y + k = x)

lemma neighborFinset_iGraph_0 :
    (iGraph j k _ hj hk).neighborFinset (0, x) = {(1, x), (0, x + j), (0, x - j)} := by
  ext ⟨a, _⟩; fin_cases a <;> simp [eq_comm, eq_sub_iff_add_eq]

lemma neighborFinset_iGraph_1 :
    (iGraph j k _ hj hk).neighborFinset (1, y) = {(0, y), (1, y + k), (1, y - k)} := by
  ext ⟨a, _⟩; fin_cases a <;> simp [eq_comm, eq_sub_iff_add_eq]

theorem isRegularOfDegree_iGraph (dj : j + j ≠ 0) (dk : k + k ≠ 0) :
    (iGraph j k _ hj hk).IsRegularOfDegree 3 := fun (a, _) ↦ by
  match a with
  | 0 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_0]; grind
  | 1 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_1]; grind

lemma iGraph_neg_left : iGraph j k _ hj hk = iGraph (-j) k _ (neg_ne_zero.mpr hj) hk := by
  ext ⟨a, _⟩ ⟨b, _⟩; fin_cases a <;> fin_cases b <;> grind

lemma iGraph_neg_right : iGraph j k _ hj hk = iGraph j (-k) _ hj (neg_ne_zero.mpr hk) := by
  ext ⟨a, _⟩ ⟨b, _⟩; fin_cases a <;> fin_cases b <;> grind

/-- Swap the rings of an I-graph. -/
def iGraphRingSwap : iGraph j k _ hj hk ≃g iGraph k j _ hk hj where
  toFun | (a, x) => (a + 1, x)
  invFun | (a, x) => (a + 1, x)
  left_inv := by grind
  right_inv := by grind
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [eq_comm]

variable (hj hk) in
/-- Rotate an I-graph by `r`. -/
def iGraphRotate (r : Fin n) : iGraph j k _ hj hk ≃g iGraph j k _ hj hk where
  toFun | (a, x) => (a, x + r)
  invFun | (a, x) => (a, x - r)
  left_inv := by grind
  right_inv := by grind
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphRotate_apply {r : Fin n} {v : Fin 2 × Fin n} :
    (iGraphRotate _ hj hk r) v = (v.1, v.2 + r) := (rfl)

variable (hj hk) in
/-- Reflect an I-graph about `r`. -/
def iGraphReflect (r : Fin n) : iGraph j k _ hj hk ≃g iGraph j k _ hj hk where
  toFun | (a, x) => (a, r - x)
  invFun | (a, x) => (a, r - x)
  left_inv := by grind
  right_inv := by grind
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphReflect_apply {r : Fin n} {v : Fin 2 × Fin n} :
    (iGraphReflect _ hj hk r) v = (v.1, r - v.2) := (rfl)

/-- The Möbius–Kantor graph (Levi graph of the eponymous configuration). -/
abbrev mobiusKantorGraph : SimpleGraph (Fin 2 × Fin 8) := iGraph 1 3

/-- The skeleton of the regular dodecahedron. -/
abbrev dodecahedronGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 2

/-- The Desargues graph (Levi graph of the eponymous configuration). -/
abbrev desarguesGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 3

/-- The Nauru graph (the only cubic symmetric graph on 24 vertices). -/
abbrev nauruGraph : SimpleGraph (Fin 2 × Fin 12) := iGraph 1 5

end SimpleGraph
