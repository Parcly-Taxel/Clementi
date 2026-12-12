/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

/-!
# I-graphs
-/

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

@[simp] lemma iGraph_adj_00 : (iGraph j k _ hj hk).Adj (0, x) (0, y) ↔ x + j = y ∨ y + j = x :=
  Iff.rfl

@[simp] lemma iGraph_adj_01 : (iGraph j k _ hj hk).Adj (0, x) (1, y) ↔ x = y := Iff.rfl

@[simp] lemma iGraph_adj_10 : (iGraph j k _ hj hk).Adj (1, y) (0, x) ↔ x = y := Iff.rfl

@[simp] lemma iGraph_adj_11 : (iGraph j k _ hj hk).Adj (1, x) (1, y) ↔ x + k = y ∨ y + k = x :=
  Iff.rfl

instance : DecidableRel (iGraph j k _ hj hk).Adj := fun (a, x) (b, y) ↦ by
  match a, b with
  | 0, 0 => rw [iGraph_adj_00]; infer_instance
  | 0, 1 => rw [iGraph_adj_01]; infer_instance
  | 1, 0 => rw [iGraph_adj_10]; infer_instance
  | 1, 1 => rw [iGraph_adj_11]; infer_instance

lemma neighborFinset_iGraph_0 :
    (iGraph j k _ hj hk).neighborFinset (0, x) = {(1, x), (0, x + j), (0, x - j)} := by
  ext ⟨a, _⟩
  match a with
  | 0 => simp [eq_comm, eq_sub_iff_add_eq]
  | 1 => simp [eq_comm]

lemma neighborFinset_iGraph_1 :
    (iGraph j k _ hj hk).neighborFinset (1, y) = {(0, y), (1, y + k), (1, y - k)} := by
  ext ⟨a, _⟩
  match a with
  | 0 => simp
  | 1 => simp [eq_comm, eq_sub_iff_add_eq]

theorem isRegularOfDegree_iGraph (dj : j + j ≠ 0) (dk : k + k ≠ 0) :
    (iGraph j k _ hj hk).IsRegularOfDegree 3 := fun (a, _) ↦ by
  match a with
  | 0 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_0]; grind
  | 1 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_1]; grind

/-- The **Petersen graph**. -/
abbrev petersenGraph : SimpleGraph (Fin 2 × Fin 5) := iGraph 1 2

/-- The Möbius–Kantor graph (Levi graph of the eponymous configuration). -/
abbrev mobiusKantorGraph : SimpleGraph (Fin 2 × Fin 8) := iGraph 1 3

/-- The skeleton of the regular dodecahedron. -/
abbrev dodecahedronGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 2

/-- The Desargues graph (Levi graph of the eponymous configuration). -/
abbrev desarguesGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 3

/-- The Nauru graph (the only cubic symmetric graph on 24 vertices). -/
abbrev nauruGraph : SimpleGraph (Fin 2 × Fin 12) := iGraph 1 5

end SimpleGraph
