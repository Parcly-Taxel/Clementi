/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

/-! # I-graphs -/

public section

namespace SimpleGraph

variable {n : ℕ}

/-- The I-graph `I(n,j,k)`, consisting of two rings of `n` vertices each.
`(0, x + j) ~ (0, x) ~ (1, x) ~ (1, x + k)`. -/
def iGraph (j k : Fin n) : SimpleGraph (Fin 2 × Fin n) :=
  fromRel fun v w ↦ match v, w with
  | (0, x), (0, y) => x + j = y
  | (1, x), (1, y) => x + k = y
  | (_, x), (_, y) => x = y

variable {j k x y : Fin n}

@[simp, grind =] lemma iGraph_adj_00 :
    (iGraph j k).Adj (0, x) (0, y) ↔ x ≠ y ∧ (x + j = y ∨ y + j = x) := by simp [iGraph]

@[simp, grind =] lemma iGraph_adj_01 : (iGraph j k).Adj (0, x) (1, y) ↔ x = y := by
  simp [iGraph, eq_comm]

@[simp, grind =] lemma iGraph_adj_10 : (iGraph j k).Adj (1, y) (0, x) ↔ x = y := by
  simp [iGraph, eq_comm]

@[simp, grind =] lemma iGraph_adj_11 :
    (iGraph j k).Adj (1, x) (1, y) ↔ x ≠ y ∧ (x + k = y ∨ y + k = x) := by simp [iGraph]

instance : DecidableRel (iGraph j k).Adj := fun v w ↦
  match v, w with
  | (0, _), (0, _) => decidable_of_decidable_of_iff iGraph_adj_00.symm
  | (0, _), (1, _) => decidable_of_decidable_of_iff iGraph_adj_01.symm
  | (1, _), (0, _) => decidable_of_decidable_of_iff iGraph_adj_10.symm
  | (1, _), (1, _) => decidable_of_decidable_of_iff iGraph_adj_11.symm

lemma neighborFinset_iGraph_0 [NeZero n] (hj : j ≠ 0) :
    (iGraph j k).neighborFinset (0, x) = {(1, x), (0, x + j), (0, x - j)} := by
  ext ⟨a, y⟩; fin_cases a <;> grind [mem_neighborFinset]

lemma neighborFinset_iGraph_1 [NeZero n] (hk : k ≠ 0) :
    (iGraph j k).neighborFinset (1, y) = {(0, y), (1, y + k), (1, y - k)} := by
  ext ⟨a, _⟩; fin_cases a <;> grind [mem_neighborFinset]

theorem isRegularOfDegree_iGraph [NeZero n] (dj : j + j ≠ 0) (dk : k + k ≠ 0) :
    (iGraph j k).IsRegularOfDegree 3 := fun (a, _) ↦ by
  match a with
  | 0 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_0 (by grind)]; grind
  | 1 => rw [← card_neighborFinset_eq_degree, neighborFinset_iGraph_1 (by grind)]; grind

/-- Change the parameters of an I-graph using equalities. -/
def iGraphCopy (ej : j = x) (ek : k = y) : iGraph j k ≃g iGraph x y where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [*]

@[simp] lemma iGraphCopy_apply {ej : j = x} {ek : k = y} {v : Fin 2 × Fin n} :
    (iGraphCopy ej ek) v = v := (rfl)

/-- An I-graph is unchanged by negating the left parameter. -/
def iGraphNegLeft : iGraph j k ≃g iGraph (-j) k where
  toEquiv := Equiv.refl _
  map_rel_iff' := by have := j.neZero; intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphNegLeft_apply {v : Fin 2 × Fin n} : (@iGraphNegLeft _ j k) v = v := (rfl)

/-- An I-graph is unchanged by negating the right parameter. -/
def iGraphNegRight : iGraph j k ≃g iGraph j (-k) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by have := j.neZero; intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphNegRight_apply {v : Fin 2 × Fin n} : (@iGraphNegRight _ j k) v = v := (rfl)

/-- Swap the rings of an I-graph. -/
def iGraphRingSwap : iGraph j k ≃g iGraph k j where
  toFun | (a, x) => (a.rev, x)
  invFun | (a, x) => (a.rev, x)
  left_inv := by grind
  right_inv := by grind
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [eq_comm]

@[simp] lemma iGraphRingSwap_apply {v : Fin 2 × Fin n} :
    (@iGraphRingSwap _ j k) v = (v.1.rev, v.2) := (rfl)

/-- Rotate an I-graph by `r`. -/
def iGraphRotate (r : Fin n) : iGraph j k ≃g iGraph j k where
  toFun | (a, x) => (a, x + r)
  invFun | (a, x) => (a, x - r)
  left_inv _ := by have := r.neZero; simp
  right_inv _ := by have := r.neZero; simp
  map_rel_iff' := by have := r.neZero; intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphRotate_apply {r : Fin n} {v : Fin 2 × Fin n} :
    (@iGraphRotate _ j k r) v = (v.1, v.2 + r) := (rfl)

/-- Reflect an I-graph about `r`. -/
def iGraphReflect (r : Fin n) : iGraph j k ≃g iGraph j k where
  toFun | (a, x) => (a, r - x)
  invFun | (a, x) => (a, r - x)
  left_inv _ := by have := r.neZero; simp
  right_inv _ := by have := r.neZero; simp
  map_rel_iff' := by have := r.neZero; intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphReflect_apply {r : Fin n} {v : Fin 2 × Fin n} :
    (@iGraphReflect _ j k r) v = (v.1, r - v.2) := (rfl)

/-- Multiply the second components of an I-graph's vertices by the unit `r`
to obtain a new I-graph. -/
def iGraphMul [NeZero n] (r : (Fin n)ˣ) : iGraph j k ≃g iGraph (r.val * j) (r.val * k) where
  toFun | (a, x) => (a, r.val * x)
  invFun | (a, x) => (a, r.inv * x)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [← mul_add]

@[simp] lemma iGraphMul_apply [NeZero n] {r : (Fin n)ˣ} {v : Fin 2 × Fin n} :
    (@iGraphMul _ j k _ r) v = (v.1, r.val * v.2) := (rfl)

theorem isVertexTransitive_iGraph_of_unit_pos [NeZero n]
    (r : (Fin n)ˣ) (rj : r.val * j = k) (rk : r.val * k = j) :
    (iGraph j k).IsVertexTransitive := by
  refine IsVertexTransitive.of_exists_iso_apply (0, 0) fun (a, x) ↦ ?_
  let f : iGraph j k ≃g iGraph j k := ((iGraphMul r).trans iGraphRingSwap).trans (iGraphCopy rk rj)
  fin_cases a
  · exact ⟨iGraphRotate x, by simp⟩
  · exact ⟨f.trans (iGraphRotate x), by simp [f]⟩

theorem isVertexTransitive_iGraph_of_unit_neg [NeZero n]
    (r : (Fin n)ˣ) (rj : r.val * j = k) (rk : r.val * k = -j) :
    (iGraph j k).IsVertexTransitive := by
  refine IsVertexTransitive.of_exists_iso_apply (0, 0) fun (a, x) ↦ ?_
  let f : iGraph j k ≃g iGraph j k := ((iGraphMul r).trans iGraphRingSwap).trans
    (iGraphNegLeft.trans (iGraphCopy (by rwa [neg_eq_iff_eq_neg]) rj))
  fin_cases a
  · exact ⟨iGraphRotate x, by simp⟩
  · exact ⟨f.trans (iGraphRotate x), by simp [f]⟩

/-- The Möbius–Kantor graph (Levi graph of the eponymous configuration). -/
abbrev mobiusKantorGraph : SimpleGraph (Fin 2 × Fin 8) := iGraph 1 3

/-- The skeleton of the regular dodecahedron. -/
abbrev dodecahedronGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 2

/-- The Desargues graph (Levi graph of the eponymous configuration). -/
abbrev desarguesGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 3

/-- The Naoero graph (the only cubic symmetric graph on 24 vertices). -/
abbrev naoeroGraph : SimpleGraph (Fin 2 × Fin 12) := iGraph 1 5

/-- The only cubic symmetric graph on 48 vertices. -/
abbrev cubeSym48 : SimpleGraph (Fin 2 × Fin 24) := iGraph 1 5

end SimpleGraph
