/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Common.Fin
public import Clementi.Graph.Transitive.Defs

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
  symm.symm := by grind

variable {j k j' k' x y : Fin n} (_ := j.neZero)
variable {ej : j = j'} {ek : k = k'} {hj : j ≠ 0} {hk : k ≠ 0} {hj' : j' ≠ 0} {hk' : k' ≠ 0}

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

variable (ej ek hj hk hj' hk') in
/-- The trivial automorphism of the I-graph, written to facilitate changing its parameters
through equalities. -/
def iGraphCopy : iGraph j k _ hj hk ≃g iGraph j' k' _ hj' hk' where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [*]

@[simp] lemma iGraphCopy_apply {v : Fin 2 × Fin n} : (iGraphCopy _ ej ek hj hk hj' hk') v = v :=
  (rfl)

variable (hj hk) in
/-- An I-graph is unchanged by negating the left parameter. -/
def iGraphNegLeft : iGraph j k _ hj hk ≃g iGraph (-j) k _ (neg_ne_zero.mpr hj) hk where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphNegLeft_apply {v : Fin 2 × Fin n} : (iGraphNegLeft _ hj hk) v = v := (rfl)

variable (hj hk) in
/-- An I-graph is unchanged by negating the right parameter. -/
def iGraphNegRight : iGraph j k _ hj hk ≃g iGraph j (-k) _ hj (neg_ne_zero.mpr hk) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> grind

@[simp] lemma iGraphNegRight_apply {v : Fin 2 × Fin n} : (iGraphNegRight _ hj hk) v = v := (rfl)

variable (hj hk) in
/-- Swap the rings of an I-graph. -/
def iGraphRingSwap : iGraph j k _ hj hk ≃g iGraph k j _ hk hj where
  toFun | (a, x) => (a + 1, x)
  invFun | (a, x) => (a + 1, x)
  left_inv := by grind
  right_inv := by grind
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [eq_comm]

@[simp] lemma iGraphRingSwap_apply {v : Fin 2 × Fin n} :
    (iGraphRingSwap _ hj hk) v = (v.1 + 1, v.2) := (rfl)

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

variable (hj hk) in
/-- Multiply the second components of an I-graph's vertices by the unit `r`
to obtain a new I-graph. -/
def iGraphMul (r : (Fin n)ˣ) :
    iGraph j k _ hj hk ≃g
    iGraph (r.val * j) (r.val * k) _ (Fin.val_mul_ne_zero _ hj) (Fin.val_mul_ne_zero _ hk) where
  toFun | (a, x) => (a, r.val * x)
  invFun | (a, x) => (a, r.inv * x)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by intro (a, _) (b, _); fin_cases a <;> fin_cases b <;> simp [← mul_add]

@[simp] lemma iGraphMul_apply {r : (Fin n)ˣ} {v : Fin 2 × Fin n} :
    (iGraphMul _ hj hk r) v = (v.1, r.val * v.2) := (rfl)

theorem isVertexTransitive_iGraph_of_unit_pos
    (r : (Fin n)ˣ) (rj : r.val * j = k) (rk : r.val * k = j) :
    (iGraph j k _ hj hk).IsVertexTransitive := by
  refine IsVertexTransitive.of_exists_iso_apply (0, 0) fun (a, x) ↦ ?_
  let f : iGraph j k _ hj hk ≃g iGraph j k _ hj hk :=
    (iGraphMul _ hj hk r).trans (iGraphRingSwap ..) |>.trans (iGraphCopy _ rk rj ..)
  fin_cases a
  · exact ⟨iGraphRotate _ _ _ x, by simp⟩
  · exact ⟨f.trans (iGraphRotate _ _ _ x), by simp [f]⟩

theorem isVertexTransitive_iGraph_of_unit_neg
    (r : (Fin n)ˣ) (rj : r.val * j = k) (rk : r.val * k = -j) :
    (iGraph j k _ hj hk).IsVertexTransitive := by
  refine IsVertexTransitive.of_exists_iso_apply (0, 0) fun (a, x) ↦ ?_
  let f : iGraph j k _ hj hk ≃g iGraph j k _ hj hk :=
    (iGraphMul _ hj hk r).trans (iGraphRingSwap ..)
      |>.trans (iGraphNegLeft ..) |>.trans (iGraphCopy _ (by rwa [neg_eq_iff_eq_neg]) rj ..)
  fin_cases a
  · exact ⟨iGraphRotate _ _ _ x, by simp⟩
  · exact ⟨f.trans (iGraphRotate _ _ _ x), by simp [f]⟩

/-- The Möbius–Kantor graph (Levi graph of the eponymous configuration). -/
abbrev mobiusKantorGraph : SimpleGraph (Fin 2 × Fin 8) := iGraph 1 3

/-- The skeleton of the regular dodecahedron. -/
abbrev dodecahedronGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 2

/-- The Desargues graph (Levi graph of the eponymous configuration). -/
abbrev desarguesGraph : SimpleGraph (Fin 2 × Fin 10) := iGraph 1 3

/-- The Nauru graph (the only cubic symmetric graph on 24 vertices). -/
abbrev nauruGraph : SimpleGraph (Fin 2 × Fin 12) := iGraph 1 5

/-- The only cubic symmetric graph on 48 vertices. -/
abbrev cubeSym48 : SimpleGraph (Fin 2 × Fin 24) := iGraph 1 5

end SimpleGraph
