/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Arc
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Transitivity of cycles -/

public section

namespace SimpleGraph

variable {n k : ℕ}

section CycleArc

open Walk in
lemma isChain_support_of_isArc_cycleGraph
    {u v : Fin (n + 2)} {p : (cycleGraph _).Walk u v} (hp : p.edges.IsChain (· ≠ ·)) :
    p.support.IsChain (· + 1 = ·) ∨ p.support.IsChain (· - 1 = ·) := by
  match p with
  | nil => simp
  | cons adj₁ nil => grind [cycleGraph_adj, support_nil]
  | cons adj₁ (cons adj₂ q) =>
    rw [edges_cons, edges_cons, List.isChain_cons_cons, ← edges_cons adj₂] at hp
    obtain ⟨hn, hp⟩ := hp
    rw [Sym2.eq_swap, Sym2.congr_right.ne] at hn
    apply isChain_support_of_isArc_cycleGraph at hp
    simp only [support_cons, List.isChain_cons_cons] at hp ⊢
    refine hp.imp (fun ch ↦ ⟨?_, ch⟩) fun ch ↦ ⟨?_, ch⟩
    all_goals
      have hq := q.head_support
      rw [List.head_eq_iff_head?_eq_some] at hq
      simp only [List.isChain_cons, hq, Option.mem_some, forall_eq'] at ch
      grind [cycleGraph_adj]

variable {u v : Fin (n + 2)} {p : (cycleGraph _).Walk u v}

lemma support_eq_of_isArc_cycleGraph (hp : p.IsArc k) :
    (p.support = (List.range (k + 1)).map fun i ↦ u + .ofNat _ i) ∨
    p.support = (List.range (k + 1)).map fun i ↦ u - .ofNat _ i := by
  let := Fin.instAddMonoidWithOne (n + 2)
  apply (isChain_support_of_isArc_cycleGraph hp.isChain_ne).imp <;>
  exact fun cp ↦ List.ext_getElem (by simp [hp.length]) fun i hi hj ↦ by
    simp [sub_eq_add_neg, ← cp.iterate_eq_of_apply_eq i hi]

end CycleArc

/-- Rotate a cycle graph by {name}`r`. -/
def cycleRotate (r : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := by have := r.neZero; simp
  right_inv _ := by have := r.neZero; simp
  map_rel_iff' := by have := r.neZero; simp [cycleGraph_adj']

/-- Reflect a cycle graph about {name}`r`. -/
def cycleReflect (r : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := r - x
  invFun x := r - x
  left_inv _ := by have := r.neZero; simp
  right_inv _ := by have := r.neZero; simp
  map_rel_iff' := by have := r.neZero; simp [cycleGraph_adj', or_comm]

/-- Cycle graphs are {name}`k`-arc-transitive for *any* {name}`k`. This shows that arc-transitivity
is only interesting for {given}`d`-regular graphs with {lean}`3 ≤ d`. -/
theorem isArcTransitive_cycleGraph : (cycleGraph n).IsArcTransitive k := by
  match n with
  | 0 => rw [cycleGraph_zero_eq_bot]; apply IsArcTransitive.bot
  | 1 => rw [cycleGraph_one_eq_bot]; apply IsArcTransitive.bot
  | n + 2 =>
    rw [isArcTransitive_iff]
    intro u₁ v₁ u₂ v₂ p₁ p₂ hp₁ hp₂
    obtain sp₁ | sp₁ := support_eq_of_isArc_cycleGraph hp₁ <;>
    obtain sp₂ | sp₂ := support_eq_of_isArc_cycleGraph hp₂
    · exact ⟨cycleRotate (u₂ - u₁), by simp [*, cycleRotate, add_right_comm]⟩
    · exact ⟨cycleReflect (u₁ + u₂), by simp [*, cycleReflect]⟩
    · exact ⟨cycleReflect (u₁ + u₂), by simp [*, cycleReflect]⟩
    · exact ⟨cycleRotate (u₂ - u₁), by simp [*, cycleRotate]⟩

end SimpleGraph
