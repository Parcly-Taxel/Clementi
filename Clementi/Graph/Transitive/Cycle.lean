/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Arc
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Transitivity of cycles and the girth bound

The latter theorem $`2k-2 ≤ g` is taken from [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/a6aa384582d87000366d08332f0d2562829cbe9d/TauCeti/Combinatorics/SimpleGraph/SArc.lean#L392-L403).
-/

public section

namespace SimpleGraph

variable {n k : ℕ}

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

lemma support_eq_of_isArc_cycleGraph
    {u v : Fin (n + 2)} {p : (cycleGraph _).Walk u v} (hp : p.IsArc k) :
    (p.support = (List.range (k + 1)).map fun i ↦ u + .ofNat _ i) ∨
    p.support = (List.range (k + 1)).map fun i ↦ u - .ofNat _ i := by
  let := Fin.instAddMonoidWithOne (n + 2)
  apply (isChain_support_of_isArc_cycleGraph hp.isChain_ne).imp <;>
  exact fun cp ↦ List.ext_getElem (by simp [hp.length]) fun i hi hj ↦ by
    simp [sub_eq_add_neg, ← cp.iterate_eq_of_apply_eq i hi]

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

variable {V : Type*} {G : SimpleGraph V}

private lemma IsArcTransitive.le_egirth_aux {v : V} {c : G.Walk v v} (cc : c.IsCycle)
    (hk : 3 ≤ k) (lk : k ≤ c.length) (hd : ∀ v, 3 ≤ (G.neighborSet v).encard) :
    ∃ w ≠ c.getVert k, ∃ (adj : G.Adj (c.getVert (k - 1)) w),
      ((c.take (k - 1)).concat adj).IsArc k := by
  replace hd : 2 ≤ (G.neighborSet (c.getVert (k - 1)) \ {c.getVert k}).encard := by
    have : k - 1 < c.length := by lia
    rw [Set.encard_sdiff_singleton_of_mem (by grind [mem_neighborSet, c.adj_getVert_succ this])]
    exact ENat.le_sub_of_add_le_left (by simp) (hd _)
  rw [← one_add_one_eq_two, ENat.add_one_le_iff (by simp), Set.one_lt_encard_iff_nontrivial] at hd
  obtain ⟨w₁, ⟨a₁ : G.Adj .., n₁⟩, w₂, ⟨a₂ : G.Adj .., n₂⟩, hn⟩ := hd
  grind [(cc.isTrail.isArc.take _).concat a₁, (cc.isTrail.isArc.take _).concat a₂]

open Walk List in
theorem IsArcTransitive.le_egirth
    (arct : G.IsArcTransitive k) (hd : ∀ v, 3 ≤ (G.neighborSet v).encard) :
    ↑(2 * k - 2) ≤ G.egirth := by
  obtain _ | hk := lt_or_ge k 3
  · exact G.three_le_egirth.trans' (mod_cast (by lia))
  have k11 : k - 1 + 1 = k := by lia
  by_cases cyc : G.IsAcyclic
  · rw [← egirth_eq_top] at cyc
    simp [cyc]
  rw [← exists_egirth_eq_length] at cyc
  obtain ⟨v, c, cc, eg⟩ := cyc
  rw [eg, ENat.natCast_le_natCast]
  have lc := cc.three_le_length
  wlog lk : k ≤ c.length generalizing k
  · have nt v : (G.neighborSet v).Nontrivial := by
      rw [← Set.one_lt_encard_iff_nontrivial]
      exact (hd v).trans_lt' (by simp)
    lia [this (arct.anti nt (min_le_left k c.length))]
  have hp₁ := cc.isTrail.isArc.take k
  rw [min_eq_left lk] at hp₁
  obtain ⟨w, nw, adj, hp₂⟩ := le_egirth_aux cc hk lk hd
  obtain ⟨f, hf⟩ := arct.exists_iso _ _ hp₁ hp₂
  obtain ⟨fv, fi, fk⟩ :
      f v = v ∧ f (c.getVert (k - 1)) = c.getVert (k - 1) ∧ f (c.getVert k) = w := by
    have adj : G.Adj (c.getVert (k - 1)) (c.getVert k) := by
      simpa [k11] using c.adj_getVert_succ (i := k - 1) (by lia)
    have key : c.take k = (c.take (k - 1)).concat adj := by
      apply ext_support
      simp [support_take, take_add_one, k11, c.getVert_eq_support_getElem? lk]
    simp only [key, support_concat, List.map_append, map_singleton, append_singleton_inj] at hf
    exact ⟨by simpa [head?_eq_some_head] using congr($(hf.1).head?),
      by simpa [getLast?_eq_some_getLast] using congr($(hf.1).getLast?), hf.2⟩
  have p₁ : (c.drop (k - 1)).IsPath := cc.isPath_drop (by lia)
  have p₂ : (((c.drop (k - 1)).map f.toHom).copy fi fv).IsPath := by simpa using p₁.map f.injective
  obtain ⟨z, -, -, d, cd, ld⟩ := p₁.exists_isCycle_length_le_add_of_ne p₂ fun con ↦
    nw (by simpa [k11, fk] using congr($(con).getVert 1).symm)
  simp only [length_copy, Walk.length_map, Walk.drop_length] at ld
  grind [cd.egirth_le_length, ENat.natCast_le_natCast]

end SimpleGraph
