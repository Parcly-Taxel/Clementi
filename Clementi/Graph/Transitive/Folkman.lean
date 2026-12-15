/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Folkman's semi-symmetric graphs

Jon Folkman, "Regular line-symmetric graphs",
_Journal of Combinatorial Theory_ *3* (3), pp. 215–232, 1967.
doi:[10.1016/S0021-9800(67)80069-3](https://doi.org/10.1016/S0021-9800(67)80069-3)

## LLM usage

Codex was used to fill in the proof fields of `folkmanRhoN`.
-/

public section

namespace SimpleGraph

variable {A : Type*} [AddCommGroup A] {T : A ≃+ A} {a : A} {r : ℕ}

variable (T a r) in
/-- The Folkman graph with automorphism `T`, shift `a` and `r` repeats. We use a sum type
rather than `Bool × Fin r × A` to emphasise that the two sides are distinct. -/
def folkmanGraph : SimpleGraph (Fin r × A ⊕ Fin r × A) where
  Adj
  | .inl (i, x), .inr (_, y) | .inr (_, y), .inl (i, x) => x = y ∨ x + (i.val • T) a = y
  | _, _ => False
  symm.symm := by lia

section

variable {v w : Fin r × A}

@[simp, grind .] lemma folkmanGraph_adj_inl_inl : ¬(folkmanGraph T a r).Adj (.inl v) (.inl w) := id

@[simp, grind .] lemma folkmanGraph_adj_inl_inr :
    (folkmanGraph T a r).Adj (.inl v) (.inr w) ↔ v.2 = w.2 ∨ v.2 + (v.1.val • T) a = w.2 :=
  Iff.rfl

@[simp, grind .] lemma folkmanGraph_adj_inr_inl :
    (folkmanGraph T a r).Adj (.inr w) (.inl v) ↔ v.2 = w.2 ∨ v.2 + (v.1.val • T) a = w.2 :=
  Iff.rfl

@[simp, grind .] lemma folkmanGraph_adj_inr_inr : ¬(folkmanGraph T a r).Adj (.inr v) (.inr w) := id

instance [DecidableEq A] : DecidableRel (folkmanGraph T a r).Adj := fun x y ↦ by
  cases x <;> cases y
  · exact inferInstanceAs (Decidable False)
  · rw [folkmanGraph_adj_inl_inr]; infer_instance
  · rw [folkmanGraph_adj_inr_inl]; infer_instance
  · exact inferInstanceAs (Decidable False)

lemma neighborSet_folkmanGraph_inl :
    (folkmanGraph T a r).neighborSet (.inl v) =
    ⋃ j, {.inr (j, v.2), .inr (j, v.2 + (v.1.val • T) a)} := by
  ext w
  cases w with | inl w => simp | inr w => simp; grind

lemma neighborSet_folkmanGraph_inr :
    (folkmanGraph T a r).neighborSet (.inr w) =
    ⋃ i, {.inl (i, w.2), .inl (i, w.2 - (i.val • T) a)} := by
  ext v
  cases v with | inr v => simp | inl v => _
  simp only [mem_neighborSet, folkmanGraph_adj_inr_inl, Set.mem_iUnion]
  exact ⟨fun h ↦ ⟨v.1, h.imp (fun k ↦ by simp [← k]) (fun k ↦ by simp [← k])⟩, by grind⟩

instance [DecidableEq A] : (folkmanGraph T a r).LocallyFinite := fun x ↦ by
  cases x with
  | inl v => rw [neighborSet_folkmanGraph_inl]; infer_instance
  | inr w => rw [neighborSet_folkmanGraph_inr]; infer_instance

lemma neighborFinset_folkmanGraph_inl [DecidableEq A] :
    (folkmanGraph T a r).neighborFinset (.inl v) =
    Finset.univ.biUnion fun j ↦ {.inr (j, v.2), .inr (j, v.2 + (v.1.val • T) a)} := by
  ext x
  simp [← mem_neighborSet, neighborSet_folkmanGraph_inl]

lemma neighborFinset_folkmanGraph_inr [DecidableEq A] :
    (folkmanGraph T a r).neighborFinset (.inr w) =
    Finset.univ.biUnion fun i ↦ {.inl (i, w.2), .inl (i, w.2 - (i.val • T) a)} := by
  ext x
  simp [← mem_neighborSet, neighborSet_folkmanGraph_inr]

open Finset in
theorem isRegularOfDegree_folkmanGraph [DecidableEq A] (na : a ≠ 0) :
    (folkmanGraph T a r).IsRegularOfDegree (2 * r) := fun x ↦ by
  have Tnz (i : Fin r) : (i.val • T) a ≠ 0 := by rwa [AddEquiv.map_ne_zero_iff]
  cases x with
  | inl v =>
    rw [degree, neighborFinset_folkmanGraph_inl, card_biUnion (by rintro i - j - hn; simp; lia)]
    conv_lhs => enter [2, j]; rw [card_pair (by simp [na])]
    simp [mul_comm]
  | inr w =>
    rw [degree, neighborFinset_folkmanGraph_inr, card_biUnion (by rintro i - j - hn; simp; lia)]
    conv_lhs => enter [2, i]; rw [card_pair (by grind)]
    simp [mul_comm]

end

theorem not_isVertexTransitive_folkmanGraph [r.AtLeastTwo]
    (hT : ∀ i < r, (i • T) a ≠ -a ∧ (i ≠ 0 → (i • T) a ≠ a)) :
    ¬(folkmanGraph T a r).IsVertexTransitive := by
  by_contra vt
  obtain ⟨f, f0⟩ := vt.exists_iso (.inr (0, 0)) (.inl (0, 0))
  suffices f (.inr (1, 0)) = .inl (0, 0) by simp [← f0, ‹r.AtLeastTwo›.ne_one] at this
  rcases fv : f (.inr (1, 0)) with v | v
  · have nb : (folkmanGraph T a r).neighborSet (.inr (0, 0)) =
        (folkmanGraph T a r).neighborSet (.inr (1, 0)) := by simp_rw [neighborSet_folkmanGraph_inr]
    apply_fun ({i | Sum.inr (0, i) ∈ f '' ·}) at nb
    simp [f.image_neighborSet, f0, fv, Set.ofPred_or] at nb
    grind [Set.pair_eq_pair_iff]
  · rcases fz : f (.inl (0, 0)) with z | z
    · have : (folkmanGraph T a r).Adj (f (.inl (0, 0))) (f (.inr (0, 0))) := by simp [f.map_adj_iff]
      simp [fz, f0] at this
    · have : (folkmanGraph T a r).Adj (f (.inl (0, 0))) (f (.inr (1, 0))) := by simp [f.map_adj_iff]
      simp [fz, fv] at this

variable (T a r) in
/-- A combination of the commuting automorphisms `σ` and `τ` in Folkman. -/
def folkmanST (i : Fin r) (c : A) : folkmanGraph T a r ≃g folkmanGraph T a r where
  toFun
  | .inl v => .inl (v.1, v.2 + c)
  | .inr w => .inr (w.1 + i, w.2 + c)
  invFun
  | .inl v => .inl (v.1, v.2 - c)
  | .inr w => .inr (w.1 - i, w.2 - c)
  left_inv x := by have := i.neZero; cases x <;> simp
  right_inv x := by have := i.neZero; cases x <;> simp
  map_rel_iff' := by grind

@[simp] lemma folkmanST_apply_inl {i : Fin r} {c : A} {v : Fin r × A} :
    folkmanST T a r i c (.inl v) = .inl (v.1, v.2 + c) := (rfl)

@[simp] lemma folkmanST_apply_inr {i : Fin r} {c : A} {w : Fin r × A} :
    folkmanST T a r i c (.inr w) = .inr (w.1 + i, w.2 + c) := (rfl)

variable (T a r) in
/-- The automorphism `η` in Folkman. -/
def folkmanEta : folkmanGraph T a r ≃g folkmanGraph T a r where
  toFun
  | .inl v => .inl (v.1, -(v.2 + (v.1.val • T) a))
  | .inr w => .inr (w.1, -w.2)
  invFun
  | .inl v => .inl (v.1, -(v.2 + (v.1.val • T) a))
  | .inr w => .inr (w.1, -w.2)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' := by grind

@[simp] lemma folkmanEta_apply_inl {v : Fin r × A} :
    folkmanEta T a r (.inl v) = .inl (v.1, -(v.2 + (v.1.val • T) a)) := (rfl)

@[simp] lemma folkmanEta_apply_inr {w : Fin r × A} :
    folkmanEta T a r (.inr w) = .inr (w.1, -w.2) := (rfl)

private lemma nsmul_nsmul_symm_apply {m n : ℕ} (h : m ≤ n) :
    (n • T) ((m • T.symm) a) = ((n - m) • T) a := by
  nth_rw 1 [← Nat.sub_add_cancel h, add_nsmul, ← AddAut.add_apply, add_assoc,
    nsmul_add_nsmul_eq_zero _ (by simp [add_eq_zero_iff_neg_eq']), add_zero]

private lemma nsmul_symm_nsmul_apply {m n : ℕ} (h : m ≤ n) :
    (n • T.symm) ((m • T) a) = ((n - m) • T.symm) a :=
  nsmul_nsmul_symm_apply h

private lemma nsmul_eq_mod_nsmul_apply (n : ℕ) (rT : (r • T) a = a) :
    (n • T) a = ((n % r) • T) a := by
  nth_rw 1 [← n.mod_add_div r]
  induction n / r with
  | zero => simp
  | succ => rwa [mul_add_one, ← add_assoc, add_nsmul, AddAut.add_apply, rT]

/-- The automorphism `ρ` in Folkman when `(r • T) a = a`. -/
def folkmanRhoP (rT : (r • T) a = a) (i : Fin r) : folkmanGraph T a r ≃g folkmanGraph T a r where
  toFun
  | .inl v => .inl (v.1 + i, (i.val • T) v.2)
  | .inr w => .inr (w.1, (i.val • T) w.2)
  invFun
  | .inl v => .inl (v.1 - i, (i.val • T.symm) v.2)
  | .inr w => .inr (w.1, (i.val • T.symm) w.2)
  left_inv x := by have := i.neZero; cases x <;> simp [nsmul_symm_nsmul_apply]
  right_inv x := by have := i.neZero; cases x <;> simp [nsmul_nsmul_symm_apply]
  map_rel_iff' := by
    have rearr j : ((j + i).val • T) a = (i.val • T) ((j.val • T) a) := by
      rw [← AddAut.add_apply, ← add_nsmul, nsmul_eq_mod_nsmul_apply (i.val + j.val) rT,
        ← Fin.val_add, add_comm]
    rintro (v | w) (v | w)
    case inl.inl | inr.inr => simp
    all_goals simp only [Equiv.coe_fn_mk, folkmanGraph_adj_inl_inr, folkmanGraph_adj_inr_inl,
      EmbeddingLike.apply_eq_iff_eq, rearr, ← AddEquiv.map_add]

variable (T a) in
/-- The forward function transforming `inl` vertices in `folkmanRhoN`. -/
def folkmanNF (i : Fin r) (v : Fin r × A) : Fin r × A :=
  (v.1 + i, (i.val • T) v.2 - if v.1 + i < i then ((i + v.1).val • T) a else 0)

variable (T a) in
/-- The inverse function transforming `inl` vertices in `folkmanRhoN`. -/
def folkmanNI (i : Fin r) (v : Fin r × A) : Fin r × A :=
  (v.1 - i, (i.val • T.symm) v.2 + if v.1 < i then ((i - v.1).val • T.symm) a else 0)

private lemma nsmul_add_apply_eq_ite (i j : Fin r) (rT : (r • T) a = -a) :
    ((j + i).val • T) a =
    if j + i < i then -(i.val • T) ((j.val • T) a) else (i.val • T) ((j.val • T) a) := by
  have jai := j.val_add_eq_ite i
  rw [← AddAut.add_apply, ← add_nsmul]
  split_ifs with h
  · simp [show i.val + j.val = (j + i).val + r by lia, add_nsmul, rT]
  · rw [show i.val + j.val = (j + i).val by lia]

lemma folkmanNI_folkmanNF {v : Fin r × A} {i : Fin r} :
    folkmanNI T a i (folkmanNF T a i v) = v := by
  have := i.neZero
  simp only [folkmanNI, folkmanNF, sub_add_cancel_right, map_sub, Std.le_refl,
    nsmul_symm_nsmul_apply]
  split_ifs with h
  · have l₁ : (i.val • T.symm) (((i + v.1).val • T) a) = ((i.val - (i + v.1).val) • T.symm) a :=
      nsmul_symm_nsmul_apply (by lia)
    have l₂ : (-v.1).val = i.val - (i + v.1).val := by simpa [add_comm] using Fin.sub_val_of_le h.le
    simp [*]
  · simp

lemma folkmanNF_folkmanNI {v : Fin r × A} {i : Fin r} :
    folkmanNF T a i (folkmanNI T a i v) = v := by
  have := i.neZero
  simp only [folkmanNF, folkmanNI, sub_add_cancel, map_add, Std.le_refl, nsmul_nsmul_symm_apply]
  split_ifs with h
  · rw [nsmul_nsmul_symm_apply (by simp [h.le])]
    simp [Nat.sub_sub_self h.le, Fin.sub_val_of_le h.le]
  · simp

/-- The automorphism `ρ` in Folkman when `(r • T) a = -a`. -/
def folkmanRhoN (rT : (r • T) a = -a) (i : Fin r) : folkmanGraph T a r ≃g folkmanGraph T a r where
  toFun
  | .inl v => .inl (folkmanNF T a i v)
  | .inr w => .inr (w.1, (i.val • T) w.2)
  invFun
  | .inl v => .inl (folkmanNI T a i v)
  | .inr w => .inr (w.1, (i.val • T.symm) w.2)
  left_inv x := by
    cases x
    · simp [folkmanNI_folkmanNF]
    · simp [nsmul_symm_nsmul_apply]
  right_inv x := by
    cases x
    · simp [folkmanNF_folkmanNI]
    · simp [nsmul_nsmul_symm_apply]
  map_rel_iff' := by
    rintro (v | w) (v | w)
    case inl.inl | inr.inr => simp
    all_goals
      simp only [folkmanNF, Equiv.coe_fn_mk, folkmanGraph_adj_inl_inr, folkmanGraph_adj_inr_inl,
        add_comm i v.1, nsmul_add_apply_eq_ite i v.1 rT]
      split_ifs
      · rw [sub_neg_eq_add, add_neg_cancel_right]
        simp [← map_add, or_comm]
      · simp [← map_add]

theorem isEdgeTransitive_folkmanGraph (rT : (r • T) a = a ∨ (r • T) a = -a) :
    (folkmanGraph T a r).IsEdgeTransitive := by
  obtain rfl | _ := eq_zero_or_neZero r
  · simp [isEdgeTransitive_iff]
  set G := folkmanGraph T a r
  suffices ∀ v w, G.Adj (.inl v) (.inr w) → ∃ f : G ≃g G,
      f (.inl (0, 0)) = .inl v ∧ f (.inr (0, 0)) = .inr w by
    rw [isEdgeTransitive_iff]
    intro e₁ e₂ me₁ me₂
    obtain ⟨v | v, w | w⟩ := e₁
    case inl.inl | inr.inr => simp [G] at me₁
    all_goals
      obtain ⟨f, f₁, f₂⟩ := this _ _ me₁
      obtain ⟨v' | v', w' | w'⟩ := e₂
      case inl.inl | inr.inr => simp [G] at me₂
    all_goals
      obtain ⟨g, g₁, g₂⟩ := this _ _ me₂
      simp only [Sym2.map_mk, Sym2.eq_iff, exists_or]
    on_goal 1 4 => left
    on_goal 2 3 => right
    all_goals exact ⟨f.symm.trans g, by simp [← f₁, ← f₂, g₁, g₂]⟩
  suffices ∀ v, G.Adj (.inl v) (.inr (0, 0)) → ∃ f : G ≃g G,
      f (.inl (0, 0)) = .inl v ∧ f (.inr (0, 0)) = .inr (0, 0) by
    intro v w adj
    let g := folkmanST T a r (-w.1) (-w.2)
    rw [← g.map_adj_iff] at adj
    simp_rw [g, folkmanST_apply_inl, folkmanST_apply_inr, add_neg_cancel] at adj
    obtain ⟨f, f0l, f0r⟩ := this _ adj
    exact ⟨f.trans (folkmanST T a r w.1 w.2), by simp [G, f0l, f0r]⟩
  suffices ∀ i, ∃ f : G ≃g G, f (.inl (0, 0)) = .inl (i, 0) ∧ f (.inr (0, 0)) = .inr (0, 0) by
    rintro ⟨i, x⟩ (rfl | adj)
    · exact this i
    · rw [add_eq_zero_iff_eq_neg] at adj
      subst x
      obtain ⟨f, f0l, f0r⟩ := this i
      exact ⟨f.trans (folkmanEta T a r), by simp [G, f0l, f0r]⟩
  intro i
  obtain rT | rT := rT
  · exact ⟨folkmanRhoP rT i, by simp [folkmanRhoP]⟩
  · exact ⟨folkmanRhoN rT i, by simp [folkmanRhoN, folkmanNF]⟩

section Twenty

/-- The `AddEquiv` on `Fin 5` used to define `folkmanGraph20`. -/
def folkman20T : Fin 5 ≃+ Fin 5 where
  toFun := (2 * ·)
  invFun := (3 * ·)
  left_inv := by decide
  right_inv := by decide
  map_add' _ _ := mul_add ..

@[simp] lemma folkman20T_nsmul_apply_two {i : Fin 2} : (i.val • folkman20T) 2 = 2 * 2 ^ i.val := by
  decide +revert

/-- "The" Folkman graph on 20 vertices, the smallest semi-symmetric graph. -/
def folkmanGraph20 : SimpleGraph (Fin 2 × Fin 5 ⊕ Fin 2 × Fin 5) := folkmanGraph folkman20T 2 2

variable {v w : Fin 2 × Fin 5}

@[simp] lemma folkmanGraph20_adj_inl_inl : ¬folkmanGraph20.Adj (.inl v) (.inl w) := id

@[simp] lemma folkmanGraph20_adj_inl_inr :
    folkmanGraph20.Adj (.inl v) (.inr w) ↔ v.2 = w.2 ∨ v.2 + 2 * 2 ^ v.1.val = w.2 := by
  simp [folkmanGraph20]

@[simp] lemma folkmanGraph20_adj_inr_inl :
    folkmanGraph20.Adj (.inr w) (.inl v) ↔ v.2 = w.2 ∨ v.2 + 2 * 2 ^ v.1.val = w.2 := by
  simp [folkmanGraph20]

@[simp] lemma folkmanGraph20_adj_inr_inr : ¬folkmanGraph20.Adj (.inr v) (.inr w) := id

instance : DecidableRel folkmanGraph20.Adj := fun x y ↦ by
  cases x <;> cases y
  · exact inferInstanceAs (Decidable False)
  · rw [folkmanGraph20_adj_inl_inr]; infer_instance
  · rw [folkmanGraph20_adj_inr_inl]; infer_instance
  · exact inferInstanceAs (Decidable False)

theorem isRegularOfDegree_folkmanGraph20 : folkmanGraph20.IsRegularOfDegree 4 := fun _ ↦ by
  decide +revert

theorem isEdgeTransitive_folkmanGraph20 : folkmanGraph20.IsEdgeTransitive :=
  isEdgeTransitive_folkmanGraph (by decide)

theorem not_isVertexTransitive_folkmanGraph20 : ¬folkmanGraph20.IsVertexTransitive :=
  not_isVertexTransitive_folkmanGraph (by decide)

end Twenty

end SimpleGraph
