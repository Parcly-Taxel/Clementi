/-
Copyright (c) 2026 Thomas Browning, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Bhavik Mehta
-/
module

public import Mathlib.Combinatorics.Design.Defs

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Finite.Lattice

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Extra lemmas on combinatorial designs

From {url}`https://github.com/leanprover-community/mathlib4/pull/41802` and
{url}`https://github.com/leanprover-community/mathlib4/pull/46273`.

## LLM usage

Codex was used to prove `IsDesign.param_eq` and `IsSteiner.of_blockSet_ncard`.
-/

public section

namespace Set

variable {α : Type*} {s t : Set α}

theorem subsingleton_of_ncard_eq_one (hs : s.ncard = 1) : s.Subsingleton := by
  have : Finite s := finite_of_ncard_pos (by grind)
  rw [← ncard_le_one_iff_subsingleton, hs]

/-- Given a finite set `s`, the number of subsets of `s` with cardinality `n` containing `t ⊆ s` is
`(s.ncard - t.ncard).choose (n - t.ncard)`. See also `Finset.card_filter_powersetCard_subset`. -/
lemma ncard_ofPred_subset_superset_ncard (hs : s.Finite) (ht : t ⊆ s) {n : ℕ} (hn : t.ncard ≤ n) :
    {u ⊆ s | t ⊆ u ∧ u.ncard = n}.ncard = (s.ncard - t.ncard).choose (n - t.ncard) := by
  lift t to Finset α using hs.subset ht
  lift s to Finset α using hs
  classical
  have h₁ : {u ⊆ (s : Set α) | (t : Set α) ⊆ u ∧ u.ncard = n} ⊆ range ((↑) : Finset α → Set α) := by
    intro u hu
    rw [Finset.mem_range_coe_iff]
    exact s.finite_toSet.subset hu.1
  have h₂ : (↑) ⁻¹' {u ⊆ (s : Set α) | (t : Set α) ⊆ u ∧ u.ncard = n} =
      ((s.powersetCard n).filter (t ⊆ ·) : Set (Finset α)) := by
    ext u
    grind [SetLike.coe_subset_coe, ncard_coe_finset]
  grind [ncard_coe_finset, SetLike.coe_subset_coe, ncard_preimage_of_injective_subset_range,
    Finset.card_filter_powersetCard_subset]

end Set

namespace IncidenceSystem

variable {α β : Type*}

/-- An incidence system is balanced (for some `t` and `l`) if every subset of size `t` is a subset
of exactly `l` blocks. -/
@[mk_iff]
structure IsBalanced (d : IncidenceSystem α β) (t l : ℕ) where
  balanced (s : Set α) (hsd : s ⊆ d.carrier) (hst : s.ncard = t) :
    {b ∈ d.blockSet | s ⊆ d.block b}.ncard = l

@[simp, grind .]
protected theorem IsBalanced.discrete (s : Set α) : (discrete s).IsBalanced 1 1 where
  balanced := by grind [blockSet_discrete, block_discrete, carrier_discrete, Set.ncard_eq_one]

@[simp, grind .]
protected theorem IsBalanced.indiscrete (s : Set α) (b : β) (k : ℕ) :
    (indiscrete s b).IsBalanced k 1 where
  balanced := by grind [blockSet_indiscrete, block_indiscrete, carrier_indiscrete, Set.ncard_eq_one]

/-- An incidence system is a `t-(n,k,l)`-design if the ambient set has size `n`, every subset of
size `t` is a subset of exactly `l` blocks, and every block has size exactly `k`. -/
@[mk_iff]
structure IsDesign (d : IncidenceSystem α β) (t n k l : ℕ) extends
    d.IsUniform k, d.IsBalanced t l where
  card_carrier : d.carrier.ncard = n

attribute [grind .] IsDesign.card_carrier

@[simp, grind .]
protected theorem IsDesign.discrete (s : Set α) : (discrete s).IsDesign 1 s.ncard 1 1 where
  __ := IsUniform.discrete s
  __ := IsBalanced.discrete s
  card_carrier := rfl

@[simp, grind .]
protected theorem IsDesign.indiscrete (s : Set α) (b : β) (k : ℕ) :
    (indiscrete s b).IsDesign k s.ncard s.ncard 1 where
  __ := IsUniform.indiscrete s b
  __ := IsBalanced.indiscrete s b k
  card_carrier := rfl

theorem IsDesign.nonempty {d : IncidenceSystem α β} {t n k l : ℕ}
    (hd : d.IsDesign t n k l) (hn : n ≠ 0) : d.carrier.Nonempty := by
  grind [Set.nonempty_of_ncard_ne_zero]

theorem IsDesign.finite {d : IncidenceSystem α β} {t n k l : ℕ}
    (hd : d.IsDesign t n k l) (hn : n ≠ 0) : d.carrier.Finite := by
  grind [Set.finite_of_ncard_ne_zero]

theorem IsDesign.finite_blockSet {d : IncidenceSystem α β} {t n k l : ℕ} (hd : d.IsDesign t n k l)
    (hk : t ≤ k) (hn : n ≠ 0) (hl : l ≠ 0) : d.blockSet.Finite := by
  have f₁ : {s ⊆ d.carrier | s.ncard = t}.Finite := (hd.finite hn).powerset.subset (by grind)
  have f₂ := f₁.biUnion fun s hs ↦ Set.finite_of_ncard_ne_zero ((hd.balanced s hs.1 hs.2) ▸ hl)
  refine f₂.subset fun b hb ↦ ?_
  obtain ⟨s, ss, cs⟩ := Set.exists_subset_card_eq (hd.uniform hb ▸ hk)
  exact Set.mem_iUnion₂.mpr ⟨s, ⟨ss.trans (d.block_subset hb), cs⟩, hb, ss⟩

/-- An incidence system is an `S(t,k,n)` Steiner system if the ambient set has size `n`, every
subset of size `t` is a subset of exactly one block, and every block has size exactly `k`. -/
def IsSteiner (d : IncidenceSystem α β) (t k n : ℕ) := d.IsDesign t n k 1

@[simp, grind .]
protected theorem IsSteiner.discrete (s : Set α) : (discrete s).IsSteiner 1 1 s.ncard :=
  IsDesign.discrete s

@[simp, grind .]
protected theorem IsSteiner.indiscrete (s : Set α) (b : β) (k : ℕ) :
    (indiscrete s b).IsSteiner k s.ncard s.ncard :=
  IsDesign.indiscrete s b k

theorem IsSteiner.isSimple {d : IncidenceSystem α β} {t k n : ℕ} (hd : d.IsSteiner t k n)
    (htk : t ≤ k) : d.IsSimple where
  block_injOn_blockSet b₁ hb₁ b₂ hb₂ h := by
    obtain ⟨s, hs, hst⟩ := Set.exists_subset_card_eq (hd.uniform hb₁ ▸ htk)
    exact Set.subsingleton_of_ncard_eq_one
      (hd.balanced s (hs.trans (d.block_subset hb₁)) hst) ⟨hb₁, hs⟩ ⟨hb₂, h ▸ hs⟩

/-- The fundamental equation relating parameters of a block design. -/
theorem IsDesign.param_eq {d : IncidenceSystem α β} {t n k l : ℕ} (hd : d.IsDesign t n k l)
    (hk : t ≤ k) (s : Set α) (hsd : s ⊆ d.carrier) (hst : s.ncard ≤ t) :
    {b ∈ d.blockSet | s ⊆ d.block b}.ncard * (k - s.ncard).choose (t - s.ncard) =
    l * (n - s.ncard).choose (t - s.ncard) := by
  obtain cs | cs := hst.eq_or_lt
  · simp [cs, hd.balanced s hsd cs]
  -- Finiteness of blocks containing `s` transfers to blocks containing any `t`-subset.
  -- By contraposition, the result holds when `l = 0`.
  obtain rfl | hl := eq_or_ne l 0
  · suffices {b ∈ d.blockSet | s ⊆ d.block b}.ncard = 0 by lia
    by_contra fb
    obtain ⟨b, mb, ss⟩ := Set.nonempty_of_ncard_ne_zero fb
    apply Set.finite_of_ncard_ne_zero at fb
    obtain ⟨u, bu, pu, cu⟩ := Set.exists_subsuperset_card_eq ss hst (hd.uniform mb ▸ hk)
    have fu : {b ∈ d.blockSet | u ⊆ d.block b}.Finite := fb.subset (by grind)
    exact Set.ncard_ne_zero_of_mem (a := b) (by grind) (by grind) (hd.balanced u (by grind) cu)
  -- If the carrier is infinite (`n = 0`) but blocks are finite, infinitely many blocks are needed
  -- to cover all extensions of `s`.
  obtain rfl | hn := eq_or_ne n 0
  · suffices {b ∈ d.blockSet | s ⊆ d.block b}.ncard = 0 by lia [Nat.choose_eq_zero_of_lt]
    by_contra fb
    obtain ⟨b, mb, ss⟩ := Set.nonempty_of_ncard_ne_zero fb
    apply Set.finite_of_ncard_ne_zero at fb
    have ic : d.carrier.Infinite := fun fc ↦ by
      lia [Set.ncard_le_ncard (d.block_subset mb) fc, hd.uniform mb, hd.card_carrier]
    obtain ⟨a, ma, na⟩ :=
      ic.exists_notMem_finite (fb.biUnion fun b hb ↦ hd.finite_block (by lia) hb.1)
    obtain ⟨u, -, bu, pu, cu⟩ := ic.exists_superset_ncard_eq (by grind)
      (((hd.finite_block (by lia) mb).subset ss).insert a) ((Set.ncard_insert_le ..).trans cs)
    obtain ⟨c, mc, su⟩ := Set.nonempty_of_ncard_ne_zero (hd.balanced u pu cu ▸ hl)
    exact na (Set.mem_iUnion₂.mpr (by grind))
  -- When `n, l ≠ 0` we can employ the classical double counting argument.
  classical
  have fc := hd.finite hn
  have fb := (hd.finite_blockSet hk hn hl).sep (s ⊆ d.block ·)
  let T := {u ⊆ d.carrier | s ⊆ u ∧ u.ncard = t}
  have fT : T.Finite := fc.powerset.subset (by grind)
  suffices fb.toFinset.card * (k - s.ncard).choose (t - s.ncard) = fT.toFinset.card * l by
    grind [Set.ncard_eq_toFinset_card, Set.ncard_ofPred_subset_superset_ncard fc hsd hst]
  refine Finset.card_mul_eq_card_mul (d.block · ⊇ ·) (fun b mb ↦ ?_) fun u mu ↦ ?_
  · rw [fb.mem_toFinset] at mb
    rw [← hd.uniform mb.1,
      ← Set.ncard_ofPred_subset_superset_ncard (fc.subset (d.block_subset mb.1)) mb.2 hst,
      ← Set.ncard_coe_finset]
    congr! with u
    grind [Finset.coe_bipartiteAbove, Set.Finite.mem_toFinset]
  · rw [fT.mem_toFinset] at mu
    rw [← hd.balanced u mu.1 mu.2.2, ← Set.ncard_coe_finset]
    congr! with b
    grind [Finset.coe_bipartiteBelow, Set.Finite.mem_toFinset]

lemma IsDesign.ncard_blockSet_mul {d : IncidenceSystem α β} {t n k l : ℕ} (hd : d.IsDesign t n k l)
    (hk : t ≤ k) : d.blockSet.ncard * k.choose t = l * n.choose t := by
  simpa using hd.param_eq hk ∅

/-- The fundamental divisibility relation between parameters of a block design. -/
lemma IsDesign.param_dvd {d : IncidenceSystem α β} {t n k l : ℕ} (hd : d.IsDesign t n k l)
    (hk : t ≤ k) (i : ℕ) : (k - i).choose (t - i) ∣ l * (n - i).choose (t - i) := by
  obtain hi | hi : t - i = 0 ∨ i < t := by lia
  · simp [hi]
  obtain hi' | hi' : n - i = 0 ∨ i < n := by lia
  · rw [show t - i = t - i - 1 + 1 by lia]
    simp [hi']
  obtain ⟨s, cs, rfl⟩ := Set.exists_subset_card_eq (hd.card_carrier ▸ hi'.le)
  exact dvd_of_mul_left_eq _ (hd.param_eq hk _ cs hi.le)

nonrec theorem IsSteiner.param_eq {d : IncidenceSystem α β} {t k n : ℕ} (hd : d.IsSteiner t k n)
    (hk : t ≤ k) (s : Set α) (hsd : s ⊆ d.carrier) (hst : s.ncard ≤ t) :
    {b ∈ d.blockSet | s ⊆ d.block b}.ncard * (k - s.ncard).choose (t - s.ncard) =
    (n - s.ncard).choose (t - s.ncard) := by
  simpa using hd.param_eq hk s hsd hst

lemma IsSteiner.ncard_blockSet_mul {d : IncidenceSystem α β} {t k n : ℕ} (hd : d.IsSteiner t k n)
    (hk : t ≤ k) : d.blockSet.ncard * k.choose t = n.choose t := by
  simpa using hd.param_eq hk ∅

nonrec lemma IsSteiner.param_dvd {d : IncidenceSystem α β} {t k n : ℕ} (hd : d.IsSteiner t k n)
    (hk : t ≤ k) (i : ℕ) : (k - i).choose (t - i) ∣ (n - i).choose (t - i) := by
  simpa using hd.param_dvd hk i

/-- Consider a `k`-uniform incidence system on `n` points where for every `t`-subset _there exists_
a block containing it, and there are the right number of blocks for a Steiner system.
Then the incidence system is actually a Steiner system. -/
theorem IsSteiner.of_blockSet_ncard {d : IncidenceSystem α β} {t k n : ℕ}
    (hn : n ≠ 0) (cc : d.carrier.ncard = n) (uni : d.IsUniform k)
    (ex : ∀ s ⊆ d.carrier, s.ncard = t → ∃ b ∈ d.blockSet, s ⊆ d.block b)
    (cbs : d.blockSet.ncard * k.choose t = n.choose t) :
    d.IsSteiner t k n where
  card_carrier := cc
  uniform := uni.uniform
  balanced s ss cs := by
    classical
    have fc := Set.finite_of_ncard_ne_zero (cc ▸ hn)
    have htn : t ≤ n := by simpa [cs, cc] using Set.ncard_le_ncard ss fc
    have fb : d.blockSet.Finite := Set.finite_of_ncard_ne_zero (by lia [Nat.choose_pos htn])
    let T := {u ⊆ d.carrier | u.ncard = t}
    have fT : T.Finite := fc.powerset.subset (by grind)
    have ca (b) (hb : b ∈ fb.toFinset) :
        (fT.toFinset.bipartiteAbove (d.block · ⊇ ·) b).card = k.choose t := by
      rw [fb.mem_toFinset] at hb
      rw [← uni.uniform hb, ← Set.ncard_powerset_ncard (fc.subset (d.block_subset hb)),
        ← Set.ncard_coe_finset]
      congr! with u
      grind [Finset.coe_bipartiteAbove, Set.Finite.mem_toFinset]
    have sc : ∑ u ∈ fT.toFinset, (fb.toFinset.bipartiteBelow (d.block · ⊇ ·) u).card =
        fT.toFinset.card := by
      rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Finset.sum_const_nat ca,
        ← Set.ncard_eq_toFinset_card d.blockSet fb, cbs, ← Set.ncard_eq_toFinset_card T fT,
        Set.ncard_powerset_ncard fc, cc]
    have key (u) (hu : u ∈ fT.toFinset) :
        1 ≤ (fb.toFinset.bipartiteBelow (d.block · ⊇ ·) u).card := by
      rw [Finset.one_le_card]
      rw [fT.mem_toFinset] at hu
      obtain ⟨b, hb, hub⟩ := ex u hu.1 hu.2
      exact ⟨b, by simp [hb, hub]⟩
    replace key : ∀ u ∈ fT.toFinset, 1 = (fb.toFinset.bipartiteBelow (d.block · ⊇ ·) u).card :=
      (Finset.sum_eq_sum_iff_of_le key).mp (by simp [sc.symm])
    simpa [← Set.ncard_coe_finset] using (key s (fT.mem_toFinset.mpr ⟨ss, cs⟩)).symm

end IncidenceSystem
