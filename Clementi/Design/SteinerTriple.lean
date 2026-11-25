/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Design.Defs

/-!
# Skolem's construction of Steiner triple systems

Thoralf Skolem, "Some Remarks on the Triple Systems of Steiner",
_Mathematica Scandinavica_, vol. 6, pp. 273–280, December 1958.
doi:[10.7146/math.scand.a-10551](https://doi.org/10.7146/math.scand.a-10551)
-/

@[expose] public section

lemma mod_eq_of_isSteiner_two_three {α β : Type*} {d : IncidenceSystem α β} {n : ℕ}
    (hn : n ≠ 0) (hd : d.IsSteiner 2 3 n) : n % 6 = 1 ∨ n % 6 = 3 := by
  have d₁ : 2 ∣ n - 1 := by simpa using hd.param_dvd (by lia) 1
  suffices n % 3 ≠ 2 by lia
  have d₀ : 3 ∣ n.choose 2 := hd.param_dvd (by lia) 0
  contrapose d₀
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := by simpa [Nat.mod_eq_iff] using d₀
  lia [Nat.choose_two_right]

variable {n : ℕ}

/-- A Steiner triple system on `6 * n + 3` points. -/
@[simps]
def skolemSTS3 (n : ℕ) : IncidenceSystem (Fin 3 × Fin (2 * n + 1))
    (Fin (2 * n + 1) ⊕ Fin 3 × Fin (2 * n + 1) × Fin (2 * n + 1)) where
  carrier := Set.univ
  blockSet := Set.range .inl ∪ .inr '' {t | t.2.1 < t.2.2}
  block
  | .inl i => Set.range (·, i)
  | .inr (r, x, y) => {(r, x), (r, y), (r + 1, .ofNat _ (n + 1) * (x + y))}

/-- Multiplication by two is injective in `Fin n` with **odd** `n`. -/
lemma Fin.add_self_inj_of_odd {x y : Fin (2 * n + 1)} (h : x + x = y + y) : x = y := by
  simp only [← val_inj, val_add, ← two_mul] at h
  apply_fun ((n + 1) * · % (2 * n + 1)) at h
  simp only [Nat.mul_mod_mod, show ∀ k, (n + 1) * (2 * k) = (2 * n + 1) * k + k by lia,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  lia

lemma Fin.eq_ofNat_mul_add_self {x : Fin (2 * n + 1)} : x = .ofNat _ (n + 1) * (x + x) := by
  simp [← val_inj, val_mul, val_add, show ∀ k, (n + 1) * (k + k) = (2 * n + 1) * k + k by lia,
    Nat.mod_eq_of_lt x.isLt]

theorem isSteiner_skolemSTS3 : (skolemSTS3 n).IsSteiner 2 3 (6 * n + 3) := by
  apply IncidenceSystem.IsSteiner.of_blockSet_ncard (by lia) (by simp; lia)
  · constructor; intro _ m
    obtain ⟨x, rfl⟩ | ⟨⟨r, x, y⟩, h : x < y, rfl⟩ := m
    · rw [block_skolemSTS3, Set.ncard_range_of_injective (Prod.mk_left_injective x),
        Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [block_skolemSTS3, Set.ncard_insert_of_notMem (by simp [h.ne]), Set.ncard_pair (by simp)]
  · rintro p - cp
    rw [Set.ncard_eq_two] at cp
    obtain ⟨⟨i, x⟩, ⟨j, y⟩, hn, rfl⟩ := cp
    wlog hij : x = y ∨ i = j ∧ x < y ∨ i + 1 = j ∧ x ≠ y generalizing i j x y
    · convert this _ _ _ _ hn.symm (by lia) using 3
      rw [Set.pair_comm]
    obtain rfl | ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩ := hij
    · -- Vertical pairs in Skolem's paper
      exact ⟨.inl x, by simp, by simp [Set.pair_subset_iff]⟩
    · -- Horizontal pairs
      exact ⟨.inr (i, x, y), by simp [hxy], by simp [Set.pair_subset_iff]⟩
    · -- Oblique pairs
      replace hn : x ≠ y + y - x := by
        contrapose hxy
        rw [eq_sub_iff_add_eq] at hxy
        exact Fin.add_self_inj_of_odd hxy
      obtain h | h := hn.lt_or_gt
      · exact ⟨.inr (i, x, y + y - x), by simp [h], by simpa using Fin.eq_ofNat_mul_add_self⟩
      · exact ⟨.inr (i, y + y - x, x), by simp [h],
          by simpa [Set.subset_insert_iff, hn.symm] using Fin.eq_ofNat_mul_add_self⟩
  · have e₁ : {t : Fin 3 × Fin (2 * n + 1) × Fin (2 * n + 1) | t.2.1 < t.2.2} =
        .univ ×ˢ {p | p.1 < p.2} := by ext; simp
    have e₂ : {p : Fin (2 * n + 1) × Fin (2 * n + 1) | p.1 < p.2}.ncard =
        (2 * n + 1).choose 2 := by
      simp [Set.ncard_eq_toFinset_card', Fintype.card_product_filter_lt]
    rw [blockSet_skolemSTS3, Set.ncard_union_eq (by simp),
      Set.ncard_image_of_injective _ Sum.inr_injective, e₁, Set.ncard_prod, e₂, Set.ncard_univ,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin, Nat.card_fin]
    lia [Nat.choose_two_right]

/-- The "averaging" function used in `skolemSTS1`. -/
@[simps]
def skolemAverage (x y : Fin (n + n)) : Fin (n + n) where
  val := (x + y).val / 2 + (x + y).val % 2 * n
  isLt := by (obtain h | h : (x + y).val % 2 = 0 ∨ (x + y).val % 2 = 1 := by lia) <;> lia

lemma skolemAverage_comm {x y : Fin (n + n)} : skolemAverage x y = skolemAverage y x := by
  ext; simp [add_comm]

lemma exists_skolemAverage (x y : Fin (n + n)) : ∃ z, skolemAverage x z = y := by
  obtain rfl | _ := eq_zero_or_neZero n; · exact x.elim0
  cases y using Fin.addCases with
  | left y =>
    refine ⟨y.castAdd n + y.castAdd n - x, ?_⟩
    ext
    simp [Fin.val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * y.val < 2 * n by lia)]
  | right y =>
    refine ⟨y.castAdd n + y.castAdd n + 1 - x, ?_⟩
    ext
    simp [Fin.val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * y.val + 1 < 2 * n by lia)]
    lia

@[simp]
lemma skolemAverage_addNat_addNat_succ [NeZero n] {x : Fin n} :
    skolemAverage (x.addNat n) (x.addNat n + 1) = x.addNat n := by
  ext
  simp_rw [skolemAverage_val, Fin.val_add, Fin.val_addNat, Fin.val_one', Nat.add_mod_mod,
    show x + n + (x + n + 1) = 2 * x + 1 + (n + n) by lia, Nat.add_mod_right,
    Nat.mod_eq_of_lt (show 2 * x + 1 < n + n by lia), Nat.mul_add_mod_self_left]
  lia

lemma skolemAverage_castAdd_castAdd {x : Fin n} :
    skolemAverage (x.castAdd n) (x.castAdd n) = x.castAdd n := by
  ext
  simp [Fin.val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * x.val < 2 * n by lia)]

lemma skolemAverage_natAdd_natAdd {x : Fin n} :
    skolemAverage (x.natAdd n) (x.natAdd n) = x.castAdd n := by
  ext
  simp [Fin.val_add, ← two_mul, mul_add, Nat.mod_eq_of_lt (show 2 * x.val < 2 * n by lia)]

/-- A Steiner triple system on `6 * n + 1` points. -/
@[simps]
def skolemSTS1 (n : ℕ) : IncidenceSystem (Option (Fin 3 × Fin (n + n)))
    (Fin n ⊕ Fin 3 × Fin n ⊕ Fin 3 × Fin (n + n) × Fin (n + n)) where
  carrier := Set.univ
  blockSet := Set.range .inl ∪ (.inr '' Set.range .inl ∪ .inr '' .inr '' {t | t.2.1 < t.2.2})
  block
  | .inl x => Set.range fun j : Fin 3 ↦ ↑(j, x.castAdd n)
  | .inr (.inl (i, x)) => {none, ↑(i, x.natAdd n), ↑(i + 1, x.castAdd n)}
  | .inr (.inr (i, x, y)) => {↑(i, x), ↑(i, y), ↑(i + 1, skolemAverage x y)}

lemma isSteiner_skolemSTS1_aux {i j : Fin 3} {x y : Fin (n + n)} (h : (i, x) ≠ (j, y)) :
    ∃ b ∈ (skolemSTS1 n).blockSet, {↑(i, x), ↑(j, y)} ⊆ (skolemSTS1 n).block b := by
  obtain rfl | _ := eq_zero_or_neZero n; · exact x.elim0
  wlog hij : i = j ∧ x < y ∨ i + 1 = j generalizing i j x y
  · convert this h.symm (by clear this; grind) using 3
    rw [Set.pair_comm]
  obtain ⟨rfl, hxy⟩ | rfl := hij
  · -- Horizontal pairs
    exact ⟨.inr (.inr (i, x, y)), by simp [hxy], by simp [Set.pair_subset_iff]⟩
  obtain rfl | nxy := eq_or_ne x y
  · -- Vertical pairs
    cases x using Fin.addCases with
    | left x => exact ⟨.inl x, by simp, by simp [Set.pair_subset_iff]⟩
    | right x =>
      have hn : x.natAdd n ≠ x.natAdd n + 1 := by
        rw [left_ne_add, ← Fin.val_ne_zero_iff, Fin.val_one', Ne, Nat.one_mod_eq_zero_iff]
        lia
      obtain l | l := hn.lt_or_gt <;>
      exact ⟨.inr (.inr (i, _, _)), by simpa using l, by simp [skolemAverage_comm]⟩
  -- Oblique pairs
  obtain ⟨z, rfl⟩ := exists_skolemAverage x y
  obtain rfl | hn := eq_or_ne x z
  · cases x using Fin.addCases with
    | left x => exact (nxy skolemAverage_castAdd_castAdd.symm).elim
    | right x => exact skolemAverage_natAdd_natAdd ▸ ⟨.inr (.inl (i, x)), by simp, by simp⟩
  obtain l | l := hn.lt_or_gt <;>
  exact ⟨.inr (.inr (i, _, _)), by simpa using l, by simp [skolemAverage_comm]⟩

theorem isSteiner_skolemSTS1 : (skolemSTS1 n).IsSteiner 2 3 (6 * n + 1) := by
  apply IncidenceSystem.IsSteiner.of_blockSet_ncard (by lia) (by simp; lia)
  · constructor; intro _ m
    obtain ⟨x, rfl⟩ | ⟨_, ⟨⟨i, x⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨i, x, y⟩, h : x < y, rfl⟩, rfl⟩ := m
    · rw [block_skolemSTS1, Set.ncard_range_of_injective, Nat.card_fin]
      exact (Option.some_injective _).comp (Prod.mk_left_injective _)
    · rw [block_skolemSTS1, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    · rw [block_skolemSTS1, Set.ncard_insert_of_notMem (by simp [h.ne]), Set.ncard_pair (by simp)]
  · rintro p - cp
    rw [Set.ncard_eq_two] at cp
    obtain ⟨o₁, o₂, hn, rfl⟩ := cp
    wlog so₂ : o₂.isSome generalizing o₁ o₂
    · replace so₂ : o₂ = none := by simpa using so₂
      have so₁ : o₁.isSome := by contrapose hn; simpa [so₂] using hn
      convert this _ _ hn.symm so₁ using 3
      rw [Set.pair_comm]
    rw [Option.isSome_iff_exists] at so₂
    obtain ⟨⟨j, y⟩, rfl⟩ := so₂
    obtain rfl | ⟨i, x⟩ := o₁
    · -- Pairs with the exceptional element
      cases y using Fin.addCases with
      | left y => exact ⟨.inr (.inl (j - 1, y)), by simp, by simp⟩
      | right y => exact ⟨.inr (.inl (j, y)), by simp, by simp⟩
    exact isSteiner_skolemSTS1_aux (by simpa using hn)
  · have e₁ : {t : Fin 3 × Fin (n + n) × Fin (n + n) | t.2.1 < t.2.2} =
        .univ ×ˢ {p | p.1 < p.2} := by ext; simp
    have e₂ : {p : Fin (n + n) × Fin (n + n) | p.1 < p.2}.ncard = (2 * n).choose 2 := by
      simp [Set.ncard_eq_toFinset_card', Fintype.card_product_filter_lt, two_mul]
    rw [blockSet_skolemSTS1, Set.ncard_union_eq (by simp), Set.ncard_union_eq (by grind)]
    simp_rw [Set.ncard_image_of_injective _ Sum.inr_injective, e₁, Set.ncard_prod, e₂,
      Set.ncard_range_of_injective Sum.inl_injective, Set.ncard_univ, Nat.card_prod, Nat.card_fin]
    match n with
    | 0 => simp
    | n + 1 => lia [Nat.choose_two_right]
