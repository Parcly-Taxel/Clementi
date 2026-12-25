/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.ApplyFun

/-! # Fin lemmas not in mathlib -/

public section

namespace Fin

variable {n : ℕ}

/-- Multiplication by two is injective in `Fin n` with *odd* `n`. -/
lemma add_self_inj_of_odd {x y : Fin (2 * n + 1)} (h : x + x = y + y) : x = y := by
  simp only [← val_inj, val_add, ← two_mul] at h
  apply_fun ((n + 1) * · % (2 * n + 1)) at h
  simp only [Nat.mul_mod_mod, show ∀ k, (n + 1) * (2 * k) = (2 * n + 1) * k + k by lia,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  lia

lemma eq_ofNat_mul_add_self {x : Fin (2 * n + 1)} : x = .ofNat _ (n + 1) * (x + x) := by
  simp [← val_inj, val_mul, val_add, show ∀ k, (n + 1) * (k + k) = (2 * n + 1) * k + k by lia,
    Nat.mod_eq_of_lt x.isLt]

section SkolemAverage

/-- The "averaging" function used in `skolemSTS1`. -/
@[expose, simps]
def skolemAverage (x y : Fin (n + n)) : Fin (n + n) where
  val := (x + y).val / 2 + (x + y).val % 2 * n
  isLt := by (obtain h | h : (x + y).val % 2 = 0 ∨ (x + y).val % 2 = 1 := by lia) <;> lia

lemma skolemAverage_comm {x y : Fin (n + n)} : skolemAverage x y = skolemAverage y x := by
  ext; simp [add_comm]

lemma exists_skolemAverage (x y : Fin (n + n)) : ∃ z, skolemAverage x z = y := by
  obtain rfl | _ := eq_zero_or_neZero n; · exact x.elim0
  cases y using addCases with
  | left y =>
    refine ⟨y.castAdd n + y.castAdd n - x, ?_⟩
    ext
    simp [val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * y.val < 2 * n by lia)]
  | right y =>
    refine ⟨y.castAdd n + y.castAdd n + 1 - x, ?_⟩
    ext
    simp [val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * y.val + 1 < 2 * n by lia)]
    lia

@[simp]
lemma skolemAverage_addNat_addNat_succ [NeZero n] {x : Fin n} :
    skolemAverage (x.addNat n) (x.addNat n + 1) = x.addNat n := by
  ext
  simp [val_add, show x + n + (x + n + 1) = 2 * x + 1 + (n + n) by lia, Nat.mul_add_div,
    Nat.mod_eq_of_lt (show 2 * x + 1 < n + n by lia)]

lemma skolemAverage_castAdd_castAdd {x : Fin n} :
    skolemAverage (x.castAdd n) (x.castAdd n) = x.castAdd n := by
  ext
  simp [val_add, ← two_mul, Nat.mod_eq_of_lt (show 2 * x.val < 2 * n by lia)]

lemma skolemAverage_natAdd_natAdd {x : Fin n} :
    skolemAverage (x.natAdd n) (x.natAdd n) = x.castAdd n := by
  ext
  simp [val_add, ← two_mul, mul_add, Nat.mod_eq_of_lt (show 2 * x.val < 2 * n by lia)]

end SkolemAverage

lemma not_succ_modEq_self_of_even [NeZero n] (ev : n % 2 = 0) (i : Fin n) :
    (i + 1).val % 2 ≠ i.val % 2 := by
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by lia [‹NeZero n›.ne])]
  split_ifs <;> lia

lemma val_mul_ne_zero {x : Fin n} (_ : NeZero n := x.neZero) {r : (Fin n)ˣ} (nx : x ≠ 0) :
    r.val * x ≠ 0 := by
  contrapose nx
  simpa using congr(r.inv * $nx)

end Fin
