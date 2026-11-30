/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Common.Geometry
public import Clementi.Graph.Transitive.Holt
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# The Holt graph is a unit-distance graph

I discovered this embedding (which has no vertices lying on non-incident edges) in April 2021:
https://github.com/Parcly-Taxel/Shibuya/commit/9fef98b849656d219d103ca955735b266169e666

Let `c = ³√3`, `t x = 2 cos(xπ/9)` and `f x = ((2/c-1) + (c-2/c)(t x) + (1-1/c)(t x)^2) / 3`.
Let `r₀ = √(f 8) = 0.674645...`, `r₁ = √(f 4) = 0.384270...` and `r₂ = √(f 2) = 0.630229...`;
`t 2, t 4, t 8` are the three roots of `x^3 - 3x + 1`. Then `(0, 0), (0, 1), (0, 2)` in
`holtGraph` are placed at `(r₀, 0), (-r₁, 0), (-r₂, 0)` respectively.
`(a, b)` is the rotation by `2π/9 * a * 4^b` about the origin of `(0, b)`.
-/

public noncomputable section

open Real EuclideanSpace

namespace SimpleGraph.Holt

/-- The cube root of 3. -/
abbrev c : ℝ := 3 ^ (3⁻¹ : ℝ)

@[grind =] lemma c_equation : c ^ 3 = 3 := by
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  simp

/-- A closed-form expression that gives the squared x-coordinates of the embedding's points
on the x-axis when `t = 2 cos({2,4,8}π / 9)`. -/
def f (t : ℝ) : ℝ := ((1 - c⁻¹) * t ^ 2 + (c - 2 * c⁻¹) * t + (2 * c⁻¹ - 1)) / 3

/-- The base function of the Holt graph's unit-distance embedding. -/
def udMap : Fin 9 × Fin 3 → E2
  | (a, b) => rotate2D (2 * π / 9 * (a * 4 ^ b.val : Fin 9))
      !₂[![1, -1, -1] b * √(f (2 * cos (![8, 4, 2] b * π / 9))), 0]

/-! ### `udMap` is injective

TODO: when `dyadic_interval` can handle
* division (https://github.com/leanprover-community/mathlib4/pull/46311)
* rpow (https://github.com/leanprover-community/mathlib4/pull/45432)
* cosine (https://github.com/leanprover-community/mathlib4/pull/46628)
use it more. -/

section Injective

lemma c_mem_Ioo : c ∈ Set.Ioo 1.44224957 1.44224958 := by
  rw [Set.mem_Ioo]
  conv_lhs => rw [← (show Odd 3 by lia).pow_lt_pow, c_equation]
  conv_rhs => rw [← (show Odd 3 by lia).pow_lt_pow, c_equation]
  norm_num

lemma c_inv_mem_Ioo : c⁻¹ ∈ Set.Ioo 0.69336127 0.69336128 := by
  rw [Set.mem_Ioo]
  conv_lhs => rw [← (show Odd 3 by lia).pow_lt_pow, inv_pow, c_equation]
  conv_rhs => rw [← (show Odd 3 by lia).pow_lt_pow, inv_pow, c_equation]
  norm_num

lemma zeta9_decomp {t : ℝ} :
    t^3 - 3*t + 1 = (t - 2*cos (2*π/9)) * (t - 2*cos (4*π/9)) * (t - 2*cos (8*π/9)) := by
  rw [show 4 * π / 9 = 2 * (2 * π / 9) by ring, show 8 * π / 9 = 2 * (2 * (2 * π / 9)) by ring]
  simp_rw [cos_two_mul]
  set a := cos (2 * π / 9)
  have ha : _ = 4 * a ^ 3 - 3 * a := (2 * π / 9).cos_three_mul
  rw [show 3 * (2 * π / 9) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at ha
  grind

lemma two_mul_cos2p9_mem_Ioo : 2 * cos (2 * π / 9) ∈ Set.Ioo 1.53208888 1.53208889 := by
  obtain ⟨t, mt, ht⟩ : ∃ t ∈ Set.Ioo (1.53208888 : ℝ) 1.53208889, t ^ 3 - 3 * t + 1 = 0 :=
    intermediate_value_Ioo (by norm_num) (by fun_prop) (by norm_num)
  convert ← mt
  simp_rw [zeta9_decomp, mul_eq_zero, sub_eq_zero] at ht
  have n₁ : t ≠ 2 * cos (8 * π / 9) := by
    contrapose mt with rfl
    have := (8 * π / 9).cos_neg_of_pi_div_two_lt_of_lt (by grind [pi_pos]) (by grind [pi_pos])
    exact Set.notMem_Ioo_of_le (by linarith)
  have n₂ : t ≠ 2 * cos (4 * π / 9) := by
    contrapose mt with rfl
    have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by grind [pi_pos])
      (show π / 3 < 4 * π / 9 by grind [pi_pos])
    rw [cos_pi_div_three] at this
    exact Set.notMem_Ioo_of_le (by linarith)
  exact (ht.resolve_right n₁).resolve_right n₂

lemma two_mul_cos4p9_mem_Ioo : 2 * cos (4 * π / 9) ∈ Set.Ioo 0.34729635 0.34729636 := by
  obtain ⟨t, mt, ht⟩ : ∃ t ∈ Set.Ioo (0.34729635 : ℝ) 0.34729636, t ^ 3 - 3 * t + 1 = 0 :=
    intermediate_value_Ioo' (by norm_num) (by fun_prop) (by norm_num)
  convert ← mt
  simp_rw [zeta9_decomp, mul_eq_zero, sub_eq_zero] at ht
  have n₁ : t ≠ 2 * cos (8 * π / 9) := by
    contrapose mt with rfl
    have := (8 * π / 9).cos_neg_of_pi_div_two_lt_of_lt (by grind [pi_pos]) (by grind [pi_pos])
    exact Set.notMem_Ioo_of_le (by linarith)
  have n₂ : t ≠ 2 * cos (2 * π / 9) := by
    contrapose mt with rfl
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos2p9_mem_Ioo.1])
  exact (ht.resolve_right n₁).resolve_left n₂

lemma two_mul_cos8p9_mem_Ioo : 2 * cos (8 * π / 9) ∈ Set.Ioo (-1.87938525) (-1.87938524) := by
  obtain ⟨t, mt, ht⟩ : ∃ t ∈ Set.Ioo (-1.87938525 : ℝ) (-1.87938524), t ^ 3 - 3 * t + 1 = 0 :=
    intermediate_value_Ioo (by norm_num) (by fun_prop) (by norm_num)
  convert ← mt
  simp_rw [zeta9_decomp, mul_eq_zero, sub_eq_zero, or_assoc] at ht
  have n₁ : t ≠ 2 * cos (2 * π / 9) := by
    contrapose mt with rfl
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos2p9_mem_Ioo.1])
  have n₂ : t ≠ 2 * cos (4 * π / 9) := by
    contrapose mt with rfl
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos4p9_mem_Ioo.1])
  exact (ht.resolve_left n₁).resolve_left n₂

theorem f8_bound : √(f (2 * cos (8 * π / 9))) ∈ Set.Ioo 0.674645 0.674646 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_mem_Ioo
  have bd := c_inv_mem_Ioo
  have bt := two_mul_cos8p9_mem_Ioo
  generalize 2 * cos (8 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

theorem f4_bound : √(f (2 * cos (4 * π / 9))) ∈ Set.Ioo 0.384270 0.384271 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_mem_Ioo
  have bd := c_inv_mem_Ioo
  have bt := two_mul_cos4p9_mem_Ioo
  generalize 2 * cos (4 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

theorem f2_bound : √(f (2 * cos (2 * π / 9))) ∈ Set.Ioo 0.630229 0.630230 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_mem_Ioo
  have bd := c_inv_mem_Ioo
  have bt := two_mul_cos2p9_mem_Ioo
  generalize 2 * cos (2 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

lemma injective_sqrt_f : (fun b ↦ √(f (2 * cos (![8, 4, 2] b * π / 9)))).Injective := by
  by_contra con
  rw [Function.not_injective_iff] at con
  obtain ⟨b₁, b₂, e, hn⟩ := con
  wlog lb : b₁ < b₂ generalizing b₁ b₂
  · exact this _ _ e.symm hn.symm (by lia)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      b₁ = 0 ∧ b₂ = 1 ∨ b₁ = 0 ∧ b₂ = 2 ∨ b₁ = 1 ∧ b₂ = 2 := by lia
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left f8_bound (e ▸ f4_bound)
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left f8_bound (e ▸ f2_bound)
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left f4_bound (e ▸ f2_bound)

lemma sign_mul_sqrt_f_ne_zero {b : Fin 3} :
    ![1, -1, -1] b * √(f (2 * cos (![8, 4, 2] b * π / 9))) ≠ 0 := by
  rw [mul_ne_zero_iff_left (by fin_cases b <;> simp)]
  fin_cases b <;> simp only [Fin.reduceFinMk, Matrix.cons_val]
  · positivity [f8_bound.1]
  · positivity [f4_bound.1]
  · positivity [f2_bound.1]

lemma two_mul_p9_mul_mem_Ico {i : Fin 9} : 2 * π / 9 * i ∈ Set.Ico 0 (2 * π) := by
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div₀, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (mod_cast i.is_lt) two_pi_pos

theorem injective_udMap : udMap.Injective := fun (a₁, b) (a₂, b') e ↦ by
  simp only [udMap] at e
  have beq : b = b' := by
    apply_fun (‖·‖) at e
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at e
    simp_rw [(rotate2D _).norm_map, real_norm_sq_eq] at e
    replace e : (![1, -1, -1] b * √(f (2 * cos (![8, 4, 2] b * π / 9)))) ^ 2 =
        (![1, -1, -1] b' * √(f (2 * cos (![8, 4, 2] b' * π / 9)))) ^ 2 := by simpa using e
    have bsq b : (![1, -1, -1] b) ^ 2 = (1 : ℝ) := by fin_cases b <;> simp
    iterate 2 rw [mul_pow, bsq, one_mul] at e
    rw [sq_eq_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)] at e
    exact injective_sqrt_f e
  subst b'
  set θ₁ := 2 * π / 9 * (a₁ * 4 ^ b.val : Fin 9)
  set θ₂ := 2 * π / 9 * (a₂ * 4 ^ b.val : Fin 9)
  replace e : cos θ₁ = cos θ₂ ∧ sin θ₁ = sin θ₂ := by
    simpa [mul_right_inj' sign_mul_sqrt_f_ne_zero] using e
  replace e := cos_sin_mem_Ico_inj e.1 e.2 two_mul_p9_mul_mem_Ico two_mul_p9_mul_mem_Ico
  rw [mul_right_inj' (by positivity), Nat.cast_inj, Fin.val_eq_val] at e
  apply_fun (· * 7 ^ b.val) at e
  simpa [mul_assoc, ← mul_pow] using e

end Injective

/-- A unit-distance embedding of the Holt graph. -/
def unitDistEmbedding : holtGraph.UnitDistEmbedding E2 where
  p := sorry
  unit_dist := sorry

end SimpleGraph.Holt
