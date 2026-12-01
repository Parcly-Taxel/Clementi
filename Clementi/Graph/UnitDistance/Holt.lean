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

lemma c_bound : c ∈ Set.Ioo 1.44224957 1.44224958 := by
  rw [Set.mem_Ioo]
  conv_lhs => rw [← (show Odd 3 by lia).pow_lt_pow, c_equation]
  conv_rhs => rw [← (show Odd 3 by lia).pow_lt_pow, c_equation]
  norm_num

lemma c_inv_bound : c⁻¹ ∈ Set.Ioo 0.69336127 0.69336128 := by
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

lemma two_mul_cos2p9_bound : 2 * cos (2 * π / 9) ∈ Set.Ioo 1.53208888 1.53208889 := by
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

lemma two_mul_cos4p9_bound : 2 * cos (4 * π / 9) ∈ Set.Ioo 0.34729635 0.34729636 := by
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
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos2p9_bound.1])
  exact (ht.resolve_right n₁).resolve_left n₂

lemma two_mul_cos8p9_bound : 2 * cos (8 * π / 9) ∈ Set.Ioo (-1.87938525) (-1.87938524) := by
  obtain ⟨t, mt, ht⟩ : ∃ t ∈ Set.Ioo (-1.87938525 : ℝ) (-1.87938524), t ^ 3 - 3 * t + 1 = 0 :=
    intermediate_value_Ioo (by norm_num) (by fun_prop) (by norm_num)
  convert ← mt
  simp_rw [zeta9_decomp, mul_eq_zero, sub_eq_zero, or_assoc] at ht
  have n₁ : t ≠ 2 * cos (2 * π / 9) := by
    contrapose mt with rfl
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos2p9_bound.1])
  have n₂ : t ≠ 2 * cos (4 * π / 9) := by
    contrapose mt with rfl
    exact Set.notMem_Ioo_of_ge (by linarith [two_mul_cos4p9_bound.1])
  exact (ht.resolve_left n₁).resolve_left n₂

theorem f8_bound : f (2 * cos (8 * π / 9)) ∈ Set.Ioo 0.4551470 0.4551471 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_bound
  have bd := c_inv_bound
  have bt := two_mul_cos8p9_bound
  generalize 2 * cos (8 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

theorem rf8_bound : √(f (2 * cos (8 * π / 9))) ∈ Set.Ioo 0.674645 0.674646 := by
  have := f8_bound
  dyadic_interval [prec := 30]

theorem f4_bound : f (2 * cos (4 * π / 9)) ∈ Set.Ioo 0.1476640 0.1476641 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_bound
  have bd := c_inv_bound
  have bt := two_mul_cos4p9_bound
  generalize 2 * cos (4 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

theorem rf4_bound : √(f (2 * cos (4 * π / 9))) ∈ Set.Ioo 0.384270 0.384271 := by
  have := f4_bound
  dyadic_interval [prec := 30]

theorem f2_bound : f (2 * cos (2 * π / 9)) ∈ Set.Ioo 0.3971889 0.3971890 := by
  rw [f, div_eq_mul_inv, show (3⁻¹ : ℝ) = (3⁻¹ : ℚ) by simp]
  have bc := c_bound
  have bd := c_inv_bound
  have bt := two_mul_cos2p9_bound
  generalize 2 * cos (2 * π / 9) = t at bt ⊢
  dyadic_interval [prec := 30]

theorem rf2_bound : √(f (2 * cos (2 * π / 9))) ∈ Set.Ioo 0.630229 0.630230 := by
  have := f2_bound
  dyadic_interval [prec := 30]

lemma injective_sqrt_f : (fun b ↦ √(f (2 * cos (![8, 4, 2] b * π / 9)))).Injective := by
  by_contra con
  rw [Function.not_injective_iff] at con
  obtain ⟨b₁, b₂, e, hn⟩ := con
  wlog lb : b₁ < b₂ generalizing b₁ b₂
  · exact this _ _ e.symm hn.symm (by lia)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      b₁ = 0 ∧ b₂ = 1 ∨ b₁ = 0 ∧ b₂ = 2 ∨ b₁ = 1 ∧ b₂ = 2 := by lia
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left rf8_bound (e ▸ rf4_bound)
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left rf8_bound (e ▸ rf2_bound)
  · exact (Set.Ioo_disjoint_Ioo.mpr (by norm_num)).notMem_of_mem_left rf4_bound (e ▸ rf2_bound)

lemma f_pos (b : Fin 3) : 0 < f (2 * cos (![8, 4, 2] b * π / 9)) := by
  fin_cases b <;> simp only [Fin.reduceFinMk, Matrix.cons_val]
  · positivity [f8_bound.1]
  · positivity [f4_bound.1]
  · positivity [f2_bound.1]

lemma sign_mul_sqrt_f_ne_zero {b : Fin 3} :
    ![1, -1, -1] b * √(f (2 * cos (![8, 4, 2] b * π / 9))) ≠ 0 :=
  mul_ne_zero (by fin_cases b <;> simp) (sqrt_ne_zero'.mpr (f_pos b))

lemma two_mul_p9_mul_mem_Ico {i : Fin 9} : 2 * π / 9 * i ∈ Set.Ico 0 (2 * π) := by
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div₀, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (mod_cast i.isLt) two_pi_pos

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

/-! ### `udMap` places adjacent vertices at distance 1 -/

section UnitDistance

lemma f_identity {t : ℝ} (ht : t ^ 3 - 3 * t + 1 = 0) :
    (1 - f t - f (t ^ 2 - 2)) ^ 2 = (t + 2) * f t * f (t ^ 2 - 2) := by
  grind [f, show c⁻¹ = c ^ 2 / 3 by grind]

theorem dist_udMap_00_12 : dist (udMap (0, 0)) (udMap (1, 2)) = 1 := by
  suffices (√(f (2 * cos (8 * π / 9))) + √(f (2 * cos (2 * π / 9))) * cos (2 * π / 9 * 7)) ^ 2 +
      (√(f (2 * cos (2 * π / 9))) * sin (2 * π / 9 * 7)) ^ 2 = 1 by
    simp [*, udMap, dist_toLp_toLp_eq_one_iff]
  suffices 1 - √(f (2 * cos (8 * π / 9))) ^ 2 - √(f (2 * cos (2 * π / 9))) ^ 2 =
      2 * cos (2 * π - 4 * π / 9) * √(f (2 * cos (8 * π / 9))) * √(f (2 * cos (2 * π / 9))) by
    grind [cos_sq_add_sin_sq]
  obtain ⟨lb8, ub8⟩ := f8_bound
  obtain ⟨lb2, ub2⟩ := f2_bound
  iterate 2 rw [sq_sqrt (by positivity)]
  rw [cos_two_pi_sub, ← sq_eq_sq₀ (by linarith) (by positivity [two_mul_cos4p9_bound.1])]
  iterate 2 rw [mul_pow, sq_sqrt (by positivity)]
  set t := 2 * cos (8 * π / 9)
  have et₁ : (2 * cos (4 * π / 9)) ^ 2 = t + 2 := by
    grind [cos_two_mul, show 8 * π / 9 = 2 * (4 * π / 9) by ring]
  have et₂ : 2 * cos (2 * π / 9) = t ^ 2 - 2 := by
    rw [← cos_two_pi_sub]
    grind [cos_two_mul, show 2 * π - 2 * π / 9 = 2 * (8 * π / 9) by ring]
  rw [et₁, et₂]
  exact f_identity (by simp [t, zeta9_decomp])

theorem dist_udMap_01_10 : dist (udMap (0, 1)) (udMap (1, 0)) = 1 := by
  suffices (-√(f (2 * cos (4 * π / 9))) - √(f (2 * cos (8 * π / 9))) * cos (2 * π / 9)) ^ 2 +
      (√(f (2 * cos (8 * π / 9))) * sin (2 * π / 9)) ^ 2 = 1 by
    simp [*, udMap, dist_toLp_toLp_eq_one_iff]
  suffices 1 - √(f (2 * cos (4 * π / 9))) ^ 2 - √(f (2 * cos (8 * π / 9))) ^ 2 =
      2 * cos (2 * π / 9) * √(f (2 * cos (4 * π / 9))) * √(f (2 * cos (8 * π / 9))) by
    grind [cos_sq_add_sin_sq]
  obtain ⟨lb4, ub4⟩ := f4_bound
  obtain ⟨lb8, ub8⟩ := f8_bound
  iterate 2 rw [sq_sqrt (by positivity)]
  rw [← sq_eq_sq₀ (by linarith) (by positivity [two_mul_cos2p9_bound.1])]
  iterate 2 rw [mul_pow, sq_sqrt (by positivity)]
  set t := 2 * cos (4 * π / 9)
  have et₁ : (2 * cos (2 * π / 9)) ^ 2 = t + 2 := by
    grind [cos_two_mul, show 4 * π / 9 = 2 * (2 * π / 9) by ring]
  have et₂ : 2 * cos (8 * π / 9) = t ^ 2 - 2 := by
    grind [cos_two_mul, show 8 * π / 9 = 2 * (4 * π / 9) by ring]
  rw [et₁, et₂]
  exact f_identity (by simp [t, zeta9_decomp])

theorem dist_udMap_02_11 : dist (udMap (0, 2)) (udMap (1, 1)) = 1 := by
  suffices (-√(f (2 * cos (2 * π / 9))) + √(f (2 * cos (4 * π / 9))) * cos (2 * π / 9 * 4)) ^ 2 +
      (√(f (2 * cos (4 * π / 9))) * sin (2 * π / 9 * 4)) ^ 2 = 1 by
    simp [*, udMap, dist_toLp_toLp_eq_one_iff]
  suffices 1 - √(f (2 * cos (2 * π / 9))) ^ 2 - √(f (2 * cos (4 * π / 9))) ^ 2 =
      -(2 * cos (8 * π / 9)) * √(f (2 * cos (2 * π / 9))) * √(f (2 * cos (4 * π / 9))) by
    grind [cos_sq_add_sin_sq]
  obtain ⟨lb2, ub2⟩ := f2_bound
  obtain ⟨lb4, ub4⟩ := f4_bound
  iterate 2 rw [sq_sqrt (by positivity)]
  rw [← sq_eq_sq₀ (by linarith) (by positivity [lt_neg.mp two_mul_cos8p9_bound.2])]
  iterate 2 rw [mul_pow, sq_sqrt (by positivity)]
  set t := 2 * cos (2 * π / 9)
  have et₁ : (-(2 * cos (8 * π / 9))) ^ 2 = t + 2 := by
    rw [← mul_neg, ← cos_pi_sub]
    grind [cos_two_mul, mul_div_assoc 2 π 9]
  have et₂ : 2 * cos (4 * π / 9) = t ^ 2 - 2 := by
    grind [cos_two_mul, show 4 * π / 9 = 2 * (2 * π / 9) by ring]
  rw [et₁, et₂]
  exact f_identity (by simp [t, zeta9_decomp])

variable (a : Fin 9) (b : Fin 3)

lemma dist_udMap_zero_pos : dist (udMap (0, b + 1)) (udMap (1, b)) = 1 :=
  match b with | 0 => dist_udMap_01_10 | 1 => dist_udMap_02_11 | 2 => dist_udMap_00_12

lemma dist_udMap_zero_neg : dist (udMap (0, b + 1)) (udMap (-1, b)) = 1 := by
  have e₁ : udMap (0, b + 1) 1 = 0 := by simp [udMap]
  have e₂ : udMap (8, b) 0 = udMap (1, b) 0 := by
    simp_rw [udMap, rotate2D_apply, Matrix.cons_val, zero_mul, sub_zero]
    congr 1
    rw [← cos_two_pi_sub]
    fin_cases b <;> simp only [Fin.reducePow, Fin.reduceMul, Fin.coe_ofNat_eq_mod] <;> grind
  have e₃ : udMap (8, b) 1 = -udMap (1, b) 1 := by
    simp_rw [udMap, rotate2D_apply, Matrix.cons_val, zero_mul, add_zero, ← mul_neg]
    congr 1
    rw [← sin_two_pi_sub]
    fin_cases b <;> simp only [Fin.reducePow, Fin.reduceMul, Fin.coe_ofNat_eq_mod] <;> grind
  have src := dist_udMap_zero_pos b
  rw [(udMap (0, _)).eq_toLp_two, (udMap (_, b)).eq_toLp_two, dist_toLp_toLp_eq_one_iff] at src ⊢
  grind

lemma dist_udMap_pos : dist (udMap (a, b + 1)) (udMap (4 * a + 1, b)) = 1 := by
  convert (rotate2D (2 * π / 9 * (a * 4 ^ (b + 1).val : Fin 9))).dist_map
      (udMap (0, b + 1)) (udMap (1, b)) ▸ dist_udMap_zero_pos b
  · simp [udMap]
  · rw [udMap, udMap, ← Function.comp_apply (f := rotate2D _) (g := rotate2D _),
      ← LinearIsometry.coe_comp, rotate2D_comp, ← mul_add, show (9 : ℝ) = (9 : ℕ) by rfl,
      rotate2D_fin_add]
    congr; decide +revert

lemma dist_udMap_neg : dist (udMap (a, b + 1)) (udMap (4 * a - 1, b)) = 1 := by
  convert (rotate2D (2 * π / 9 * (a * 4 ^ (b + 1).val : Fin 9))).dist_map
      (udMap (0, b + 1)) (udMap (-1, b)) ▸ dist_udMap_zero_neg b
  · simp [udMap]
  · rw [udMap, udMap, ← Function.comp_apply (f := rotate2D _) (g := rotate2D _),
      ← LinearIsometry.coe_comp, rotate2D_comp, ← mul_add, show (9 : ℝ) = (9 : ℕ) by rfl,
      rotate2D_fin_add]
    congr; decide +revert

end UnitDistance

/-- A unit-distance embedding of the Holt graph. -/
def unitDistEmbedding : holtGraph.UnitDistEmbedding E2 where
  p := ⟨_, injective_udMap⟩
  unit_dist := by
    intro (a₁, b₁) (a₂, b₂) adj
    simp only [holtGraph_adj, Function.Embedding.coeFn_mk] at adj ⊢
    obtain ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ := adj
    · exact dist_udMap_pos ..
    · exact dist_udMap_neg ..
    · rw [dist_comm]; exact dist_udMap_pos ..
    · rw [dist_comm]; exact dist_udMap_neg ..

end SimpleGraph.Holt
