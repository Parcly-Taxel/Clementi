/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Basic geometry needed for validating unit-distance graphs -/

public section

open Real

/-- If the sines and cosines of two angles in `[0, 2π)` agree, they are equal. -/
lemma Real.cos_sin_mem_Ico_inj {θ ψ : ℝ} (hc : cos θ = cos ψ) (hs : sin θ = sin ψ)
    (mθ : θ ∈ Set.Ico 0 (2 * π)) (mψ : ψ ∈ Set.Ico 0 (2 * π)) : θ = ψ := by
  replace hc : cos (π - θ) = cos (π - ψ) := by simpa using hc
  replace hs : sin (π - θ) = sin (π - ψ) := by simpa using hs
  replace mθ : π - θ ∈ Set.Ioc (-π) π := by grind
  replace mψ : π - ψ ∈ Set.Ioc (-π) π := by grind
  have key := Angle.cos_sin_inj hc hs
  rwa [← Angle.toReal_inj, Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr mθ,
    Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr mψ, sub_right_inj] at key

namespace EuclideanSpace

lemma eq_toLp_two {𝕜 : Type*} {v : EuclideanSpace 𝕜 (Fin 2)} : v = !₂[v 0, v 1] := by
  ext i; fin_cases i <;> rfl

lemma dist_toLp_toLp_eq_one_iff {x₀ y₀ x₁ y₁ : ℝ} :
    dist !₂[x₀, y₀] !₂[x₁, y₁] = 1 ↔ (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 = 1 := by
  simp [dist_eq_norm_sub, PiLp.norm_eq_of_L2]

/-- Notation for the Euclidean plane. -/
notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Rotate points in the Euclidean plane by `θ` about the origin. -/
noncomputable def rotate2D (θ : ℝ) : E2 →ₗᵢ[ℝ] E2 :=
  .mk !![cos θ, -sin θ; sin θ, cos θ].toEuclideanLin fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), v.eq_toLp_two]
    suffices (v 0 * cos θ + -(v 1 * sin θ)) ^ 2 + (v 0 * sin θ + v 1 * cos θ) ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 by simpa [real_norm_sq_eq]
    grind [sin_sq_add_cos_sq]

@[simp] lemma rotate2D_apply {θ : ℝ} {x y : ℝ} :
    rotate2D θ !₂[x, y] = !₂[x * cos θ - y * sin θ, x * sin θ + y * cos θ] := by
  ext i; fin_cases i <;> simp [rotate2D, sub_eq_add_neg]

@[simp] lemma rotate2D_zero : rotate2D 0 = LinearIsometry.id := by
  ext v; rw [v.eq_toLp_two]; simp

@[simp] lemma rotate2D_pi {v : E2} : rotate2D π v = -v := by
  rw [v.eq_toLp_two]
  ext i; fin_cases i <;> simp

@[simp] lemma rotate2D_two_pi : rotate2D (2 * π) = LinearIsometry.id := by
  ext v; rw [v.eq_toLp_two]; simp

@[simp] lemma rotate2D_comp {θ ψ : ℝ} : (rotate2D θ).comp (rotate2D ψ) = rotate2D (θ + ψ) := by
  ext v i
  rw [v.eq_toLp_two, LinearIsometry.coe_comp]
  grind [rotate2D_apply, sin_add, cos_add]

lemma periodic_rotate2D : rotate2D.Periodic (2 * π) := by simp [← rotate2D_comp]

lemma rotate2D_fin_add {n : ℕ} {i j : Fin n} :
    rotate2D (2 * π / n * (i + j)) = rotate2D (2 * π / n * (i + j).val) := by
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub h, mul_sub, Nat.cast_add, div_mul_cancel₀ _ (mod_cast (by lia)),
      periodic_rotate2D.sub_eq]
  · simp

end EuclideanSpace
