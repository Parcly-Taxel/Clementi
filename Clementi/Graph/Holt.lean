/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Common.Fin
public import Clementi.Graph.Transitive

/-!
# The Holt graph

Derek F. Holt, "A graph which is edge transitive but not arc transitive",
_Journal of Graph Theory_ **5** (2), pp. 201–204, 1981.
doi:[10.1002/jgt.3190050210](https://doi.org/10.1002/jgt.3190050210)
-/

public section

namespace SimpleGraph

open Fin Finset

/-- The Holt graph on 27 vertices. -/
def holtGraph : SimpleGraph (Fin 9 × Fin 3) where
  Adj | (a₁, b₁), (a₂, b₂) =>
        (4 * a₁ + 1 = a₂ ∨ 4 * a₁ - 1 = a₂) ∧ b₁ = b₂ + 1 ∨
        (4 * a₂ + 1 = a₁ ∨ 4 * a₂ - 1 = a₁) ∧ b₂ = b₁ + 1
  symm.symm := by tauto

@[simp] lemma holtGraph_adj {a₁ a₂ : Fin 9} {b₁ b₂ : Fin 3} :
    (holtGraph).Adj (a₁, b₁) (a₂, b₂) ↔
    (4 * a₁ + 1 = a₂ ∨ 4 * a₁ - 1 = a₂) ∧ b₁ = b₂ + 1 ∨
    (4 * a₂ + 1 = a₁ ∨ 4 * a₂ - 1 = a₁) ∧ b₂ = b₁ + 1 := Iff.rfl

instance : DecidableRel holtGraph.Adj := fun _ _ ↦ by rw [holtGraph_adj]; infer_instance

/-- A set of automorphisms that suffices to show `holtGraph` is vertex-transitive. -/
@[expose, simps]
def holtVertexIso (i : Fin 9) (j : Fin 3) : holtGraph ≃g holtGraph where
  toFun | (a, b) => (a + i * 7 ^ b.val, b + j)
  invFun | (a, b) => (a - i * 7 ^ (b - j).val, b - j)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.coe_fn_mk, holtGraph_adj]
    iterate 2 rw [add_right_comm, add_right_cancel_iff]
    have l (a : Fin 9) (b : Fin 3) : 4 * (a + i * 7 ^ (b + 1).val) = 4 * a + i * 7 ^ b.val := by
      rw [mul_add, mul_left_comm]
      fin_cases b <;> simp
    congr! 1
    all_goals rw [and_congr_left_iff]; rintro rfl; rw [l]; lia

/-- A "reflecting" automorphism of `holtGraph`. It turns out that this and `holtVertexIso`
generate all automorphisms of `holtGraph`. -/
@[expose, simps]
def holtReflectIso : holtGraph ≃g holtGraph where
  toFun | (a, b) => (-a, b)
  invFun | (a, b) => (-a, b)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by lia [Equiv.coe_fn_mk, holtGraph_adj]

theorem isVertexTransitive_holtGraph : holtGraph.IsVertexTransitive := by
  suffices ∀ v, ∃ f : holtGraph ≃g holtGraph, f (0, 0) = v by
    rw [isVertexTransitive_iff]
    intro v w
    obtain ⟨f, fv⟩ := this v
    obtain ⟨g, gw⟩ := this w
    exact ⟨f.symm.trans g, by simp [← fv, gw]⟩
  exact fun v ↦ ⟨holtVertexIso v.1 v.2, by simp⟩

theorem isEdgeTransitive_holtGraph : holtGraph.IsEdgeTransitive := by
  suffices ∀ v, holtGraph.Adj (0, 0) v → ∃ f : holtGraph ≃g holtGraph,
      s((0, 0), (1, 2)).map f = s((0, 0), v) by
    rw [isEdgeTransitive_iff]
    rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ me₁ me₂
    have vt := isVertexTransitive_holtGraph.exists_iso
    obtain ⟨f₁, fv₁⟩ := vt v₁ (0, 0)
    obtain ⟨f₂, fv₂⟩ := vt v₂ (0, 0)
    obtain ⟨g₁, ge₁⟩ := this _ (fv₁ ▸ f₁.map_adj_iff.mpr me₁)
    obtain ⟨g₂, ge₂⟩ := this _ (fv₂ ▸ f₂.map_adj_iff.mpr me₂)
    conv_rhs at ge₁ => rw [← fv₁, ← Sym2.map_mk]
    conv_rhs at ge₂ => rw [← fv₂, ← Sym2.map_mk]
    refine ⟨f₁.trans g₁.symm |>.trans g₂ |>.trans f₂.symm, ?_⟩
    apply_fun (·.map g₁.symm) at ge₁
    simp_rw [Sym2.map_map, RelIso.symm_comp_self, Sym2.map_id, id_eq] at ge₁
    rw [ge₁, Sym2.map_map] at ge₂
    apply_fun (·.map f₂.symm) at ge₂
    simp_rw [Sym2.map_map, RelIso.symm_comp_self, Sym2.map_id, id_eq] at ge₂
    exact ge₂
  intro (a, b) adj
  obtain ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ :
      b = 2 ∧ (a = 1 ∨ a = 8) ∨ b = 1 ∧ (a = 2 ∨ a = 7) := by decide +revert
  · exact ⟨Iso.refl, by simp⟩
  · exact ⟨holtReflectIso, by simp [show (-1 : Fin 9) = 8 by lia]⟩
  · exact ⟨holtVertexIso 2 1, by simp⟩
  · exact ⟨(holtVertexIso 2 1).trans holtReflectIso, by
      simp [show (-2 : Fin 9) = 7 ∧ (-8 : Fin 9) + -1 = 0 by lia]⟩

end SimpleGraph
