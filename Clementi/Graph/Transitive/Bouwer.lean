/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Common.Fin
public import Clementi.Graph.Transitive.Defs

/-!
# Bouwer's half-transitive graphs

A half-transitive graph is a vertex- and edge-transitive but not symmetric graph.
The first examples were given in

Izak Z. Bouwer, "Vertex and Edge Transitive, but not 1-Transitive, Graphs",
_Canadian Mathematical Bulletin_ **13** (2), pp. 231–237, 1970.
doi:[10.4153/CMB-1970-047-8](https://doi.org/10.4153/CMB-1970-047-8)

Bouwer only proved that `bouwerGraph k 6 9` is half-transitive for `k ≠ 0`.
Much later it was proved that almost all instances of `bouwerGraph` are half-transitive:

Marston Conder and Arjana Žitnik,
"Half-arc-transitive graphs of arbitrary even valency greater than 2",
_European Journal of Combinatorics_ **54**, pp. 177–186, 2016.
doi:[10.1016/j.ejc.2015.12.011](https://doi.org/10.1016/j.ejc.2015.12.011)
-/

public section

namespace SimpleGraph

open Fin Finset

/-- The `2(k+1)`-regular Bouwer graph `B(k+1,m,n)` on `m * n ^ k` vertices. -/
def bouwerGraph (k m n : ℕ) [m.AtLeastTwo] [NeZero n] : SimpleGraph (Fin m × (Fin k → Fin n)) where
  Adj | (a, v), (b, w) =>
        a + 1 = b ∧ (v = w ∨ ∃ c, v + Pi.single c (2 ^ a.val) = w) ∨
        b + 1 = a ∧ (w = v ∨ ∃ c, w + Pi.single c (2 ^ b.val) = v)
  symm.symm := by tauto
  loopless.irrefl := by simp [‹m.AtLeastTwo›.ne_one]

variable {k m n : ℕ} [m.AtLeastTwo] [NeZero n] (hmn : (2 : Fin n) ^ m = 1)

@[simp] lemma bouwerGraph_adj {a b : Fin m} {v w : Fin k → Fin n} :
    (bouwerGraph k m n).Adj (a, v) (b, w) ↔
    a + 1 = b ∧ (v = w ∨ ∃ c, v + Pi.single c (2 ^ a.val) = w) ∨
    b + 1 = a ∧ (w = v ∨ ∃ c, w + Pi.single c (2 ^ b.val) = v) := Iff.rfl

instance : DecidableRel (bouwerGraph k m n).Adj := fun x y ↦ by
  rw [bouwerGraph_adj]; infer_instance

/-- A combination of the commuting automorphisms `S_k` in Bouwer. -/
def bouwerS (s : Fin k → Fin n) : bouwerGraph k m n ≃g bouwerGraph k m n where
  toFun | (a, v) => (a, v + s)
  invFun | (a, v) => (a, v - s)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by grind [bouwerGraph_adj]

@[simp] lemma bouwerS_apply {a : Fin m} {v s : Fin k → Fin n} : bouwerS s (a, v) = (a, v + s) := by
  simp [bouwerS]

section Tau

include hmn

omit [m.AtLeastTwo] in
lemma bouwerGraph_mul_right_inj (i : Fin m) {v w : Fin n} :
    2 ^ i.val * v = 2 ^ i.val * w ↔ v = w where
  mp h := by simpa [← mul_assoc, ← pow_add, hmn] using congr(2 ^ (m - i.val) * $h)
  mpr := by lia

omit [m.AtLeastTwo] in
lemma bouwerGraph_pow_add (i j : Fin m) :
    (2 : Fin n) ^ (i + j).val = 2 ^ i.val * 2 ^ j.val := by
  rw [← pow_add, ← (i.val + j.val).mod_add_div m, pow_add, pow_mul, hmn, one_pow, mul_one,
    Fin.val_add]

lemma bouwerTau_aux {a b i : Fin m} {v w : Fin k → Fin n} :
    a + i + 1 = b + i ∧ ((2 ^ i.val * v ·) = (2 ^ i.val * w ·) ∨
      ∃ c, (2 ^ i.val * v ·) + Pi.single c (2 ^ (a + i).val) = (2 ^ i.val * w ·)) ↔
    a + 1 = b ∧ (v = w ∨ ∃ i, v + Pi.single i (2 ^ a.val) = w) := by
  rw [add_right_comm, add_right_cancel_iff]
  congr! 2
  · simp [funext_iff, bouwerGraph_mul_right_inj hmn]
  · congr! 2 with c
    simp only [funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs with h
    · rw [bouwerGraph_pow_add hmn, mul_comm _ (_ ^ _), ← mul_add, bouwerGraph_mul_right_inj hmn]
    · simp [bouwerGraph_mul_right_inj hmn]

/-- The automorphism `τ` in Conder/Žitnik. -/
def bouwerTau (i : Fin m) : bouwerGraph k m n ≃g bouwerGraph k m n where
  toFun | (a, v) => (a + i, (2 ^ i.val * v ·))
  invFun | (a, v) => (a - i, (2 ^ (m - i.val) * v ·))
  left_inv _ := by simp [← mul_assoc, ← pow_add, hmn]
  right_inv _ := by simp [← mul_assoc, ← pow_add, hmn]
  map_rel_iff' := by simp [bouwerTau_aux hmn]

@[simp] lemma bouwerTau_apply {i a : Fin m} {v : Fin k → Fin n} :
    bouwerTau hmn i (a, v) = (a + i, (2 ^ i.val * v ·)) := by simp [bouwerTau]

theorem isVertexTransitive_bouwerGraph : (bouwerGraph k m n).IsVertexTransitive :=
  .of_exists_iso_apply (0, 0) fun (a, v) ↦
    ⟨(bouwerTau hmn a).trans (bouwerS v), by simp [Pi.zero_def]⟩

open Function

lemma bouwerPsi_aux {a b : Fin m} {v w : Fin k → Fin n} {i : Fin k} :
    a + 1 = b ∧ (update v i (2 ^ a.val - 1 - ∑ j, v j) = update w i (2 ^ b.val - 1 - ∑ j, w j) ∨
    ∃ c, update v i (2 ^ a.val - 1 - ∑ j, v j) + Pi.single c (2 ^ a.val) =
      update w i (2 ^ b.val - 1 - ∑ j, w j)) ↔
    a + 1 = b ∧ (v = w ∨ ∃ c, v + Pi.single c (2 ^ a.val) = w) := by
  sorry

/-- The automorphism `ψ` in Conder/Žitnik. -/
def bouwerPsi (i : Fin k) : bouwerGraph k m n ≃g bouwerGraph k m n where
  toFun | (a, v) => (a, update v i (2 ^ a.val - 1 - ∑ j, v j))
  invFun | (a, v) => (a, update v i (2 ^ a.val - 1 - ∑ j, v j))
  left_inv _ := by simp [sum_update_of_mem]
  right_inv _ := by simp [sum_update_of_mem]
  map_rel_iff' := by simp [bouwerPsi_aux hmn]

@[simp] lemma bouwerPsi_apply {a : Fin m} {v : Fin k → Fin n} {i : Fin k} :
    bouwerPsi hmn i (a, v) = (a, update v i (2 ^ a.val - 1 - ∑ j, v j)) := by simp [bouwerPsi]

theorem isEdgeTransitive_bouwerGraph : (bouwerGraph k m n).IsEdgeTransitive := by
  apply (isVertexTransitive_bouwerGraph hmn).isEdgeTransitive_of_exists_iso_map (0, 0) (1, 0)
  intro (a, v) adj
  sorry

end Tau

end SimpleGraph
