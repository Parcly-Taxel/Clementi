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
-/

public section

namespace SimpleGraph

open Fin Finset

/-- The `2(k+1)`-regular Bouwer graph `B(k+1,m,n)` on `m * n ^ k` vertices. -/
def bouwerGraph (k m n : ℕ) [m.AtLeastTwo] [NeZero n] : SimpleGraph (Fin m × (Fin k → Fin n)) where
  Adj | (a, v), (b, w) =>
        a + 1 = b ∧ (v = w ∨ ∃ i, v + Pi.single i (2 ^ a.val) = w) ∨
        b + 1 = a ∧ (w = v ∨ ∃ i, w + Pi.single i (2 ^ b.val) = v)
  symm.symm := by tauto
  loopless.irrefl := by simp [‹m.AtLeastTwo›.ne_one]

variable {k m n : ℕ} [m.AtLeastTwo] (hmn : 2 ^ m ≡ 1 [MOD n])

section

variable [NeZero n]

@[simp] lemma bouwerGraph_adj {a b : Fin m} {v w : Fin k → Fin n} :
    (bouwerGraph k m n).Adj (a, v) (b, w) ↔
    a + 1 = b ∧ (v = w ∨ ∃ i, v + Pi.single i (2 ^ a.val) = w) ∨
    b + 1 = a ∧ (w = v ∨ ∃ i, w + Pi.single i (2 ^ b.val) = v) := Iff.rfl

instance : DecidableRel (bouwerGraph k m n).Adj := fun x y ↦ by
  rw [bouwerGraph_adj]; infer_instance

/-- A combination of the commuting automorphisms `S_k` in [bouwer]. -/
def bouwerS (s : Fin k → Fin n) : bouwerGraph k m n ≃g bouwerGraph k m n where
  toFun | (a, v) => (a, v + s)
  invFun | (a, v) => (a, v - s)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := by grind [bouwerGraph_adj]

include hmn in
lemma bouwerTau_reduce {v : Fin k → Fin n} {i : ℕ} : (2 ^ ((m - 1) * i) * 2 ^ i) • v = v := by
  have hm := ‹m.AtLeastTwo›.one_lt
  rw [← pow_add, ← add_one_mul, show m - 1 + 1 = m by lia, pow_mul]
  ext j
  rw [Pi.smul_apply]
  sorry

include hmn in
/-- The automorphism `τ` in [conderžitnik]. -/
def bouwerTau (i : Fin m) : bouwerGraph k m n ≃g bouwerGraph k m n where
  toFun | (a, v) => (a + i, 2 ^ i.val • v)
  invFun | (a, v) => (a - i, 2 ^ ((m - 1) * i.val) • v)
  left_inv _ := by simp [smul_smul, bouwerTau_reduce hmn]
  right_inv _ := by simp [smul_smul, mul_comm (2 ^ i.val), bouwerTau_reduce hmn]
  map_rel_iff' := by
    rintro ⟨a, v⟩ ⟨b, w⟩
    simp only [Equiv.coe_fn_mk, bouwerGraph_adj]
    iterate 2 rw [add_right_comm, add_right_cancel_iff]
    congr! 2
    · sorry
    · sorry

end

end SimpleGraph
