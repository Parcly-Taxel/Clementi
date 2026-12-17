/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Arcs and `k`-arc-transitivity -/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

namespace Walk

variable {u v : V} {p : G.Walk u v}

/-- A walk is a `k`-arc if it has length `k` and does not immediately backtrack
(adjacent edges are different, but the arc as a whole can repeat edges). -/
structure IsArc (p : G.Walk u v) (k : ℕ) : Prop where
  /-- The walk has length `k` -/
  length : p.length = k
  /-- Adjacent edges in the walk are different -/
  isChain_ne : p.edges.IsChain (· ≠ ·)

lemma isArc_def : p.IsArc k ↔ p.length = k ∧ p.edges.IsChain (· ≠ ·) where
  mp h := ⟨h.length, h.isChain_ne⟩
  mpr h := ⟨h.1, h.2⟩

lemma IsArc.congr (hp : p.IsArc k) (f : G ≃g H) : (p.map f.toHom).IsArc k where
  length := by simp [hp.length]
  isChain_ne := by
    rw [edges_map]
    refine List.isChain_map_of_isChain _ (fun e₁ e₂ hn ↦ ?_) hp.isChain_ne
    contrapose hn
    simpa [Sym2.map_map] using congr(($hn).map f.symm)

@[simp, grind =] lemma isArc_zero_iff_nil : p.IsArc 0 ↔ p.Nil := by
  grind [isArc_def, ← edges_eq_nil]

@[simp, grind =] lemma isArc_one_iff_support_eq : p.IsArc 1 ↔ p.support = [u, v] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · suffices p = (adj_of_length_eq_one h.length).toWalk by simp [this]
    exact eq_of_length_le_one h.length.le le_rfl
  · grind [length_support]
  · simp [edges_eq_zipWith_support, h]

lemma IsArc.take (hp : p.IsArc k) (i : ℕ) : (p.take i).IsArc (min i k) where
  length := by simp [hp.length]
  isChain_ne := by simpa [edges_take] using hp.isChain_ne.take i

lemma IsArc.drop (hp : p.IsArc k) (i : ℕ) : (p.drop i).IsArc (k - i) where
  length := by simp [hp.length]
  isChain_ne := by simpa [edges_drop] using hp.isChain_ne.drop i

lemma IsArc.cons (hp : p.IsArc k) {t : V} (adj : G.Adj t u) (ntu : s(t, u) ∉ p.edges.head?) :
    (p.cons adj).IsArc (k + 1) where
  length := by simp [hp.length]
  isChain_ne := by grind [edges_cons, List.isChain_cons, hp.isChain_ne]

lemma IsArc.concat (hp : p.IsArc k) {w : V} (adj : G.Adj v w) (nvw : s(v, w) ∉ p.edges.getLast?) :
    (p.concat adj).IsArc (k + 1) where
  length := by simp [hp.length]
  isChain_ne := by grind [edges_concat, List.isChain_append, hp.isChain_ne]

lemma IsArc.exists_adj_cons (hp : p.IsArc k) (nt : (G.neighborSet u).Nontrivial) :
    ∃ t, ∃ (adj : G.Adj t u), (p.cons adj).IsArc (k + 1) := by
  obtain ⟨t₁, mt₁, t₂, mt₂, hn⟩ := nt
  by_contra! con
  grind [Option.mem_def, con _ mt₁.symm, con _ mt₂.symm, IsArc.cons]

lemma IsArc.exists_adj_concat (hp : p.IsArc k) (nt : (G.neighborSet v).Nontrivial) :
    ∃ w, ∃ (adj : G.Adj v w), (p.concat adj).IsArc (k + 1) := by
  obtain ⟨w₁, mw₁, w₂, mw₂, hn⟩ := nt
  by_contra! con
  grind [con _ mw₁, con _ mw₂, IsArc.concat]

end Walk

/-- A graph is `k`-arc-transitive if every two `k`-arcs are related by an automorphism. -/
def IsArcTransitive (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {u₁ v₁ u₂ v₂} (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂),
    p₁.IsArc k → p₂.IsArc k → ∃ f : G ≃g G, p₁.support.map f = p₂.support

lemma isArcTransitive_iff :
    G.IsArcTransitive k ↔ ∀ {u₁ v₁ u₂ v₂} (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂),
      p₁.IsArc k → p₂.IsArc k → ∃ f : G ≃g G, p₁.support.map f = p₂.support := .rfl

alias ⟨IsArcTransitive.exists_iso, _⟩ := isArcTransitive_iff

protected lemma IsArcTransitive.congr (arct : G.IsArcTransitive k) (f : G ≃g H) :
    H.IsArcTransitive k := fun {u₁ v₁ u₂ v₂} p₁ p₂ hp₁ hp₂ ↦ by
  obtain ⟨g, hg⟩ := arct _ _ (hp₁.congr f.symm) (hp₂.congr f.symm)
  exact ⟨(f.symm.trans g).trans f, by simpa using congr(($hg).map f)⟩

@[simp] lemma isArcTransitive_zero_iff : G.IsArcTransitive 0 ↔ G.IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  refine ⟨fun arct v w ↦ ?_, fun vt {u₁ v₁ u₂ v₂} p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := arct (.nil' v) (.nil' w) (by simp) (by simp)
    exact ⟨f, by simpa using hf⟩
  · obtain ⟨f, hf⟩ := vt u₁ u₂
    grind [Walk.nil_iff_support_eq]

@[simp] lemma isArcTransitive_one_iff : G.IsArcTransitive 1 ↔ G.IsSymmetric := by
  rw [isSymmetric_iff]
  refine ⟨fun arct ⟨⟨u₁, v₁⟩, a₁⟩ ⟨⟨u₂, v₂⟩, a₂⟩ ↦ ?_, fun sym {u₁ v₁ u₂ v₂} p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := arct a₁.toWalk a₂.toWalk ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
    exact ⟨f, by simpa using hf⟩
  · obtain ⟨f, hf⟩ := sym ⟨⟨u₁, v₁⟩, Walk.adj_of_length_eq_one hp₁.length⟩
      ⟨⟨u₂, v₂⟩, Walk.adj_of_length_eq_one hp₂.length⟩
    simp only [Hom.mapDart_apply, RelHom.coeFn_mk, RelIso.coe_fn_toEquiv] at hf
    grind

lemma IsArcTransitive.pred
    (arct : G.IsArcTransitive (k + 1)) (nt : ∀ v, (G.neighborSet v).Nontrivial) :
    G.IsArcTransitive k := fun {u₁ v₁ u₂ v₂} p₁ p₂ hp₁ hp₂ ↦ by
  obtain ⟨t₁, at₁, nt₁⟩ := hp₁.exists_adj_cons (nt u₁)
  obtain ⟨t₂, at₂, nt₂⟩ := hp₂.exists_adj_cons (nt u₂)
  obtain ⟨f, hf⟩ := arct _ _ nt₁ nt₂
  simp only [Walk.support_cons, List.map_cons, List.cons.injEq] at hf
  exact ⟨f, hf.2⟩

lemma IsArcTransitive.anti
    (arct : G.IsArcTransitive k) (nt : ∀ v, (G.neighborSet v).Nontrivial) {j : ℕ} (hj : j ≤ k) :
    G.IsArcTransitive j := by
  induction k, hj using Nat.le_induction with
  | base => exact arct
  | succ k _ ih => exact ih (arct.pred nt)

end SimpleGraph
