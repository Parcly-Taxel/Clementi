/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Defs

/-! # Arcs and `k`-arc-transitivity -/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

namespace Walk

variable {u v : V} {p : G.Walk u v}

/-- A walk is a `k`-arc if it has length `k` and does not immediately backtrack.
Unlike a path, vertices and edges may be repeated. -/
structure IsArc (p : G.Walk u v) (k : ℕ) : Prop where
  /-- The walk has length `k` -/
  length : p.length = k
  /-- Adjacent edges in the walk are different -/
  isChain_ne : p.edges.IsChain (· ≠ ·)

lemma isArc_def : p.IsArc k ↔ p.length = k ∧ p.edges.IsChain (· ≠ ·) where
  mp h := ⟨h.length, h.isChain_ne⟩
  mpr h := ⟨h.1, h.2⟩

@[simp] lemma isArc_copy_iff {u' v' : V} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsArc k ↔ p.IsArc k := by simp [isArc_def]

lemma IsArc.congr (hp : p.IsArc k) (f : G ≃g H) : (p.map f.toHom).IsArc k where
  length := by simp [hp.length]
  isChain_ne := by
    rw [edges_map]
    refine List.isChain_map_of_isChain _ (fun e₁ e₂ hn ↦ ?_) hp.isChain_ne
    contrapose hn
    simpa [Sym2.map_map] using congr($(hn).map f.symm)

@[simp, grind =] lemma isArc_zero_iff_nil : p.IsArc 0 ↔ p.Nil := by
  grind [isArc_def, ← edges_eq_nil]

lemma isArc_one_iff_support_eq : p.IsArc 1 ↔ p.support = [u, v] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · suffices p = (adj_of_length_eq_one h.length).toWalk by simp [this]
    exact eq_of_length_le_one h.length.le le_rfl
  · grind [length_support]
  · simp [edges_eq_zipWith_support, h]

lemma isArc_two_iff : p.IsArc 2 ↔ u ≠ v ∧ ∃ o, p.support = [u, o, v] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have : p.support.length = 3 := by simpa using h.length
    rw [List.length_eq_three] at this
    obtain ⟨a, o, c, sp⟩ := this
    obtain rfl : u = a := by grind [p.head_support]
    obtain rfl : v = c := by grind [p.getLast_support]
    have ed : p.edges = [s(u, o), s(o, v)] := by simp [edges_eq_zipWith_support, sp]
    grind [h.isChain_ne]
  · grind [length_support]
  · grind [edges_eq_zipWith_support, List.zipWith_cons_cons, List.zipWith_nil_right]

lemma isArc_three_iff : p.IsArc 3 ↔ ∃ o₁ ≠ v, ∃ o₂ ≠ u, p.support = [u, o₁, o₂, v] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have : p.support.length = 4 := by simpa using h.length
    rw [List.length_eq_four] at this
    obtain ⟨a, o₁, o₂, d, sp⟩ := this
    obtain rfl : u = a := by grind [p.head_support]
    obtain rfl : v = d := by grind [p.getLast_support]
    have ed : p.edges = [s(u, o₁), s(o₁, o₂), s(o₂, v)] := by simp [edges_eq_zipWith_support, sp]
    grind [h.isChain_ne]
  · grind [length_support]
  · grind [edges_eq_zipWith_support, List.zipWith_cons_cons, List.zipWith_nil_right]

lemma IsArc.take (hp : p.IsArc k) (i : ℕ) : (p.take i).IsArc (min i k) where
  length := by simp [hp.length]
  isChain_ne := by simpa [edges_take] using hp.isChain_ne.take i

lemma IsArc.dropLast (hp : p.IsArc k) : p.dropLast.IsArc (k - 1) := by
  grind [dropLast, hp.take (p.length - 1), hp.length]

lemma IsArc.drop (hp : p.IsArc k) (i : ℕ) : (p.drop i).IsArc (k - i) where
  length := by simp [hp.length]
  isChain_ne := by simpa [edges_drop] using hp.isChain_ne.drop i

lemma IsArc.tail (hp : p.IsArc k) : p.tail.IsArc (k - 1) := hp.drop 1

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

lemma IsTrail.isArc (hp : p.IsTrail) : p.IsArc p.length where
  length := rfl
  isChain_ne := hp.edges_nodup.isChain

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
  exact ⟨(f.symm.trans g).trans f, by simpa using congr($(hg).map f)⟩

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
    grind [Walk.isArc_one_iff_support_eq]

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

variable (V) in
protected lemma IsArcTransitive.bot : (⊥ : SimpleGraph V).IsArcTransitive k := by
  intro _ _ _ _ p₁ p₂ hp₁ hp₂
  obtain rfl : k = 0 := by simpa [hp₁.length] using p₁.nil_of_bot.length_eq_zero
  have at0 := IsVertexTransitive.bot V
  rw [← isArcTransitive_zero_iff] at at0
  exact at0 _ _ hp₁ hp₂

variable (V) in
lemma IsArcTransitive.top_two : (⊤ : SimpleGraph V).IsArcTransitive 2 := by
  intro u₁ v₁ u₂ v₂ p₁ p₂ hp₁ hp₂
  rw [Walk.isArc_two_iff] at hp₁ hp₂
  obtain ⟨n₁, o₁, sp₁⟩ := hp₁
  obtain ⟨n₂, o₂, sp₂⟩ := hp₂
  simp only [sp₁, sp₂, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  obtain ⟨f, fu, fv⟩ : ∃ f : ⊤ ≃g ⊤, f u₁ = u₂ ∧ f v₁ = v₂ := by
    have := (IsSymmetric.top V).exists_iso ⟨⟨u₁, v₁⟩, by simp [n₁]⟩ ⟨⟨u₂, v₂⟩, by simp [n₂]⟩
    simpa
  classical refine ⟨⟨f.toEquiv.trans (Equiv.swap (f o₁) o₂), by simp⟩, ?_⟩
  have n₁' : u₁ ≠ o₁ ∧ o₁ ≠ v₁ := by grind [p₁.isChain_adj_support]
  have n₂' : u₂ ≠ o₂ ∧ o₂ ≠ v₂ := by grind [p₂.isChain_adj_support]
  simp only [RelIso.coe_fn_mk, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  grind [f.eq_iff_eq]

lemma IsArcTransitive.not_top_three (cV : 4 ≤ ENat.card V) :
    ¬(⊤ : SimpleGraph V).IsArcTransitive 3 := fun con ↦ by
  rw [← Set.encard_univ] at cV
  obtain ⟨s, -, hs⟩ := Set.exists_subset_encard_eq cV
  rw [Set.encard_eq_four] at hs
  obtain ⟨a, b, c, d, nab, nac, nad, nbc, nbd, ncd, rfl⟩ := hs
  let p₁ : (⊤ : SimpleGraph V).Walk a a := .ofSupport [a, b, c, a] (by simp) (by grind [top_adj])
  let p₂ : (⊤ : SimpleGraph V).Walk a d := .ofSupport [a, b, c, d] (by simp) (by grind [top_adj])
  have hp₁ : p₁.IsArc 3 := ⟨by simp [p₁], by
    suffices ((a = b → b ≠ c) ∧ a ≠ c) ∧ (b = c → c ≠ a) ∧ b ≠ a by simpa [p₁]
    tauto⟩
  have hp₂ : p₂.IsArc 3 := ⟨by simp [p₂], by
    suffices ((a = b → b ≠ c) ∧ a ≠ c) ∧ (b = c → c ≠ d) ∧ b ≠ d by simpa [p₂]
    tauto⟩
  obtain ⟨f, fa, -, -, fd⟩ : ∃ f : ⊤ ≃g ⊤, f a = a ∧ f b = b ∧ f c = c ∧ f a = d := by
    simpa [p₁, p₂] using con _ _ hp₁ hp₂
  exact nad (fa ▸ fd)

theorem IsArcTransitive.of_exists_iso_map {u v : V} (p₀ : G.Walk u v)
    (h : ∀ {u' v'}, ∀ p : G.Walk u' v', p.IsArc k → ∃ f : G ≃g G, p₀.support.map f = p.support) :
    G.IsArcTransitive k := fun p₁ p₂ hp₁ hp₂ ↦ by
  obtain ⟨f, f0⟩ := h _ hp₁
  obtain ⟨g, g0⟩ := h _ hp₂
  exact ⟨f.symm.trans g, by simp [← f0, Function.comp_assoc, g0]⟩

end SimpleGraph
