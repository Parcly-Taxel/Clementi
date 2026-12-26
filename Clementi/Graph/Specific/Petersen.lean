/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Specific.I
public import Clementi.Graph.Transitive.Arc
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Clementi.Graph.Colouring.CubicHamiltonian
import Clementi.Graph.Colouring.Propagation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # The Petersen graph and its salient properties -/

public section

namespace SimpleGraph

/-- The *Petersen graph*. -/
abbrev petersenGraph : SimpleGraph (Fin 2 × Fin 5) := iGraph 1 2

theorem isSRGWith_petersenGraph : petersenGraph.IsSRGWith 10 3 0 1 where
  card := by simp
  regular := isRegularOfDegree_iGraph _ (by lia) (by lia)
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

theorem girth_petersenGraph : petersenGraph.girth = 5 := by
  let p : petersenGraph.Walk (0, 0) (0, 0) :=
    .ofSupport [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 0)] (by simp) (by simp)
  have cp : p.IsCycle := ⟨⟨by simp [p], by simp [p]⟩, by simp [p]⟩
  have nac := not_isAcyclic_iff_exists_isCycle.mpr ⟨_, _, cp⟩
  suffices petersenGraph.girth ≠ 3 ∧ petersenGraph.girth ≠ 4 by
    have ub : petersenGraph.girth ≤ 5 := cp.girth_le_length
    lia [petersenGraph.three_le_girth nac]
  rw [← exists_girth_eq_length] at nac
  obtain ⟨v₀, w, cw, hg⟩ := nac
  constructor <;> by_contra eg <;> rw [eg] at hg
  · -- A triangle would mean two adjacent vertices have a common neighbour,
    -- but any two adjacent vertices in the Petersen graph have no common neighbours.
    have sv := w.length_support
    rw [← hg, List.length_eq_four] at sv
    obtain ⟨v₀', v₁, v₂, v₀'', cs⟩ := sv
    have : v₀' = v₀ := by grind [w.head_support]
    have : v₀'' = v₀ := by grind [w.getLast_support]
    subst v₀' v₀''
    obtain ⟨a₀₁, a₁₂, a₂₀⟩ : petersenGraph.Adj v₀ v₁ ∧ petersenGraph.Adj v₁ v₂ ∧
        petersenGraph.Adj v₂ v₀ := by grind [w.isChain_adj_support]
    have key := isSRGWith_petersenGraph.of_adj _ _ a₀₁
    rw [Fintype.card_eq_zero_iff, Set.isEmpty_coe_sort] at key
    grind [petersenGraph.mem_commonNeighbors.mpr ⟨a₂₀.symm, a₁₂⟩]
  · -- A quadrilateral would mean two vertices have two common neighbours,
    -- but any two vertices in the Petersen graph have at most one common neighbour.
    have sv := w.length_support
    simp_rw [← hg, List.length_eq_succ_iff, List.length_eq_zero_iff, existsAndEq, and_true] at sv
    obtain ⟨v₀', v₁, v₂, v₃, v₀'', cs⟩ := sv
    have : v₀' = v₀ := by grind [w.head_support]
    have : v₀'' = v₀ := by grind [w.getLast_support]
    subst v₀' v₀''
    obtain ⟨a₀₁, a₁₂, a₂₃, a₃₀⟩ : petersenGraph.Adj v₀ v₁ ∧ petersenGraph.Adj v₁ v₂ ∧
        petersenGraph.Adj v₂ v₃ ∧ petersenGraph.Adj v₃ v₀ := by grind [w.isChain_adj_support]
    obtain ⟨n₀₂, n₁₃⟩ : v₀ ≠ v₂ ∧ v₁ ≠ v₃ := by grind [cw.support_nodup]
    by_cases a₀₂ : petersenGraph.Adj v₀ v₂
    · have key := isSRGWith_petersenGraph.of_adj _ _ a₀₂
      rw [Fintype.card_eq_zero_iff, Set.isEmpty_coe_sort] at key
      grind [petersenGraph.mem_commonNeighbors.mpr ⟨a₀₁, a₁₂.symm⟩]
    · have key := isSRGWith_petersenGraph.of_not_adj n₀₂ a₀₂
      rw [Set.fintypeCard_eq_ncard] at key
      refine absurd key (ne_of_gt ?_)
      rw [Set.one_lt_ncard_iff]
      exact ⟨_, _, petersenGraph.mem_commonNeighbors.mpr ⟨a₀₁, a₁₂.symm⟩,
        petersenGraph.mem_commonNeighbors.mpr ⟨a₃₀.symm, a₂₃⟩, n₁₃⟩

/-- An explicit 3-colouring of the Petersen graph. -/
def petersenGraph3Col : petersenGraph.Coloring (Fin 3) where
  toFun | (0, 0) | (1, 2) | (1, 3) => 0
        | (0, 1) | (0, 3) | (1, 4) => 1
        | _ => 2
  map_rel' := by decide

theorem chromaticNumber_petersenGraph : petersenGraph.chromaticNumber = 3 := by
  let p : petersenGraph.Walk (0, 0) (0, 0) :=
    .ofSupport [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 0)] (by simp) (by simp)
  have c : petersenGraph.Colorable 3 := ⟨petersenGraph3Col⟩
  exact le_antisymm c.chromaticNumber_le (p.three_le_chromaticNumber_of_odd_loop (by decide))

/--
The Petersen graph's edges cannot be 3-coloured.

Suppose they could. By `Coloring.exists_of_cycleGraph_five_three` we may assume without loss of
generality that `s((0, a), (0, a + 1))` has colour `0,1,2,1,2` for `a = 0,1,2,3,4` respectively.
This forces `s((0, 0), (1, 0)) → 1`, `s((0, 2), (1, 2)) → 0`, `s((0, 3), (1, 3)) → 0` and
`s((1, 0), (1, 3)) → 2`, after which `s((1, 0), (1, 2))` is incident to edges of all three colours
and we have a contradiction.
-/
theorem not_colorable_three_lineGraph_petersenGraph : ¬petersenGraph.lineGraph.Colorable 3 := by
  let pent : cycleGraph 5 →g petersenGraph.lineGraph :=
    ⟨fun i ↦ ⟨s((0, i), (0, i + 1)), by simp⟩, fun {i j} adj ↦ by
      suffices (i ≠ j ∧ (i = j + 1 → i + 1 ≠ j)) ∧ ((i = j ∨ i = j + 1) ∨ i + 1 = j ∨ i = j) by
        simpa [lineGraph_adj_iff_exists]
      lia [cycleGraph_adj]⟩
  rintro ⟨C⟩
  obtain ⟨a, p, C0, C1, C2, C3, C4⟩ := (C.comap pent).exists_of_cycleGraph_five_three
  simp only [RelHom.comp_apply, RelHom.coeFn_mk, pent] at C0 C1 C2 C3 C4
  have C0' : C ⟨s((0, a), (1, a)), by simp⟩ = p 1 := by
    refine C.propagate_unit _ _ fun b nb ↦ ?_
    obtain rfl | rfl : b = p 0 ∨ b = p 2 := by lia [Equiv.apply_eq_iff_eq]
    · exact ⟨_, by simp [lineGraph_adj_iff_exists], C0⟩
    · exact ⟨_, by simp [lineGraph_adj_iff_exists, add_assoc], C4⟩
  have C2' : C ⟨s((0, a + 2), (1, a + 2)), by simp⟩ = p 0 := by
    refine C.propagate_unit _ _ fun b nb ↦ ?_
    obtain rfl | rfl : b = p 1 ∨ b = p 2 := by lia [Equiv.apply_eq_iff_eq]
    · exact ⟨_, by simp [lineGraph_adj_iff_exists, add_assoc], C1⟩
    · exact ⟨_, by simp [lineGraph_adj_iff_exists], C2⟩
  have C3' : C ⟨s((0, a + 3), (1, a + 3)), by simp⟩ = p 0 := by
    refine C.propagate_unit _ _ fun b nb ↦ ?_
    obtain rfl | rfl : b = p 1 ∨ b = p 2 := by lia [Equiv.apply_eq_iff_eq]
    · exact ⟨_, by simp [lineGraph_adj_iff_exists], C3⟩
    · exact ⟨_, by simp [lineGraph_adj_iff_exists, add_assoc], C2⟩
  have C1' : C ⟨s((1, a), (1, a + 3)), by simp [add_assoc]⟩ = p 2 := by
    refine C.propagate_unit _ _ fun b nb ↦ ?_
    obtain rfl | rfl : b = p 0 ∨ b = p 1 := by lia [Equiv.apply_eq_iff_eq]
    · exact ⟨_, by simp [lineGraph_adj_iff_exists], C3'⟩
    · exact ⟨_, by simp [lineGraph_adj_iff_exists], C0'⟩
  refine C.not_forall_exists_adj_apply_eq ⟨s((1, a), (1, a + 2)), by simp⟩ fun b ↦ ?_
  obtain rfl | rfl | rfl : b = p 0 ∨ b = p 1 ∨ b = p 2 := by lia [Equiv.apply_eq_iff_eq]
  · exact ⟨_, by simp [lineGraph_adj_iff_exists], C2'⟩
  · exact ⟨_, by simp [lineGraph_adj_iff_exists], C0'⟩
  · exact ⟨_, by simp [lineGraph_adj_iff_exists], C1'⟩

/-- The pure function underlying `petersenGraph4EdgeCol`. -/
def petersen4ECF : Fin 2 × Fin 5 → Fin 2 × Fin 5 → Fin 4
  | (0, 0), (0, 1) | (0, 1), (0, 0) | (1, 0), (1, 2) | (1, 2), (1, 0) => 0
  | (0, 1), (0, 2) | (0, 2), (0, 1) | (0, 3), (0, 4) | (0, 4), (0, 3)
  | (1, 2), (1, 4) | (1, 4), (1, 2) | (1, 1), (1, 3) | (1, 3), (1, 1) => 1
  | (0, 2), (0, 3) | (0, 3), (0, 2) | (0, 4), (0, 0) | (0, 0), (0, 4)
  | (1, 4), (1, 1) | (1, 1), (1, 4) | (1, 3), (1, 0) | (1, 0), (1, 3) => 2
  | _, _ => 3

/-- An explicit 4-edge-colouring of the Petersen graph. -/
def petersenGraph4EdgeCol : petersenGraph.lineGraph.Coloring (Fin 4) :=
  petersenGraph.lineGraphColoring petersen4ECF (by decide) (by unfold Set.InjOn; decide)

theorem chromaticNumber_lineGraph_petersenGraph : petersenGraph.lineGraph.chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by grind, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨⟨petersenGraph4EdgeCol⟩, not_colorable_three_lineGraph_petersenGraph⟩

theorem not_isHamiltonian_petersenGraph : ¬petersenGraph.IsHamiltonian := fun con ↦
  not_colorable_three_lineGraph_petersenGraph
    (class_1_of_cubic_of_isHamiltonian isSRGWith_petersenGraph.regular con)

/-- A generating set of five involutive automorphisms for the Petersen graph. -/
def petersenSwap (i : Fin 5) : petersenGraph ≃g petersenGraph where
  toEquiv := Equiv.swap (1, i + 1) (0, i + 2) |>.trans
            (Equiv.swap (1, i - 1) (0, i - 2)) |>.trans
            (Equiv.swap (1, i + 2) (1, i - 2))
  map_rel_iff' := by decide +revert

@[simp] lemma petersenSwap_apply {i : Fin 5} {v : Fin 2 × Fin 5} :
    petersenSwap i v =
    (Equiv.swap (1, i + 1) (0, i + 2) |>.trans
    (Equiv.swap (1, i - 1) (0, i - 2)) |>.trans
    (Equiv.swap (1, i + 2) (1, i - 2))) v := (rfl)

theorem isVertexTransitive_petersenGraph : petersenGraph.IsVertexTransitive :=
  isVertexTransitive_iGraph_of_unit_neg _ ⟨2, 3, by simp, by simp⟩ (by decide) (by decide)

theorem isSymmetric_petersenGraph : petersenGraph.IsSymmetric := by
  apply isVertexTransitive_petersenGraph.isSymmetric_of_exists_iso_apply (0, 0) (1, 0)
  intro (a, x) adj
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ :
      a = 1 ∧ x = 0 ∨ a = 0 ∧ (x = 1 ∨ x = 4) := by decide +revert
  · exact ⟨Iso.refl, by simp⟩
  · exact ⟨petersenSwap 4, by decide⟩
  · exact ⟨petersenSwap 1, by decide⟩

theorem isArcTransitive_petersenGraph : petersenGraph.IsArcTransitive 3 := by
  let p₀ : petersenGraph.Walk (0, 1) (0, 4) :=
    .ofSupport [(0, 1), (0, 2), (0, 3), (0, 4)] (by simp) (by simp)
  apply IsArcTransitive.of_exists_iso_map p₀
  suffices ∀ {u v}, u = (0, 1) ∨ u = (1, 2) → v = (0, 4) ∨ v = (1, 3) →
      ∃ f : petersenGraph ≃g petersenGraph,
      f (0, 1) = u ∧ f (0, 2) = (0, 2) ∧ f (0, 3) = (0, 3) ∧ f (0, 4) = v by
    intro u v p hp
    rw [Walk.isArc_three_iff] at hp
    obtain ⟨o₁, n₁, o₂, n₂, sp⟩ := hp
    obtain ⟨au, am, av⟩ := by simpa [sp] using p.isChain_adj_support
    obtain ⟨g, hg⟩ := isSymmetric_petersenGraph.exists_iso ⟨((0, 2), (0, 3)), by simp⟩ ⟨⟨_, _⟩, am⟩
    simp only [Hom.mapDart_eq_iff, RelHom.coeFn_mk, RelIso.coe_fn_toEquiv] at hg
    have eu : g.symm u = (0, 1) ∨ g.symm u = (1, 2) := by
      rw [← g.symm.map_adj_iff, ← hg.1, RelIso.symm_apply_apply] at au
      rw [← g.symm.eq_iff_eq.ne, ← hg.2, RelIso.symm_apply_apply] at n₂
      generalize g.symm u = u' at au n₂
      decide +revert
    have ev : g.symm v = (0, 4) ∨ g.symm v = (1, 3) := by
      rw [← g.symm.map_adj_iff, ← hg.2, RelIso.symm_apply_apply] at av
      rw [← g.symm.eq_iff_eq.ne, ← hg.1, RelIso.symm_apply_apply] at n₁
      generalize g.symm v = v' at av n₁
      decide +revert
    obtain ⟨f, f1, f2, f3, f4⟩ := this eu ev
    exact ⟨f.trans g, by simp [p₀, sp, f1, f2, f3, f4, hg]⟩
  rintro _ _ (rfl | rfl) (rfl | rfl)
  · exact ⟨Iso.refl, by simp⟩
  · exact ⟨petersenSwap 2, by decide⟩
  · exact ⟨petersenSwap 3, by decide⟩
  · exact ⟨(petersenSwap 2).trans (petersenSwap 3), by decide⟩

end SimpleGraph
