-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Storage for a five-selector coefficient certificate

Index a coefficient on 25 coordinates by the coordinates *omitted* from its
support. Ordinary rows omit at most three coordinates. The layout stores at
most 16 distinct restrictions of the ordinary indices to 13 low coordinates.
A degree-21 row omits four coordinates. In the test multiplying by a single
variable, erasing that variable from a degree-22 support can yield this row
only if the omitted set contains its coordinate.

The inputs to `storage_bound` are low coordinates `B`, selectors `H`, ordinary
indices `P`, degree-21 indices `E`, and arbitrary binary coefficient vectors
`row`. Each of the five single-coordinate tests must span the output space
using the rows available to it. This is a necessary condition for this
layout. The theorem neither establishes that a particular witness has full
rank nor limits other representations or lower-bound methods.
-/

set_option Elab.async false

namespace CoefficientStorage

open Finset

abbrev Axes := Finset (Fin 25)
abbrev Rows := Finset Axes
abbrev Vector1600 := Fin 1600 → ZMod 2

/-- Record the coordinates inside and outside a given set. -/
def splitAt (B S : Axes) : Axes × Axes := (S ∩ B, S \ B)

lemma split_injective (B : Axes) : Function.Injective (splitAt B) := by
  intro S T h
  have e := congrArg (fun x : Axes × Axes => x.2 ∪ x.1) h
  simpa only [splitAt, sdiff_union_inter] using e

lemma outside_size (B : Axes) :
    ((univ : Axes) \ B).card = 25 - B.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

def small (B : Axes) : Rows := powersetCard 0 B ∪ powersetCard 1 B

lemma mem_small {B S : Axes} (h : S ⊆ B) (n : S.card ≤ 1) : S ∈ small B := by
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with e | e
  · exact mem_union_left _ (mem_powersetCard.mpr ⟨h, e⟩)
  · exact mem_union_right _ (mem_powersetCard.mpr ⟨h, e⟩)

lemma small_card (B : Axes) : (small B).card ≤ 1 + B.card := by
  simpa only [small, card_powersetCard, Nat.choose_zero_right, Nat.choose_one_right]
    using card_union_le (powersetCard 0 B) (powersetCard 1 B)

/-- Split by the number of omitted high coordinates. With zero or one high
omissions, allow all 16 low patterns. With two, at most 14 patterns remain.
With three, the low part must be empty. This gives 16·13 + 14·66 + 220. -/
theorem ordinary_bound (B : Axes) (P : Rows) (hB : B.card = 13)
    (degree : ∀ S ∈ P, S.card ≤ 3)
    (patterns : (P.image fun S => S ∩ B).card ≤ 16) :
    P.card ≤ 1352 := by
  let C := (univ : Axes) \ B
  let L := P.image fun S => S ∩ B
  let A := L ×ˢ small C
  let D := small B ×ˢ powersetCard 2 C
  let E := powersetCard 0 B ×ˢ powersetCard 3 C
  have hC : C.card = 12 := by
    unfold C
    rw [outside_size, hB]
  have cover : P.card ≤ ((A ∪ D) ∪ E).card := by
    refine card_le_card_of_injOn (splitAt B) ?_ (split_injective B).injOn
    intro S hS
    change (S ∩ B, S \ B) ∈ (A ∪ D) ∪ E
    have d := degree S hS
    have cut := card_sdiff_add_card_inter S B
    have out : S \ B ⊆ C := sdiff_subset_sdiff_left B (subset_univ S)
    by_cases a : (S \ B).card ≤ 1
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨mem_image_of_mem _ hS, mem_small out a⟩))
    by_cases b : (S \ B).card = 2
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_small inter_subset_right (by dsimp; omega), mem_powersetCard.mpr ⟨out, b⟩⟩))
    exact mem_union_right _ (mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right, by dsimp; omega⟩,
       mem_powersetCard.mpr ⟨out, by dsimp; omega⟩⟩)
  have a : A.card ≤ 16 * 13 := by
    unfold A
    rw [card_product]
    exact Nat.mul_le_mul patterns (by simpa [hC] using small_card C)
  have d : D.card ≤ 14 * 66 := by
    unfold D
    rw [card_product, card_powersetCard, hC]
    exact Nat.mul_le_mul (by simpa [hB] using small_card B) (by decide)
  have e : E.card = 220 := by
    unfold E
    rw [card_product, card_powersetCard, card_powersetCard, hB, hC]
    decide
  have ad := card_union_le A D
  have ade := card_union_le (A ∪ D) E
  omega

/-- There are at most C(5,k) C(20,4-k) distinct omitted quartets with
exactly k selector coordinates. -/
theorem quartet_count (H : Axes) (E : Rows) (hH : H.card = 5)
    (degree : ∀ S ∈ E, S.card = 4) (k : ℕ) :
    (E.filter fun S => (S ∩ H).card = k).card ≤
      Nat.choose 5 k * Nat.choose 20 (4 - k) := by
  let C := (univ : Axes) \ H
  have hC : C.card = 20 := by
    unfold C
    rw [outside_size, hH]
  have bound : (E.filter fun S => (S ∩ H).card = k).card ≤
      (powersetCard k H ×ˢ powersetCard (4 - k) C).card := by
    refine card_le_card_of_injOn (splitAt H) ?_ (split_injective H).injOn
    intro S hS
    obtain ⟨h, hk⟩ := mem_filter.mp hS
    change (S ∩ H, S \ H) ∈ powersetCard k H ×ˢ powersetCard (4 - k) C
    have d := degree S h
    have cut := card_sdiff_add_card_inter S H
    exact mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right, hk⟩,
       mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left H (subset_univ S), by dsimp; omega⟩⟩
  simpa only [card_product, card_powersetCard, hH, hC] using bound

/-- Allow two incidences for every quartet. At most 200 quartets with three
selectors need one extra incidence each, and at most five quartets with four
selectors need two extra incidences each. -/
theorem incidence_bound (H : Axes) (E : Rows) (hH : H.card = 5)
    (degree : ∀ S ∈ E, S.card = 4) :
    (∑ i ∈ H, (E.filter fun S => i ∈ S).card) ≤ 2 * E.card + 210 := by
  have three : (E.filter fun S => (S ∩ H).card = 3).card ≤ 200 := by
    exact (quartet_count H E hH degree 3).trans (by decide)
  have four : (E.filter fun S => (S ∩ H).card = 4).card ≤ 5 := by
    exact (quartet_count H E hH degree 4).trans (by decide)
  calc
    _ = ∑ S ∈ E, (S ∩ H).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    _ ≤ ∑ S ∈ E, (2 + (if (S ∩ H).card = 3 then 1 else 0) +
        2 * (if (S ∩ H).card = 4 then 1 else 0)) := by
      refine sum_le_sum fun S hS => ?_
      have bound := (card_le_card (inter_subset_left (s₁ := S) (s₂ := H))).trans_eq
        (degree S hS)
      split <;> split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter,
        sum_const, smul_eq_mul]
      omega

/-- The single-coordinate test at i can use any of the ordinary rows and
the degree-21 coefficients whose four omitted coordinates include i. -/
def unitRows (P E : Rows) (i : Fin 25) : Rows :=
  P ∪ E.filter (fun S => i ∈ S)

def FullRank (row : Axes → Vector1600) (R : Rows) : Prop :=
  Submodule.span (ZMod 2) (row '' (R : Set Axes)) = ⊤

theorem rank_requires_rows (row : Axes → Vector1600) (R : Rows)
    (h : FullRank row R) : 1600 ≤ R.card := by
  classical
  have d := finrank_span_finset_le_card (R := ZMod 2) (R.image row)
  unfold FullRank at h
  rw [Set.finrank, coe_image, h, finrank_top, Module.finrank_pi, Fintype.card_fin] at d
  exact d.trans card_image_le

/-- Necessary erasure count for p ordinary rows and five spanning single-coordinate tests. -/
theorem erasure_bound (H : Axes) (P E : Rows) (row : Axes → Vector1600)
    (hH : H.card = 5) (degree : ∀ S ∈ E, S.card = 4)
    (tests : ∀ i ∈ H, FullRank row (unitRows P E i)) :
    5 * (1600 - P.card) ≤ 2 * E.card + 210 := by
  apply le_trans _ (incidence_bound H E hH degree)
  calc
    _ = ∑ _ ∈ H, (1600 - P.card) := by rw [sum_const, smul_eq_mul, hH]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have enough := rank_requires_rows row _ (tests i hi)
      unfold unitRows at enough
      have sizes := enough.trans (card_union_le _ _)
      omega

/-- In this layout at least 1,867 rows are necessary. With 64-row storage
units, any allocation covering the rows contains at least 1,920 slots. -/
theorem storage_bound (B H : Axes) (P E : Rows) (row : Axes → Vector1600)
    (hB : B.card = 13) (hH : H.card = 5)
    (ordinary : ∀ S ∈ P, S.card ≤ 3) (erased : ∀ S ∈ E, S.card = 4)
    (patterns : (P.image fun S => S ∩ B).card ≤ 16)
    (tests : ∀ i ∈ H, FullRank row (unitRows P E i)) :
    1867 ≤ P.card + E.card ∧
      ∀ blocks : ℕ, P.card + E.card ≤ 64 * blocks → 1920 ≤ 64 * blocks := by
  have a := ordinary_bound B P hB ordinary patterns
  have b := erasure_bound H P E row hH erased tests
  -- Twice the total is at least 7790 - 3·P.card, hence at least 3734.
  have lower : 1867 ≤ P.card + E.card := by omega
  refine ⟨lower, ?_⟩
  intro blocks allocation
  omega

end CoefficientStorage
