import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# A rank restriction for dense four-block configurations

Three collinear secant intersections with disjoint sets of four generating
anchors give a polynomial relation on those twelve anchors. A line with
four differently generated points must therefore use two distinct points
on secants incident to any exceptional set whose removal restores coordinate
independence. The first step quantifies the cost with a weight for each
anchor block. The second asks for sparsity only when every algebraically
independent subset of the individual coordinates misses a fixed fraction.

The twelve-anchor genericity condition is due to the contributors of #41672
and #45711. Here the four disjoint blocks give two exceptional incidences
per line, and the square budget converts their count into a rank deficit.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Finite incidence bound, with the exceptional anchors weighted by the sizes
of their own blocks. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (P : Fin 4 → Finset ℝ²),
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∃ q : Fin 4 → ℝ², Function.Injective q ∧
          ∀ i, q i ∈ U ∧ q i ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q i ∈ line[ℝ, a, b] ∧ q i ∈ line[ℝ, c, d]) →
      ∀ D : Finset ℝ²,
        AlgebraicIndependent ℚ
          (fun z : ↥((univ.biUnion P \ D) ×ˢ (univ : Finset (Fin 2))) => z.val.1 z.val.2) →
        3 * A.card ≤ (U.card - 1) * ∑ i, (P i).card * ((P i) ∩ D).card

/-- If both coordinates survive projection away from the missing slots,
their entire indexed family is still algebraically independent. -/
theorem independent_after_projection {B : Finset ℝ²} {I : Finset (ℝ² × Fin 2)}
    (hi : AlgebraicIndependent ℚ (fun z : ↥I => z.val.1 z.val.2)) :
    let missing := (B ×ˢ (univ : Finset (Fin 2))) \ I
    AlgebraicIndependent ℚ
      (fun z : ↥((B \ missing.image Prod.fst) ×ˢ (univ : Finset (Fin 2))) => z.val.1 z.val.2) := by
  intro missing
  let J := (B \ missing.image Prod.fst) ×ˢ (univ : Finset (Fin 2))
  have sub : J ⊆ I := by
    intro z hz
    have h := mem_sdiff.mp (mem_product.mp hz).1
    by_contra hn
    exact h.2 (mem_image.mpr ⟨z, mem_sdiff.mpr
      ⟨mem_product.mpr ⟨h.1, mem_univ _⟩, hn⟩, rfl⟩)
  exact hi.comp (fun z : ↥J => (⟨z.val, sub z.property⟩ : ↥I))
    (fun _ _ e => Subtype.ext (congrArg (fun u : ↥I => u.val) e))

/-- Turn a weighted lower bound for every exceptional set into a statement
about the rank of the individual coordinates. -/
theorem deficit_of_dense {n K : ℕ} {δ : ℝ} (hn : 0 < n)
    {P : Fin 4 → Finset ℝ²} (budget : (∑ i, (P i).card) ^ 2 ≤ K * n)
    {a : ℕ} (dense : δ * (n : ℝ) ^ 2 ≤ a)
    (bound : ∀ D : Finset ℝ², AlgebraicIndependent ℚ
      (fun z : ↥((univ.biUnion P \ D) ×ˢ (univ : Finset (Fin 2))) => z.val.1 z.val.2) →
      3 * a ≤ (n - 1) * ∑ i, (P i).card * ((P i) ∩ D).card) :
    ∀ I ⊆ (univ.biUnion P ×ˢ (univ : Finset (Fin 2))),
      AlgebraicIndependent ℚ (fun z : ↥I => z.val.1 z.val.2) →
      3 * δ * ((∑ i, (P i).card : ℕ) : ℝ) ≤
        (K : ℝ) * (((univ.biUnion P ×ˢ (univ : Finset (Fin 2))) \ I).card : ℝ) := by
  intro I _ hi
  let M := (univ.biUnion P ×ˢ (univ : Finset (Fin 2))) \ I
  let D := M.image Prod.fst
  let b := ∑ i, (P i).card
  have hw : (∑ i, (P i).card * ((P i) ∩ D).card) ≤ b * M.card := by
    dsimp [b]
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
      ((card_le_card inter_subset_right).trans card_image_le)
  have hcount : 3 * a ≤ n * (b * M.card) :=
    (bound D (independent_after_projection hi)).trans (Nat.mul_le_mul (Nat.sub_le _ _) hw)
  have hcountR : (3 : ℝ) * a ≤ n * (b * (M.card : ℝ)) := by exact_mod_cast hcount
  have budgetR : (b : ℝ) ^ 2 ≤ (K : ℝ) * n := by exact_mod_cast budget
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 3 * δ * n ≤ (b : ℝ) * M.card := by
    apply (le_of_mul_le_mul_right _ hnR)
    nlinarith only [hcountR, dense]
  change 3 * δ * (b : ℝ) ≤ (K : ℝ) * M.card
  apply (le_of_mul_le_mul_right _ hnR)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right budgetR (Nat.cast_nonneg M.card)]

/-- Balanced sparsity under a linear deficit of algebraically independent coordinates. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ U : Finset ℝ²,
    N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, Disjoint U (P i)) →
      NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
      (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
      (∀ i : Fin 4, (δ / 2) * (U.card : ℝ) ≤ ((P i).card : ℝ) ^ 2) →
      (∀ I ⊆ (univ.biUnion P ×ˢ (univ : Finset (Fin 2))),
        AlgebraicIndependent ℚ (fun z : ↥I => z.val.1 z.val.2) →
        3 * δ * ((∑ i, (P i).card : ℕ) : ℝ) ≤
          (K : ℝ) * (((univ.biUnion P ×ˢ (univ : Finset (Fin 2))) \ I).card : ℝ)) →
      ∀ W : Fin 4 → Finset ℝ²,
        (∀ i, W i ⊆ U) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i, ∀ q ∈ W i,
          ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L) →
          (∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A'.filter (fun L => q ∈ L)).card : ℝ)) →
          (A'.card : ℝ) < δ * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1.H2 := by
  intro hfinite hsparse K δ hδ
  obtain ⟨N, hN⟩ := hsparse K δ hδ
  refine ⟨max 1 N, ?_⟩
  intro U hn P disjP disjU cap budget bal W subW disjW genW A lines deg
  by_contra! dense
  apply not_lt_of_ge dense
  refine hN U ((le_max_right 1 N).trans hn) P disjP disjU cap budget bal ?_
    W subW disjW genW A lines deg
  apply deficit_of_dense (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)) budget dense
  apply hfinite U P disjP disjU cap A
  intro L hL
  obtain ⟨hl, hit⟩ := lines L hL
  choose q hqW hqL using hit
  refine ⟨hl, q, ?_, fun i => ⟨subW i (hqW i), hqL i, genW i _ (hqW i)⟩⟩
  intro i j e
  by_contra h
  exact disjoint_left.mp (disjW i j h) (hqW i) (e ▸ hqW j)

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1
