import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H3

Iterative low-degree peeling on a dense family `G` of four-point lines of `V`: repeatedly removing
a vertex of degree `< (δ / 2) * |V|` together with all incident lines preserves four-point
saturation of all surviving lines and loses fewer than `(δ / 2) * |V|^2` lines in total.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma linesWithPointsFor_erase {U : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) := by
  rcases hL with ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
  have hap : a ≠ p := by
    intro h; subst h; exact hp (left_mem_affineSpan_pair ℝ a b)
  have hbp : b ≠ p := by
    intro h; subst h; exact hp (right_mem_affineSpan_pair ℝ a b)
  refine ⟨⟨a, ?_, b, ?_, hab, rfl⟩, ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩)
  · have heq : (↑line[ℝ, a, b] : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) =
        (↑line[ℝ, a, b] : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
      constructor
      · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨hx1, ?_, hx2⟩
        intro hxp; subst hxp; exact hp hx1
    rw [heq]
    exact hcard

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H3 := by
  intro δ hδ V G hG hGcard
  have peel : ∀ (k : ℕ) (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U.card = k → U ⊆ V → L ⊆ G →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ((G.card : ℝ) - (L.card : ℝ)) ≤ (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) →
      ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ V ∧ G' ⊆ G ∧
        (∀ l ∈ G', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
        ((G.card : ℝ) - (G'.card : ℝ)) ≤ (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (V'.card : ℝ)) ∧
        (∀ p ∈ V', (δ / 2) * (V.card : ℝ) ≤ ((G'.filter (fun l => p ∈ l)).card : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U L hUk hUV hLG hL4 hinv
      by_cases hdeg : ∀ p ∈ U, (δ / 2) * (V.card : ℝ) ≤ ((L.filter (fun l => p ∈ l)).card : ℝ)
      · exact ⟨U, L, hUV, hLG, hL4, hinv, hdeg⟩
      · push Not at hdeg
        obtain ⟨p, hpU, hpdeg⟩ := hdeg
        let U₁ := U.erase p
        let L₁ := L.filter (fun l => p ∉ l)
        have hU1lt : U₁.card < k := by
          rw [← hUk]
          exact Finset.card_erase_lt_of_mem hpU
        have hU1V : U₁ ⊆ V := (Finset.erase_subset p U).trans hUV
        have hL1G : L₁ ⊆ G := (Finset.filter_subset _ L).trans hLG
        have hL14 : ∀ l ∈ L₁, l ∈ linesWithPointsFor 4 (U₁ : Set ℝ²) := by
          intro l hl
          obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
          exact linesWithPointsFor_erase (hL4 l hlL) hpl
        have hLsplit_nat : (L.filter (fun l => p ∈ l)).card + L₁.card = L.card := by
          have h := Finset.sum_filter_add_sum_filter_not L (fun l => p ∈ l) (fun _ => (1 : ℕ))
          simpa only [Finset.sum_const, smul_eq_mul, mul_one, L₁] using h
        have hLsplit : ((L.filter (fun l => p ∈ l)).card : ℝ) + (L₁.card : ℝ) = (L.card : ℝ) := by
          exact_mod_cast hLsplit_nat
        have hU1_nat : U₁.card + 1 = U.card := by
          have := Finset.card_erase_add_one hpU
          simpa [U₁] using this
        have hU1_r : (U₁.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hU1_nat
        have hinv1 : ((G.card : ℝ) - (L₁.card : ℝ)) ≤
            (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (U₁.card : ℝ)) := by
          have hrhs : (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (U₁.card : ℝ)) =
              (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) + (δ / 2) * (V.card : ℝ) := by
            rw [← hU1_r]; ring
          linarith
        exact ih U₁.card hU1lt U₁ L₁ rfl hU1V hL1G hL14 hinv1
  obtain ⟨V', G', hV'V, hG'G, hG'4, hinv, hdeg⟩ :=
    peel V.card V G rfl (Subset.refl V) (Subset.refl G) hG (by simp)
  have hG'lb : (δ / 2) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) := by
    have hcoeff_nn : 0 ≤ (δ / 2) * (V.card : ℝ) := by positivity
    have hsub_le : (V.card : ℝ) - (V'.card : ℝ) ≤ (V.card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) V'.card]
    have h1 : (δ / 2) * (V.card : ℝ) * ((V.card : ℝ) - (V'.card : ℝ)) ≤
        (δ / 2) * (V.card : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsub_le hcoeff_nn
      have hsq : (δ / 2) * (V.card : ℝ) * (V.card : ℝ) = (δ / 2) * (V.card : ℝ) ^ 2 := by ring
      linarith
    linarith
  exact ⟨V', G', hV'V, hG'G, hG'lb, hG'4, hdeg⟩
