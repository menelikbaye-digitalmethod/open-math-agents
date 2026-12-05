import OMAReductions.R_Erdos102_erdos_102_variants_five_R1

-- Reduction Erdos102.erdos_102.variants.five.R1.H1.R1 of step Erdos102.erdos_102.variants.five.R1.H1
-- Credit: @jacobmath31415
-- Dense 4-rich core split.
-- H1: the incidence statement only for configurations in which EVERY point lies on at least
--     c*m rich lines (lines with more than three points); this is a strong local condition
--     absent from the original step.
-- H2: an elementary pruning lemma (no collinearity assumption): repeatedly delete a point of
--     rich-line degree < c*n/2. Each deletion destroys fewer than c*n/2 rich lines, so at most
--     c*n^2/2 are lost; the remaining set keeps >= c*n^2/2 rich lines, has minimum rich-line
--     degree >= c*n/2, and (since a set of m points has at most m^2 rich lines) >= sqrt(c/2)*n points.

open EuclideanGeometry Filter

namespace OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop,
    ∀ Q : Finset ℝ², Q.card = m →
      c * (m : ℝ) ^ 2 ≤ Erdos102.richLineCount Q →
      (∀ q ∈ Q, c * (m : ℝ) ≤
        ({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard : ℝ)) →
      ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ 5 ≤ Erdos102.pointsOn Q L

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ P : Finset ℝ²,
    c * (P.card : ℝ) ^ 2 ≤ Erdos102.richLineCount P →
    ∃ Q ⊆ P,
      c / 2 * (P.card : ℝ) ^ 2 ≤ Erdos102.richLineCount Q ∧
      c / 2 * (P.card : ℝ) ^ 2 ≤ (Q.card : ℝ) ^ 2 ∧
      ∀ q ∈ Q, c / 2 * (P.card : ℝ) ≤
        ({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard : ℝ)

lemma pointsOn_mono {Q P : Finset ℝ²} (h : Q ⊆ P) (L : AffineSubspace ℝ ℝ²) :
    Erdos102.pointsOn Q L ≤ Erdos102.pointsOn P L := by
  classical
  unfold Erdos102.pointsOn
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_variants_five_R1.H1 := by
  intro h1 h2 c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1 (c / 2) hc2)
  filter_upwards [Filter.eventually_ge_atTop (max 1 ⌈2 * (N : ℝ) ^ 2 / c⌉₊)] with n hn P hP hrich
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hn2 : 2 * (N : ℝ) ^ 2 / c ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  subst hP
  obtain ⟨Q, hQP, hr, hsize, hdeg⟩ := h2 c hc P hrich
  have hmn : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hQP
  have hm0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hNsq : (N : ℝ) ^ 2 ≤ (Q.card : ℝ) ^ 2 := by
    have h2N : 2 * (N : ℝ) ^ 2 ≤ c * P.card := by
      rw [div_le_iff₀ hc] at hn2; linarith
    nlinarith
  have hNm : N ≤ Q.card := by
    have : (N : ℝ) ≤ Q.card := by
      nlinarith [sq_nonneg ((N : ℝ) - Q.card), sq_nonneg ((N : ℝ) + Q.card),
        (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact_mod_cast this
  obtain ⟨L, hL, h5⟩ := hN Q.card hNm Q rfl
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmn 2) hc2.le).trans hr)
    (fun q hq => le_trans (mul_le_mul_of_nonneg_left hmn hc2.le) (hdeg q hq))
  exact ⟨L, hL, h5.trans (pointsOn_mono hQP L)⟩

end OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1
