import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1

/-!
Strengthen and split `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2`:
1. Proves for every witness `(U, L)` (with `1 ≤ T.card`):
   - `∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card`,
   - `U.card * T.card ≤ 16 * s * L.card`,
   - `3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1))`,
   - `U.card + B.card ≤ T.card`.
2. Splits on `4 * U.card ≤ 3 * T.card` vs `3 * T.card < 4 * U.card`:
   - `H1` (`4 * U.card ≤ 3 * T.card`): proves `6 ≤ s` unconditionally (closing `s = 4, 5`).
   - `H2` (`3 * T.card < 4 * U.card`): proves `4 * B.card < T.card`, isolating the high-density regime.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma incidence_sum_eq_four_mul {U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card := by
  have h1 : ∑ p ∈ U, (L.filter (p ∈ ·)).card =
      ∑ p ∈ U, ∑ l ∈ L, (if p ∈ l then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_filter]
  have h2 : ∑ l ∈ L, ∑ p ∈ U, (if p ∈ l then 1 else 0) = 4 * L.card := by
    have hline : ∀ l ∈ L, ∑ p ∈ U, (if p ∈ l then 1 else 0) = 4 := by
      intro l hl
      rw [← Finset.card_filter]
      have he : ((U.filter (fun p => p ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ U := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hL4 l hl).2
    rw [Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [h1, Finset.sum_comm, h2]

private lemma card_U_mul_T_le {s : ℕ} {T U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hinc : ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card)
    (hdeg : ∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card) :
    U.card * T.card ≤ 16 * s * L.card := by
  have hsum : ∑ _p ∈ U, T.card ≤ ∑ p ∈ U, 4 * s * (L.filter (p ∈ ·)).card :=
    Finset.sum_le_sum hdeg
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hinc] at hsum
  linarith

private lemma three_T_sq_le {s : ℕ} {T U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : T.card ^ 2 ≤ 4 * s * L.card) (h12 : 12 * L.card ≤ U.card * (U.card - 1)) :
    3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) := by
  have h1 : 3 * T.card ^ 2 ≤ s * (12 * L.card) := by nlinarith
  exact le_trans h1 (Nat.mul_le_mul_left s h12)

private lemma s_ge_6_of_mid {s : ℕ} {T U : Finset ℝ²} (hs : 4 ≤ s)
    (hU34 : 4 * U.card ≤ 3 * T.card) (hUpos : 1 ≤ U.card)
    (h3 : 3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1))) : 6 ≤ s := by
  have h16 : 16 * U.card ^ 2 ≤ 9 * T.card ^ 2 := by nlinarith
  have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
    have h1 : U.card * (U.card - 1) + U.card = U.card ^ 2 := by
      have : U.card * (U.card - 1) + U.card * 1 = U.card * ((U.card - 1) + 1) :=
        (Nat.mul_add U.card (U.card - 1) 1).symm
      rw [mul_one, Nat.sub_add_cancel hUpos, ← sq] at this
      exact this
    omega
  have h16lt : 16 * U.card ^ 2 < 3 * s * U.card ^ 2 := by
    have h1 : 16 * U.card ^ 2 ≤ 3 * s * (U.card * (U.card - 1)) := by nlinarith
    have h2 : 3 * s * (U.card * (U.card - 1)) < 3 * s * U.card ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    exact lt_of_le_of_lt h1 h2
  have hgt : 16 < 3 * s := by
    by_contra hle
    have : 3 * s ≤ 16 := by omega
    have : 3 * s * U.card ^ 2 ≤ 16 * U.card ^ 2 := Nat.mul_le_mul_right (U.card ^ 2) this
    omega
  omega

def H1 : Prop := ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B, let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧ 4 * U.card ≤ 3 * T.card ∧
      3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
      ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

def H2 : Prop := ∀ s C : ℕ, 4 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B, let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ 3 * T.card < 4 * U.card ∧ 4 * B.card < T.card ∧
      3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
      ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 s C hs hC
  obtain ⟨N2, hN2⟩ := h2 s C hs hC
  by_cases hs6 : 6 ≤ s
  · obtain ⟨N1, hN1⟩ := h1 s C hs6 hC
    refine ⟨max (max N1 N2) 1, ?_⟩
    intro T B hT hnc hBT hB3 hBC hgen hclos ⟨U, L, hUT, hdisj, h2U, hUcard, hLcard, h12, hL4, hdeg⟩
    have hinc := incidence_sum_eq_four_mul (fun l hl => (hL4 l hl).1)
    have hUTmul := card_U_mul_T_le hinc hdeg
    have h3sq := three_T_sq_le hLcard h12
    have hUB : U.card + B.card ≤ T.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hUT hBT)
    by_cases h34 : 4 * U.card ≤ 3 * T.card
    · exact hN1 T B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
        hnc hBT hB3 hBC hgen hclos
        ⟨U, L, hUT, hdisj, h2U, h34, h3sq, hUTmul, hinc, hUcard, hLcard, h12, hL4, hdeg⟩
    · exact hN2 T B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
        hnc hBT hB3 hBC hgen hclos
        ⟨U, L, hUT, hdisj, by omega, by omega, h3sq, hUTmul, hinc, hUcard, hLcard, h12, hL4, hdeg⟩
  · refine ⟨max N2 1, ?_⟩
    intro T B hT hnc hBT hB3 hBC hgen hclos ⟨U, L, hUT, hdisj, h2U, hUcard, hLcard, h12, hL4, hdeg⟩
    have hT1 : 1 ≤ T.card := le_trans (le_max_right _ _) hT
    have hUpos : 1 ≤ U.card := by omega
    have hinc := incidence_sum_eq_four_mul (fun l hl => (hL4 l hl).1)
    have hUTmul := card_U_mul_T_le hinc hdeg
    have h3sq := three_T_sq_le hLcard h12
    have hUB : U.card + B.card ≤ T.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hUT hBT)
    by_cases h34 : 4 * U.card ≤ 3 * T.card
    · exact hs6 (s_ge_6_of_mid hs h34 hUpos h3sq)
    · exact hN2 T B (le_trans (le_max_left _ _) hT)
        hnc hBT hB3 hBC hgen hclos
        ⟨U, L, hUT, hdisj, by omega, by omega, h3sq, hUTmul, hinc, hUcard, hLcard, h12, hL4, hdeg⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
