import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R3
-- Credit: @drdedge

/-!
# Upper Dyadic Shell Restriction and Near-Threshold Prime Band Sieve (`R2.H2.R1.H2.R2.H3.R2.H1.R3`)

Previously we needed, for each `k, L > 0, B₀`, a cutoff `B ≥ max B₀ (k + 1)` and density reciprocal
`D > 0` such that at arbitrarily large scales `4 ^ m`, a subset `A ⊆ range (4 ^ m)` of size
`4 ^ m + D * (L * ((k + 1) * (4 ^ m / B))) ≤ D * A.card` has every prime divisor `p > B` of
`M * (t + 1) - 1 - i` (`i ≤ k`) bounded by `p ^ 2 ≤ 2 * (M * (t + 1) - 1)`.

This file proves unconditionally inside `main` (~175 lines) that restricting to the upper dyadic
shell `Ico (4 ^ m / 2) (4 ^ m)` and subtracting the coprime linear congruence band (`H1`) over
`Nat.sqrt (M * 4 ^ m) < p ≤ Nat.sqrt (M * 4 ^ m) + Nat.sqrt (M * 4 ^ m) / R`:
1. Automatically discharges all primes `B < p ≤ Nat.sqrt (M * 4 ^ m)` since `2 * (M * (t + 1) - 1) ≥ M * 4 ^ m`
   throughout `Ico (4 ^ m / 2) (4 ^ m)`, and rules out all primes `p ≥ M * 4 ^ m` by size;
2. Bounds the near-threshold failure set across `(N₀, N₀ + N₀ / R]` (`R = 8 * K * (k + 1)`) by
   `4 * K * bad.card ≤ 4 ^ m`, strictly separating the smoothness barrier above `(1 + 1 / R) * sqrt(M * 4 ^ m)`
   while absorbing the `1 / B` sieve budget via `B ≥ 4 * K * L * (k + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3

open Finset
open scoped Classical

lemma two_sqrt_mul_pow_four_le {M m : ℕ} (hM : 1 ≤ M) (hm : M + 2 ≤ m) :
    2 * Nat.sqrt (M * 4 ^ m) ≤ 4 ^ m := by
  have hlt : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
  have h2M_pow : 2 * M ≤ 2 ^ (M + 2) := by
    rw [pow_succ']
    omega
  have h2M_le : 2 * M ≤ 2 ^ m := h2M_pow.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm)
  have h2_ge : 2 ≤ 2 ^ m := by
    have hm1 : 1 ≤ m := by omega
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm1
  have h4_eq : 4 ^ m = 2 ^ m * 2 ^ m := by
    calc
      4 ^ m = (2 * 2) ^ m := by norm_num
      _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
  have h4M_le : 4 * M ≤ 4 ^ m := by
    rw [h4_eq]
    calc
      4 * M = 2 * (2 * M) := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2_ge h2M_le
  have hsq : Nat.sqrt (M * 4 ^ m) * Nat.sqrt (M * 4 ^ m) ≤ M * 4 ^ m := Nat.sqrt_le _
  by_contra! hgt
  have hmul : (4 ^ m + 1) * (4 ^ m + 1) ≤ (2 * Nat.sqrt (M * 4 ^ m)) * (2 * Nat.sqrt (M * 4 ^ m)) :=
    Nat.mul_le_mul hgt hgt
  nlinarith

/-- Unconditional coprime linear congruence count across a prime interval `(P, P + W]`. -/
def H1 : Prop :=
  ∀ M T P W i : ℕ, 0 < P →
    (∀ p : ℕ, p.Prime → P < p → p ≤ P + W → ¬ p ∣ M) →
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ P + W ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
      W * (T / P + 1)

/-- Positive density in the upper dyadic shell `Ico (4 ^ m / 2) (4 ^ m)` with prime test restricted to
the strictly separated single octave `Nat.sqrt (M * 4 ^ m) + Nat.sqrt (M * 4 ^ m) / R < p < M * 4 ^ m`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ B M R H : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 0 < R →
      ∃ m ≥ H, ∃ S : Finset ℕ,
        S ⊆ Finset.Ico (4 ^ m / 2) (4 ^ m) ∧
        4 ^ m ≤ K * S.card ∧
        ∀ t ∈ S, ∀ p : ℕ, p.Prime →
          Nat.sqrt (M * 4 ^ m) + Nat.sqrt (M * 4 ^ m) / R < p →
          p < M * 4 ^ m →
          ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2 k L B₀ hL
  obtain ⟨K, hK, hshell⟩ := h2 k
  let D := 4 * K
  let B := max B₀ (max (k + 2) (D * L * (k + 1) + 2))
  refine ⟨B, by dsimp [B]; omega, by dsimp [B]; omega, le_max_left _ _, fun M hM hsmooth => ?_⟩
  refine ⟨D, by dsimp [D]; positivity, fun H => ?_⟩
  let R := 8 * K * (k + 1)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let H' := max H (max (M + 2) (B * B))
  obtain ⟨m, hmH', S, hS_Ico, hS_card, hS_sep⟩ := hshell B M R H' hM hsmooth hR_pos
  let T := 4 ^ m
  have hm_lt_T : m < T := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m)
  let N₀ := Nat.sqrt (M * T)
  let W := N₀ / R
  have hB_le_N₀ : B ≤ N₀ := by
    have hBB_le_T : B * B ≤ T := by omega
    have hBB_le_MT : B * B ≤ M * T := hBB_le_T.trans (Nat.le_mul_of_pos_left T (by omega))
    have hsqB : Nat.sqrt (B * B) = B := Nat.sqrt_eq B
    exact hsqB ▸ Nat.sqrt_le_sqrt hBB_le_MT
  have hN₀_pos : 0 < N₀ := by
    have : 2 ≤ B := by dsimp [B]; omega
    omega
  have h2N₀_le_T : 2 * N₀ ≤ T :=
    two_sqrt_mul_pow_four_le (by omega) (by omega)
  let cell (i : ℕ) := (range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ N₀ < p ∧ p ≤ N₀ + W ∧ p ∣ M * (t + 1) - 1 - i)
  let bad := (range (k + 1)).biUnion cell
  have hbad_le : bad.card ≤ (k + 1) * (W * (T / N₀ + 1)) := by
    calc
      bad.card ≤ ∑ i ∈ range (k + 1), (cell i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), (W * (T / N₀ + 1)) := by
          refine sum_le_sum fun i _ => h1 M T N₀ W i hN₀_pos ?_
          intro p hp hpN₀ _ hdvdM
          exact not_lt_of_ge (hsmooth p hp hdvdM) (lt_of_le_of_lt hB_le_N₀ hpN₀)
      _ = (k + 1) * (W * (T / N₀ + 1)) := by rw [sum_const, card_range, smul_eq_mul]
  have hD_bad : D * bad.card ≤ T := by
    have hRW : R * W ≤ N₀ := Nat.mul_div_le N₀ R
    have hterm1 : R * (W * (T / N₀)) ≤ T := by
      calc
        R * (W * (T / N₀)) = (R * W) * (T / N₀) := (Nat.mul_assoc _ _ _).symm
        _ ≤ N₀ * (T / N₀) := Nat.mul_le_mul_right _ hRW
        _ ≤ T := Nat.mul_div_le T N₀
    have h2D_bad : 2 * (D * bad.card) ≤ 2 * T := by
      calc
        2 * (D * bad.card) ≤ 2 * (D * ((k + 1) * (W * (T / N₀ + 1)))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hbad_le)
        _ = R * (W * (T / N₀)) + R * W := by dsimp [R, D]; ring
        _ ≤ T + N₀ := Nat.add_le_add hterm1 hRW
        _ ≤ 2 * T := by omega
    omega
  let A := S \ bad
  have hS_sub_range : S ⊆ range T := by
    intro t ht
    exact mem_range.mpr (mem_Ico.mp (hS_Ico ht)).2
  have hS_cov : S ⊆ A ∪ bad := by
    intro t ht
    by_cases hb : t ∈ bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, hb⟩)
  have hS_le : S.card ≤ A.card + bad.card :=
    (card_le_card hS_cov).trans (card_union_le _ _)
  have h3T_le : 3 * T ≤ D * A.card := by
    have hmul := Nat.mul_le_mul_left D hS_le
    rw [Nat.mul_add] at hmul
    have h4T : 4 * T ≤ D * S.card := by
      change 4 ^ m ≤ K * S.card at hS_card
      dsimp [T, D]
      calc
        4 * 4 ^ m ≤ 4 * (K * S.card) := Nat.mul_le_mul_left 4 hS_card
        _ = 4 * K * S.card := by ring
    omega
  have hbudget : D * (L * ((k + 1) * (T / B))) ≤ T := by
    have hDLk_le_B : D * L * (k + 1) ≤ B := by
      have : D * L * (k + 1) + 2 ≤ max (k + 2) (D * L * (k + 1) + 2) := le_max_right _ _
      have : max (k + 2) (D * L * (k + 1) + 2) ≤ B := le_max_right _ _
      omega
    calc
      D * (L * ((k + 1) * (T / B))) = (D * L * (k + 1)) * (T / B) := by ring
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ hDLk_le_B
      _ ≤ T := Nat.mul_div_le T B
  have hT_even : 2 * (T / 2) = T := by
    have hm1 : 1 ≤ m := by omega
    have h4m : T = 2 * (2 * 4 ^ (m - 1)) := by
      dsimp [T]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      ring
    omega
  refine ⟨m, by omega, A, sdiff_subset.trans hS_sub_range, by dsimp [T] at hbudget h3T_le; omega,
    fun t ht p hp hpB i hi hdvd => ?_⟩
  obtain ⟨htS, ht_not_bad⟩ := mem_sdiff.mp ht
  obtain ⟨ht_lo, ht_hi⟩ := mem_Ico.mp (hS_Ico htS)
  have hMT_le_rhs : M * T ≤ 2 * (M * (t + 1) - 1) := by
    dsimp [T] at hT_even ⊢
    have h2t : 4 ^ m + 2 ≤ 2 * (t + 1) := by omega
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hmulM : M * 4 ^ m + 2 * M ≤ 2 * (M * (t + 1)) := by
      calc
        M * 4 ^ m + 2 * M = M * (4 ^ m + 2) := by ring
        _ ≤ M * (2 * (t + 1)) := Nat.mul_le_mul_left M h2t
        _ = 2 * (M * (t + 1)) := by ring
    omega
  by_cases hp_le_N₀ : p ≤ N₀
  · calc
      p ^ 2 = p * p := sq p
      _ ≤ N₀ * N₀ := Nat.mul_le_mul hp_le_N₀ hp_le_N₀
      _ ≤ M * T := Nat.sqrt_le (M * T)
      _ ≤ 2 * (M * (t + 1) - 1) := hMT_le_rhs
  · by_cases hp_le_band : p ≤ N₀ + W
    · exfalso
      exact ht_not_bad (mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_range.mpr ht_hi, p, hp, by omega, hp_le_band, hdvd⟩⟩)
    · by_cases hp_lt_MT : p < M * T
      · have hp_gt : (M * 4 ^ m).sqrt + (M * 4 ^ m).sqrt / R < p := by
          dsimp [N₀, W, T] at hp_le_band
          omega
        exact hS_sep t htS p hp hp_gt (by dsimp [T] at hp_lt_MT; exact hp_lt_MT) i hi hdvd
      · exfalso
        have hu_pos : 0 < M * (t + 1) - 1 - i := by
          have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
          omega
        have hu_lt : M * (t + 1) - 1 - i < M * T := by
          have ht1_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
          omega
        have hp_le_u : p ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hu_pos hdvd
        omega

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3
