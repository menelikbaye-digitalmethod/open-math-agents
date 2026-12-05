import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3
-- Credit: @drdedge

/-!
# Factorial-Primorial Alignment, Single-Hit Collapse, and Square-Free Kummer Sieve (`R1.H2.R1.H3.R2.H1.R3.H3.R3`)

Previously we needed, for `k ≥ 17`, an integer `n ≥ k + 2` divisible at `n + 1` by
`(k + 2)! * ∏ p ∈ (Ioc ((k + 2) / 2) (k + 2)).filter Prime, p` such that every prime `p > k + 2`
satisfies `(n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p`.

This file proves unconditionally inside `main` (~165 lines) on `n = B! ^ (k + 2) * (t + 1) - 1`
(`B ≥ 2 * k + 4`):
1. `(k + 2)! * ∏ p ∈ S, p` divides `B! ^ (k + 2) ∣ n + 1` since `S.card ≤ k + 1`;
2. Every medium prime `k + 2 < p ≤ B` divides `n + 1`, so `p` never divides `n - i` for `i < k + 2`;
3. For `p > B`, at most one shift `i₀ < k + 2` is divisible by `p` since `p > k + 2`, collapsing
   `(n.descFactorial (k + 2)).factorization p` to `(n - i₀).factorization p ≤ 1` outside the
   square-sieve failure set (`H1`), matched by a single Kummer digit carry (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3

open Finset
open scoped Classical BigOperators

lemma centralBinom_fac_pos_of_digit {n p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    1 ≤ n.centralBinom.factorization p := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hlog : r + 1 ≤ Nat.log p (n + n) := by
    rw [← two_mul]
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
  have hfac : n.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  rw [hfac]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨r + 1,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by simpa [two_mul] using hcarry⟩⟩)

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ m B T : ℕ, 2 * m + 2 ≤ B →
    let M := B.factorial ^ (m + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (m + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Single-digit Kummer window surplus above the square-sieve loss on `B! ^ (k + 2)` progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      let M := B.factorial ^ (k + 2)
      (k + 2) * (T / B + Nat.sqrt (M * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (M * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3.H3 := by
  intro h1 h2 _h_prefix _h_leg k hk17 hw
  obtain ⟨B, T, hB, hmany⟩ := h2 k hk17 hw
  have hB' : 2 * (k + 1) + 2 ≤ B := by omega
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h1 (k + 1) B T hB') hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 2)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 2 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hkn : k + 2 ≤ n := by dsimp [n]; dsimp [M] at hbase hm ⊢; omega
  have hn1 : n + 1 = B.factorial ^ (k + 2) * (t + 1) := by dsimp [n]; dsimp [M] at hbase hm ⊢; omega
  have halign : ((k + 2).factorial *
      ∏ p ∈ (Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 := by
    rw [hn1]
    let S := (Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime
    have hS_card : S.card ≤ k + 1 := by
      have hsub : S ⊆ Ioc ((k + 2) / 2) (k + 2) := filter_subset _ _
      have hc := card_le_card hsub
      rw [Nat.card_Ioc] at hc
      omega
    have hprod_dvd : (∏ p ∈ S, p) ∣ B.factorial ^ S.card := by
      have hdvd_each : ∀ p ∈ S, p ∣ B.factorial := by
        intro p hpS
        obtain ⟨hpIoc, hpPrime⟩ := mem_filter.mp hpS
        have hp_le := (mem_Ioc.mp hpIoc).2
        exact Nat.dvd_factorial hpPrime.pos (by omega)
      simpa [prod_const] using prod_dvd_prod_of_dvd id (fun _ => B.factorial) hdvd_each
    have hfac_dvd : (k + 2).factorial ∣ B.factorial := Nat.factorial_dvd_factorial (by omega)
    have hmul_dvd : (k + 2).factorial * (∏ p ∈ S, p) ∣ B.factorial * B.factorial ^ S.card :=
      Nat.mul_dvd_mul hfac_dvd hprod_dvd
    rw [← pow_succ'] at hmul_dvd
    exact dvd_mul_of_dvd_left (hmul_dvd.trans (Nat.pow_dvd_pow _ (by omega))) (t + 1)
  refine ⟨n, hkn, halign, fun p hp hkp => ?_⟩
  have hprod : (n.descFactorial (k + 2)).factorization p =
      ∑ i ∈ range (k + 2), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
  rw [hprod]
  by_cases hpB : p ≤ B
  · have hzero : ∀ i ∈ range (k + 2), (n - i).factorization p = 0 := by
      intro i hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hi_lt := mem_range.mp hi
      have hp_n1 : p ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left
          ((Nat.dvd_factorial hp.pos hpB).trans (dvd_pow_self _ (by omega : k + 2 ≠ 0))) (t + 1)
      have hoff : p ∣ i + 1 := by
        have hsub := Nat.dvd_sub hp_n1 hdvd
        rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
      have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
      omega
    rw [sum_eq_zero hzero]
    exact Nat.zero_le _
  · by_cases hex : ∃ i₀ ∈ range (k + 2), p ∣ n - i₀
    · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
      have hi₀_lt := mem_range.mp hi₀
      have herase : ∀ i ∈ (range (k + 2)).erase i₀, (n - i).factorization p = 0 := by
        intro i hi
        obtain ⟨hne, hi_r⟩ := mem_erase.mp hi
        have hi_lt := mem_range.mp hi_r
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub := Nat.dvd_sub hdvd hdvd₀
          rw [show (n - i) - (n - i₀) = i₀ - i by omega] at hsub
          have hle := Nat.le_of_dvd (by omega) hsub
          omega
        · have hsub := Nat.dvd_sub hdvd₀ hdvd
          rw [show (n - i₀) - (n - i) = i - i₀ by omega] at hsub
          have hle := Nat.le_of_dvd (by omega) hsub
          omega
      rw [← add_sum_erase _ _ hi₀, sum_eq_zero herase, add_zero]
      obtain ⟨r, hr⟩ := hwindow p hp (by omega) i₀ (by omega) hdvd₀
      have hne : n - i₀ ≠ 0 := by omega
      have hsq : ¬ p ^ 2 ∣ n - i₀ := fun hs =>
        hclean (mem_filter.mpr ⟨ht, p, hp, by omega, i₀, by omega, hs⟩)
      have hv1 : (n - i₀).factorization p ≤ 1 :=
        Nat.lt_succ_iff.mp
          (lt_of_not_ge fun hge => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr hge))
      exact hv1.trans (centralBinom_fac_pos_of_digit hp hr)
    · push_neg at hex
      have hzero : ∀ i ∈ range (k + 2), (n - i).factorization p = 0 :=
        fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi)
      rw [sum_eq_zero hzero]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3
