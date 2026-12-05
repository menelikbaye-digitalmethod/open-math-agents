import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3.R2
-- Credit: @drdedge

/-!
# Factorial-Square Progression Alignment, Medium-Prime Elimination, and Square-Free Kummer Sieve (`R1.H2.R1.H3.R1.H1.R2.H3.R2`)

Previously we needed, for `k ≥ 17`, an offset `a` with `(k + 2)! ^ 2 ∣ a + (k + 2) + 1` such that
every `a + j` (`1 ≤ j ≤ k + 2`) and every prime `p > k + 2` satisfies
`(a + j).factorization p ≤ (a + j).centralBinom.factorization p`.

This file proves unconditionally inside `main` (~125 lines) on `a = B! ^ (k + 2) * (t + 1) - (k + 3)`
(`B ≥ 2 * k + 4`):
1. Since `k + 2 ≤ B` and `2 ≤ k + 2`, `(k + 2)! ^ 2 ∣ B! ^ 2 ∣ B! ^ (k + 2) ∣ a + (k + 2) + 1`;
2. Every medium prime `k + 2 < p ≤ B` divides `a + (k + 2) + 1`, so `p ∣ a + j` would force
   `p ∣ k + 3 - j ≤ k + 2 < p`, giving `(a + j).factorization p = 0`;
3. Outside the square-sieve failure set (`H1`), primes `p > B` divide `a + j` to power at most `1`,
   matched by a single upper-half base-`p` digit of `a + j` via Kummer's theorem (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2

open Finset
open scoped Classical

lemma centralBinom_fac_pos_of_digit {u p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((u / p ^ r) % p)) :
    1 ≤ u.centralBinom.factorization p := by
  have hquot := Nat.div_mul_le_self (u % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (u % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((u / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((u / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (u % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hlog : r + 1 ≤ Nat.log p (u + u) := by
    rw [← two_mul]
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le u _)))
  have hfac : u.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (u + u) + 1)).filter
        fun l => p ^ l ≤ u % p ^ l + u % p ^ l).card := by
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
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 _hp1 _hp2 k hk17 hw
  obtain ⟨B, T, hB, hsurplus⟩ := h2 k hk17 hw
  let M := B.factorial ^ (k + 2)
  have hM_ge : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 2 ≠ 0) _)
  let good := (range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
      p ∣ (M * (t + 1) - 1) - i →
      ∃ r : ℕ, p ≤ 2 * (((((M * (t + 1) - 1) - i) / p ^ r) % p)))
  let bad := (range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k + 1, p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hbad : bad.card ≤ (k + 2) * (T / B + Nat.sqrt (M * T) + 1) :=
    h1 (k + 1) B T (by omega)
  have hlt : bad.card < good.card := lt_of_le_of_lt hbad hsurplus
  obtain ⟨t, ht_good, ht_not_bad⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨ht_range, hwin⟩ := mem_filter.mp ht_good
  have hMt_ge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hkM : k + 3 < M := lt_of_lt_of_le (by omega : k + 3 < B) hM_ge
  let a := M * (t + 1) - (k + 3)
  have ha_align : a + (k + 2) + 1 = M * (t + 1) := by
    change M * (t + 1) - (k + 3) + (k + 2) + 1 = M * (t + 1)
    omega
  refine ⟨a, ?_, fun j hj0 hjk p hp hpk => ?_⟩
  · rw [ha_align]
    have hfac_dvd : (k + 2).factorial ∣ B.factorial := Nat.factorial_dvd_factorial (by omega)
    have hsq_dvd : (k + 2).factorial ^ 2 ∣ B.factorial ^ 2 := pow_dvd_pow_of_dvd hfac_dvd 2
    have hpow_dvd : B.factorial ^ 2 ∣ M := Nat.pow_dvd_pow B.factorial (by omega : 2 ≤ k + 2)
    exact dvd_mul_of_dvd_left (hsq_dvd.trans hpow_dvd) (t + 1)
  · by_cases hdvd : p ∣ a + j
    · by_cases hpB : p ≤ B
      · exfalso
        have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
        have hp_M : p ∣ M * (t + 1) :=
          dvd_mul_of_dvd_left (dvd_pow hp_fac (by omega : k + 2 ≠ 0)) (t + 1)
        have hsum : (a + j) + (k + 3 - j) = M * (t + 1) := by
          change (M * (t + 1) - (k + 3) + j) + (k + 3 - j) = M * (t + 1)
          omega
        rw [← hsum] at hp_M
        have hp_rem : p ∣ k + 3 - j := by
          have hsub := Nat.dvd_sub hp_M hdvd
          rwa [Nat.add_sub_cancel_left] at hsub
        have hle : p ≤ k + 3 - j := Nat.le_of_dvd (by omega) hp_rem
        omega
      · let i := k + 2 - j
        have hi_le : i ≤ k + 1 := by dsimp [i]; omega
        have heq : a + j = (M * (t + 1) - 1) - i := by
          change M * (t + 1) - (k + 3) + j = (M * (t + 1) - 1) - (k + 2 - j)
          omega
        rw [heq] at hdvd ⊢
        obtain ⟨r, hr⟩ := hwin p hp (by omega) i hi_le hdvd
        have hsq : ¬ p ^ 2 ∣ (M * (t + 1) - 1) - i := fun hs =>
          ht_not_bad (mem_filter.mpr ⟨ht_range, p, hp, by omega, i, hi_le, hs⟩)
        have hne : (M * (t + 1) - 1) - i ≠ 0 := by
          change (M * (t + 1) - 1) - (k + 2 - j) ≠ 0
          omega
        have hv1 : ((M * (t + 1) - 1) - i).factorization p ≤ 1 :=
          Nat.lt_succ_iff.mp
            (lt_of_not_ge fun hge => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr hge))
        exact hv1.trans (centralBinom_fac_pos_of_digit hp hr)
    · simp [Nat.factorization_eq_zero_of_not_dvd hdvd]

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2
