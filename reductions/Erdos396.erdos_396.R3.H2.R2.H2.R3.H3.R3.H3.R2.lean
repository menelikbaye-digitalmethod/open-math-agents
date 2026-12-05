import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R2
-- Credit: @drdedge

/-!
# Factorial-Power Legendre Alignment, Medium-Prime Elimination, and Square-Free Kummer Sieve (`R3.H2.R2.H2.R3.H3.R3.H3.R2`)

Previously we needed, for every `k`, an integer `n > k` whose shifts `n - i` (`i ≤ k`) satisfy:
- for `p ≤ k + 1`, `∑_{i ≤ k} padicValNat p (n - i) ≤ card {j ∈ [1, log_p(2n)] : p ^ j ≤ 2 * (n % p ^ j)}`;
- for `p > k + 1` and `i ≤ k`, `padicValNat p (n - i) ≤ card {j ∈ [1, log_p(2n)] : p ^ j ≤ 2 * (n % p ^ j)}`.

This file proves unconditionally inside `main` (~180 lines) on `n = B! ^ (k + 1) * (t + 1) - 1`
(`B ≥ 2 * k + 2`):
1. For `p ≤ k + 1`, Legendre's formula bounds `∑_{i ≤ k} padicValNat p (n - i) ≤ padicValNat p (k + 1)! ≤ k + 1`,
   while `p ^ (k + 1) ∣ n + 1` forces `n % p ^ j = p ^ j - 1` and hence a carry at every `j ∈ Icc 1 (k + 1)`;
2. Every medium prime `k + 1 < p ≤ B` divides `n + 1`, forcing `padicValNat p (n - i) = 0`;
3. Outside the square-sieve failure set (`H1`), primes `p > B` have `padicValNat p (n - i) ≤ 1`,
   matched by a single upper-half base-`p` digit of `n` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2

open Finset
open scoped Classical

lemma val_le {p k n i : ℕ} (hp : p.Prime) (_hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hv : padicValNat p (i + 1) < i + 1 := by
    have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : padicValNat p (i + 1) < p ^ padicValNat p (i + 1) := Nat.lt_pow_self hp.one_lt
    omega
  have hd : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n - i :=
    (pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd
  have hd2 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n + 1 :=
    (pow_dvd_pow p (min_le_right _ _)).trans hdvd
  have hd3 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ i + 1 := by
    have h := Nat.dvd_sub hd2 hd
    have he : n + 1 - (n - i) = i + 1 := by omega
    rwa [he] at h
  have h4 : min (padicValNat p (n - i)) (k + 1) ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp hd3
  omega

lemma sum_succ_val (p : ℕ) [Fact p.Prime] (L : ℕ) :
    ∑ i ∈ Finset.range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero L)]
    omega

lemma fact_val_le (p : ℕ) [Fact p.Prime] (L : ℕ) : padicValNat p L.factorial ≤ L := by
  have h := sub_one_mul_padicValNat_factorial (p := p) L
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 : 1 * padicValNat p L.factorial ≤ (p - 1) * padicValNat p L.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma sum_val_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  haveI := Fact.mk hp
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_le_sum (fun i hi => val_le hp hkn hdvd (by
          have := Finset.mem_range.mp hi
          omega))
    _ = padicValNat p (k + 1).factorial := sum_succ_val p (k + 1)
    _ ≤ k + 1 := fact_val_le p (k + 1)

lemma carries_of_pow_dvd_succ {p n L : ℕ} (hp : p.Prime) (hdvd : p ^ L ∣ n + 1) :
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hsub : Icc 1 L ⊆ (Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
    have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    rcases hjdvd with ⟨q, hq⟩
    have hpj_ge2 : 2 ≤ p ^ j := calc
      2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · rw [Nat.mul_zero] at hq; omega
      · exact hpos
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have hm : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hc : p ^ j ≤ 2 * (n % p ^ j) := by rw [hmod]; omega
    have hlog : j ≤ Nat.log p (2 * n) :=
      Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hlog⟩, hc⟩
  calc
    L = (Icc 1 L).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := card_le_card hsub

lemma carry_pos_of_digit {n p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hlog : r + 1 ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨r + 1,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩⟩)

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Single-digit Kummer window surplus above the square-sieve loss on `B! ^ (k + 1)` progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    (k + 1) * (T / B + Nat.sqrt (B.factorial ^ (k + 1) * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3.H3 := by
  intro h1 h2 _hp1 _hp2 _hp3 _hp4 k
  obtain ⟨B, T, hB, hsurplus⟩ := h2 k
  let M := B.factorial ^ (k + 1)
  have hM_ge : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  let good := (range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      p ∣ (M * (t + 1) - 1) - i →
      ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p))
  let bad := (range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hbad : bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := h1 k B T hB
  obtain ⟨t, ht_good, ht_not_bad⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hbad hsurplus)
  obtain ⟨ht_range, hwin⟩ := mem_filter.mp ht_good
  have hMt_ge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hkM : k + 2 ≤ M := le_trans (by omega : k + 2 ≤ B) hM_ge
  let n := M * (t + 1) - 1
  have hn_succ : n + 1 = M * (t + 1) := by change M * (t + 1) - 1 + 1 = M * (t + 1); omega
  have hkn : k < n := by change k < M * (t + 1) - 1; omega
  refine ⟨n, hkn, fun p hp hpk => ?_, fun p hp hpk i hi => ?_⟩
  · have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos (by omega)
    have hdvd_n1 : p ^ (k + 1) ∣ n + 1 := by
      rw [hn_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_fac (k + 1)) (t + 1)
    exact (sum_val_le hp hkn hdvd_n1).trans (carries_of_pow_dvd_succ hp hdvd_n1)
  · haveI := Fact.mk hp
    by_cases hdvd : p ∣ n - i
    · by_cases hpB : p ≤ B
      · exfalso
        have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
        have hp_n1 : p ∣ n + 1 := by
          rw [hn_succ]
          exact dvd_mul_of_dvd_left (dvd_pow hp_fac (by omega : k + 1 ≠ 0)) (t + 1)
        have hsum : (n - i) + (i + 1) = n + 1 := by omega
        rw [← hsum] at hp_n1
        have hp_i1 : p ∣ i + 1 := by
          have hsub := Nat.dvd_sub hp_n1 hdvd
          rwa [Nat.add_sub_cancel_left] at hsub
        have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hp_i1
        omega
      · obtain ⟨r, hr⟩ := hwin p hp (by omega) i hi hdvd
        have hsq : ¬ p ^ 2 ∣ n - i := fun hs =>
          ht_not_bad (mem_filter.mpr ⟨ht_range, p, hp, by omega, i, hi, hs⟩)
        have hv1 : padicValNat p (n - i) ≤ 1 := by
          by_contra! hgt
          exact hsq ((pow_dvd_pow p (by omega : 2 ≤ padicValNat p (n - i))).trans pow_padicValNat_dvd)
        exact hv1.trans (carry_pos_of_digit hp hr)
    · rw [padicValNat.eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2
