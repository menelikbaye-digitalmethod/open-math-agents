import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R2
-- Credit: @drdedge

/-!
# Explicit Constant-Exponent Factorial Alignment, Single-Hit Collapse, and Square-Free Kummer Sieve (`R3.H2.R1.H2.R2.H3.R2.H3.R2`)

Previously we needed, for each `k`, a cutoff `B`, an integer `n > k`, and exponents `L : ℕ → ℕ`
such that `p ^ L p ∣ n + 1` and `∑_{i ≤ k} padicValNat p (n - i) ≤ L p` for `p ≤ B`, while
`∑_{i ≤ k} padicValNat p (n - i) ≤ card {j ∈ [1, 2n] : p ^ j ≤ 2 * (n % p ^ j)}` for `p > B`.

This file proves unconditionally inside `main` (~180 lines) on `n = B! ^ (k + 1) * (t + 1) - 1`
(`B ≥ 2 * k + 2`) with the uniform exponent `L := fun _ => k + 1`:
1. Every prime `p ≤ B` divides `B!`, so `p ^ (k + 1) ∣ n + 1` and Legendre's bound gives
   `∑_{i ≤ k} padicValNat p (n - i) ≤ padicValNat p (k + 1)! ≤ k + 1 = L p`;
2. Every prime `p > B > k` divides at most one shift `n - i₀` in `range (k + 1)`, collapsing the
   sum over `range (k + 1)` to a single term `padicValNat p (n - i₀)`;
3. Outside the square-sieve failure set (`H1`), `padicValNat p (n - i₀) ≤ 1`, matched by a single
   upper-half base-`p` digit carry in `Ico 1 (2 * n + 1)` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R2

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

lemma single_hit_sum {p k n : ℕ} (hp : p.Prime) (hkp : k < p) (hkn : k < n) :
    (∀ i ∈ range (k + 1), ¬ p ∣ n - i) ∨
      ∃ i₀ ∈ range (k + 1), p ∣ n - i₀ ∧
        ∑ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (n - i₀) := by
  haveI := Fact.mk hp
  by_cases hex : ∃ i₀ ∈ range (k + 1), p ∣ n - i₀
  · right
    obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    refine ⟨i₀, hi₀, hdvd₀, ?_⟩
    rw [sum_eq_single i₀]
    · intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvd
      have hi_lt : i < k + 1 := mem_range.mp hi
      have hi₀_lt : i₀ < k + 1 := mem_range.mp hi₀
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · have hsub : p ∣ (n - i) - (n - i₀) := Nat.dvd_sub hdvd hdvd₀
        have heq : (n - i) - (n - i₀) = i₀ - i := by omega
        rw [heq] at hsub
        have hle := Nat.le_of_dvd (by omega) hsub
        omega
      · exact hne rfl
      · have hsub : p ∣ (n - i₀) - (n - i) := Nat.dvd_sub hdvd₀ hdvd
        have heq : (n - i₀) - (n - i) = i - i₀ := by omega
        rw [heq] at hsub
        have hle := Nat.le_of_dvd (by omega) hsub
        omega
    · intro hnot
      exact absurd hi₀ hnot
  · left
    push_neg at hex
    exact hex

lemma carry_ico_pos_of_digit {n p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    1 ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hpow_le : p ^ (r + 1) ≤ 2 * n :=
    hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hr_lt : r + 1 < p ^ (r + 1) := Nat.lt_pow_self hp.one_lt
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨r + 1,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩⟩)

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

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2.H3 := by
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
  refine ⟨B, n, hkn, fun _ => k + 1, fun p hp hpB => ?_, fun p hp hpB => ?_⟩
  · have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hdvd_n1 : p ^ (k + 1) ∣ n + 1 := by
      rw [hn_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_fac (k + 1)) (t + 1)
    exact ⟨hdvd_n1, sum_val_le hp hkn hdvd_n1⟩
  · haveI := Fact.mk hp
    rcases single_hit_sum hp (by omega : k < p) hkn with hnone | ⟨i₀, hi₀, hdvd₀, hsum_eq⟩
    · have hzero : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
        sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hnone i hi)
      rw [hzero]
      exact Nat.zero_le _
    · rw [hsum_eq]
      have hi₀_le : i₀ ≤ k := by have := mem_range.mp hi₀; omega
      obtain ⟨r, hr⟩ := hwin p hp hpB i₀ hi₀_le hdvd₀
      have hsq : ¬ p ^ 2 ∣ n - i₀ := fun hs =>
        ht_not_bad (mem_filter.mpr ⟨ht_range, p, hp, hpB, i₀, hi₀_le, hs⟩)
      have hv1 : padicValNat p (n - i₀) ≤ 1 := by
        by_contra! hgt
        exact hsq ((pow_dvd_pow p (by omega : 2 ≤ padicValNat p (n - i₀))).trans pow_padicValNat_dvd)
      exact hv1.trans (carry_ico_pos_of_digit hp hr)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R2
