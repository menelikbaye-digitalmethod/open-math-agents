import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Small primes via `n + 1 ≡ 0` for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2`

Primes `p ≤ k + 1` are removed from the open core by a congruence. `(k+1)! · C(n, k+1)` is the
falling factorial `n (n-1) ⋯ (n-k)`; if `p ^ (k + 1) ∣ n + 1`, then `v_p(n - i) = v_p(i + 1)` for
`i ≤ k`, so its `p`-adic valuation is `v_p((k + 1)!) ≤ k + 1` by Legendre. `H1` (unconditional):
`p ^ a ∣ n + 1` makes the low `a` base-`p` digits of `n` equal to `p - 1`, so Legendre's carry sum
for `C(2n, n)` is at least `a`.

`H2` is the remaining core: one `n` with `n + 1` divisible by `p ^ (k + 1)` for every small `p`
(a congruence condition, satisfiable by CRT) whose larger primes still satisfy the step's bounds.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1

open Finset

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

private lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma lt_two_pow_self_aux (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := lt_two_pow_self_aux (k + 1)
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

private lemma large_prime_sum_le {p k n B : ℕ} (hp : p.Prime)
    (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i : ℕ, i ≤ k → (n - i).factorization p ≤ B) :
    (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤ B := by
  by_cases hex : ∃ i ∈ Finset.range (k + 1), (n - i).factorization p ≠ 0
  · rcases hex with ⟨i0, hi0_mem, hi0_ne⟩
    have hi0_lt : i0 < k + 1 := Finset.mem_range.mp hi0_mem
    have hsingle : (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        (n - i0).factorization p := by
      refine Finset.sum_eq_single i0 ?_ ?_
      · intro j hj_mem hj_ne
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj_mem
        by_contra hj_nz
        have hd_i0 : p ^ 1 ∣ n - i0 :=
          (hp.pow_dvd_iff_le_factorization (show n - i0 ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_i0
        have hd_j : p ^ 1 ∣ n - j :=
          (hp.pow_dvd_iff_le_factorization (show n - j ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_j
        by_cases hlt : i0 < j
        · have hdiff : (n - j) + (j - i0) = n - i0 := by omega
          rw [← hdiff] at hd_i0
          have hd_sub : p ∣ j - i0 := (Nat.dvd_add_iff_right hd_j).mpr hd_i0
          have hple : p ≤ j - i0 := Nat.le_of_dvd (by omega) hd_sub
          omega
        · have hdiff : (n - i0) + (i0 - j) = n - j := by omega
          rw [← hdiff] at hd_j
          have hd_sub : p ∣ i0 - j := (Nat.dvd_add_iff_right hd_i0).mpr hd_j
          have hple : p ≤ i0 - j := Nat.le_of_dvd (by omega) hd_sub
          omega
      · intro hnot
        exact absurd hi0_mem hnot
    rw [hsingle]
    exact hB i0 (by omega)
  · have hzero : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 := by
      intro i hi
      by_contra hnz
      exact hex ⟨i, hi, hnz⟩
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le B

private lemma small_sum_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e]
  have hsum_eq :
      (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by
      rw [Finset.mem_range] at hi
      omega
    exact valuation_sub_eq_of_pow_dvd hp hik hkn hdvd
  rw [hsum_eq, ← factorial_factorization_eq_sum (k + 1) p]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))

private lemma large_sum_le {p k n B : ℕ} (hp : p.Prime) (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i : ℕ, i ≤ k → padicValNat p (n - i) ≤ B) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ B := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e] at hB ⊢
  exact large_prime_sum_le hp hpk hkn hB

/-- A prime power dividing `n + 1` lower-bounds Legendre's carry sum for `C(2n, n)`. -/
def H1 : Prop :=
  ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Remaining core: `n + 1` divisible by `p ^ (k + 1)` for all small `p`, larger primes bounded. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
          ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
            2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hsmall, hmid, hbig⟩ := h2 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, hmid, hbig⟩
  have hdv := hsmall p hp hpk
  have hkn' : k < n := by omega
  have e : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne',
      Finsupp.coe_add, Pi.add_apply]
  rw [e, descFactorial_factorization_eq_sum hkn p]
  have e2 : ∀ m : ℕ, m.factorization p = padicValNat p m := fun m => Nat.factorization_def m hp
  simp only [e2]
  exact (small_sum_le hp hkn' hdv).trans (h1 p (k + 1) n hp (by omega) hdv)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1
