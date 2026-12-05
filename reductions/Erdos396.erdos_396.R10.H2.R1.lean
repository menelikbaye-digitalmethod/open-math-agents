import OMAReductions.R_Erdos396_erdos_396_R10
import Mathlib

-- Reduction Erdos396.erdos_396.R10.H2.R1 of step Erdos396.erdos_396.R10.H2

/-!
# Quadratic `√(2n)` Prime-Gap Sharpening and Base-`p` Kummer Carry Reduction

Reduces `Erdos396.erdos_396.R10.H2` (existence of `n > k` satisfying valuation bounds for
`p = 2 ∨ 3 * p ≤ 2 * n` and avoiding odd primes with `2 * n < 3 * p`) by establishing
unconditionally:

1. **Explicit base cases `k ≤ 1`**: `n = 2` satisfies `descFactorial 2 (k + 1) = 2 ∣ 6 = C(4, 2)`
   with no odd prime divisor, reducing the existence problem to `2 ≤ k`.
2. **Necessity and sufficiency of `√(2n)`-smoothness**: via Legendre's factorial valuation formula
   on `C(2n, n) * n! * n! = (2n)!`, any prime `p` with `2 * n < p ^ 2` and `2 * k < p` that
   divides some `n - j` (`j ≤ k`) forces `v_p(C(2n, n)) = 0`, sharpening Erdős's `(2n/3, n]`
   exclusion all the way down to `(√(2n), n]`. Conversely, avoiding all primes with `2 * n < p ^ 2`
   across `[n - k, n]` automatically clears both the `(2n/3, n]` gap and all valuations for
   `√(2n) < p ≤ 2n/3`.
3. **Intermediate-prime (`k + 1 < p ≤ √(2n)`) carry simplification**: for `k + 1 < p`,
   `v_p((k + 1)!) = 0` and `(k + 1) % p ^ i = k + 1` for every `i ≥ 1`, collapsing the
   base-`p` borrow condition `n % p ^ i < (k + 1) % p ^ i` to `n % p ^ i ≤ k`.

This splits `Erdos396.erdos_396.R10.H2` into:
- `H1`: standalone Kummer–Legendre carry transfer theorem comparing base-`p` borrows in
  `descFactorial n (k + 1)` against base-`p` doubling carries in `centralBinom n`;
- `H2`: sharpened `√(2n)`-smooth Kummer carry existence core for `k ≥ 2` over the quadratically
  smaller prime range `p ^ 2 ≤ 2 * n`.
-/

namespace OMA.R_Erdos396_erdos_396_R10_H2_R1

open Finset
open scoped BigOperators

/-- Kummer–Legendre carry criterion for `descFactorial n (k + 1)` vs. `centralBinom n`:
for every prime `p` and `k < n`, if `v_p((k + 1)!)` plus the base-`p` borrow count
`#{i ∈ Ico 1 (log_p n + 1) | n % p ^ i < (k + 1) % p ^ i}` does not exceed the base-`p`
doubling-carry count `#{i ∈ Ico 1 (log_p (2 * n) + 1) | p ^ i ≤ 2 * (n % p ^ i)}`, then
`(Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p`. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime →
    ((k + 1).factorial).factorization p +
      ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i)).card ≤
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card →
    (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

/-- Sharpened `√(2n)`-smooth Kummer carry existence core: for every `k ≥ 2`, there exists `n > k`
such that no prime `p` with `2 * n < p ^ 2` divides any `n - j` (`j ≤ k`), every small prime
`p ≤ k + 1` with `p ^ 2 ≤ 2 * n` satisfies the base-`p` Kummer carry bound, and every intermediate
prime `k + 1 < p` with `p ^ 2 ≤ 2 * n` satisfies the simplified carry bound
`#{i | n % p ^ i ≤ k} ≤ #{i | p ^ i ≤ 2 * (n % p ^ i)}`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ^ 2 ≤ 2 * n → p ≤ k + 1 →
      ((k + 1).factorial).factorization p +
        ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i)).card ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card) ∧
    (∀ p : ℕ, p.Prime → p ^ 2 ≤ 2 * n → k + 1 < p →
      ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i ≤ k)).card ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * n < p ^ 2 → ∀ j : ℕ, j ≤ k → ¬ p ∣ n - j)

lemma centralBinom_mul_factorial_sq (n : ℕ) :
    Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  simpa [show 2 * n - n = n by omega] using h

lemma centralBinom_factorization_eq_zero_of_sq_gt_of_dvd {k n p : ℕ}
    (hkn : k < n) (hp : p.Prime) (hsq : 2 * n < p ^ 2) (hkp : 2 * k < p)
    (hdvd : ∃ j : ℕ, j ≤ k ∧ p ∣ n - j) :
    (Nat.centralBinom n).factorization p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hlog2 : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  have hlog1 : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hv2 : padicValNat p (2 * n).factorial = (2 * n) / p := by
    rw [padicValNat_factorial hlog2]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, pow_one]
  have hv1 : padicValNat p n.factorial = n / p := by
    rw [padicValNat_factorial hlog1]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, pow_one]
  have hmul := centralBinom_mul_factorial_sq n
  have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hf_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hval_eq : padicValNat p (Nat.centralBinom n) +
      padicValNat p n.factorial + padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    rw [← hmul, padicValNat.mul (mul_ne_zero hcb_ne hf_ne) hf_ne,
      padicValNat.mul hcb_ne hf_ne]
  rw [hv1, hv2] at hval_eq
  obtain ⟨j, hjk, q, hq⟩ := hdvd
  have hn_eq : n = p * q + j := by omega
  have h2n_eq : 2 * n = p * (2 * q) + 2 * j := by rw [hn_eq]; ring
  have hdiv1 : n / p = q := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : (2 * n) / p = 2 * q := by
    rw [h2n_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  omega

lemma not_dvd_descFactorial_aux {n p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, (∀ j : ℕ, j < m → ¬ p ∣ n - j) → ¬ p ∣ Nat.descFactorial n m := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using hp.not_dvd_one
  | succ r ih =>
    intro hnot hdvd
    rw [Nat.descFactorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hnot r (Nat.lt_succ_self r) h1
    · exact ih (fun j hj => hnot j (Nat.lt_succ_of_lt hj)) h2

lemma not_dvd_descFactorial_of_forall_not_dvd {k n p : ℕ} (hp : p.Prime)
    (hnot : ∀ j : ℕ, j ≤ k → ¬ p ∣ n - j) :
    ¬ p ∣ Nat.descFactorial n (k + 1) :=
  not_dvd_descFactorial_aux hp (k + 1) (fun j hj => hnot j (Nat.lt_succ_iff.mp hj))

lemma factorial_factorization_eq_zero_of_lt {k p : ℕ} (hp : p.Prime) (hkp : k + 1 < p) :
    ((k + 1).factorial).factorization p = 0 := by
  have hnd : ¬ p ∣ (k + 1).factorial := by
    rw [hp.dvd_factorial]
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hnd

lemma intermediate_prime_filter_eq {k n p : ℕ} (hkp : k + 1 < p) :
    (Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i) =
      (Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i ≤ k) := by
  refine Finset.filter_congr fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hple : p ≤ p ^ i := Nat.le_self_pow (by omega) p
  have hmod : (k + 1) % p ^ i = k + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

lemma base_case_k_le_one {k : ℕ} (hk : k ≤ 1) :
    ∃ n : ℕ, k < n ∧
      (∀ p : ℕ, p.Prime → p = 2 ∨ 3 * p ≤ 2 * n →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) := by
  refine ⟨2, by omega, ?_, ?_⟩
  · have hdesc : Nat.descFactorial 2 (k + 1) = 2 := by
      interval_cases k <;> decide
    have hcb : Nat.centralBinom 2 = 6 := by decide
    intro p _ _
    rw [hdesc, hcb]
    exact (Nat.factorization_le_iff_dvd (by norm_num) (by norm_num)).mpr ⟨3, by norm_num⟩ p
  · have hdesc : Nat.descFactorial 2 (k + 1) = 2 := by
      interval_cases k <;> decide
    intro p _ hp3 _ hdvd
    rw [hdesc] at hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R10.H2 := by
  intro h1 h2 k
  by_cases hk2 : 2 ≤ k
  · obtain ⟨n, hkn, hsmall, hmid, hsmooth⟩ := h2 k hk2
    refine ⟨n, hkn, ?_, ?_⟩
    · intro p hp _
      by_cases hpsq : p ^ 2 ≤ 2 * n
      · by_cases hpk : p ≤ k + 1
        · exact h1 k n p hkn hp (hsmall p hp hpsq hpk)
        · have hkp : k + 1 < p := by omega
          have hcarry := hmid p hp hpsq hkp
          have hzero := factorial_factorization_eq_zero_of_lt hp hkp
          have hfilt := intermediate_prime_filter_eq (n := n) hkp
          apply h1 k n p hkn hp
          rw [hzero, zero_add, hfilt]
          exact hcarry
      · have hnd : ¬ p ∣ Nat.descFactorial n (k + 1) :=
          not_dvd_descFactorial_of_forall_not_dvd hp (hsmooth p hp (by omega))
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
    · intro p hp hp3 hgap
      have hsq : 2 * n < p ^ 2 := by nlinarith
      exact not_dvd_descFactorial_of_forall_not_dvd hp (hsmooth p hp hsq)
  · exact base_case_k_le_one (by omega)

end OMA.R_Erdos396_erdos_396_R10_H2_R1
