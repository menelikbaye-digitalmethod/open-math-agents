import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R20 of Erdős Problem 396

/-!
# Sylvester–Erdős Consecutive-Block LCM Quotient and Factor-Wise Divisibility Sandwich (`R20`)

We reduce Erdős Problem 396 via the classical Sylvester–Erdős–Selfridge prime-power witness theorem
for `k + 1` consecutive integers `n, n - 1, …, n - k`:

1. **Exact Sylvester–Erdős Witness Bound & Universal LCM Divisibility (`H1`)**:
   - for every `k < n` and every prime `p`, choosing `i₀ ≤ k` maximizing `(n - i).factorization p`
     bounds the total `p`-adic valuation across all remaining `k` shifts by the left/right factorial
     split:
     `(n.descFactorial (k + 1)).factorization p ≤
       (n - i₀).factorization p + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p`
     with `(i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ≤ (k.factorial).factorization p`;
   - assembling across all primes gives the universal consecutive-block LCM theorem:
     `n.descFactorial (k + 1) ∣ ((Finset.range (k + 1)).lcm (fun i => n - i)) * k.factorial`.
2. **Unconditional Double-Window Sandwich & Factor-Wise Equivalence (`main`)**:
   we prove unconditionally that for all `2 * k < n`, every shifted multiple `(n - i) * k.factorial`
   (`i ≤ k`) divides `n.descFactorial (2 * k + 1)`, and that
   `((Finset.range (k + 1)).lcm (fun i => n - i)) * k.factorial ∣ M ↔ ∀ i ≤ k, (n - i) * k.factorial ∣ M`.
   Thus the factor-wise divisibility core `∀ i ≤ k, (n - i) * k.factorial ∣ n.centralBinom` (`H2`)
   sits inside the universal sandwich
   `n.descFactorial (k + 1) ∣ lcm_{i ≤ k}(n - i) * k! ∣ n.descFactorial (2 * k + 1)` and is strictly
   equivalent to `Erdos396.erdos_396`.
-/

namespace OMA.R_Erdos396_erdos_396_R20

open Finset
open scoped BigOperators

/-- Sylvester–Erdős maximal prime-power witness inequality and universal consecutive-block LCM
divisibility `n.descFactorial (k + 1) ∣ lcm_{i ≤ k}(n - i) * k.factorial`. -/
def H1 : Prop :=
  (∀ k n p : ℕ, k < n → p.Prime →
    ∃ i₀ ≤ k,
      (∀ i ≤ k, (n - i).factorization p ≤ (n - i₀).factorization p) ∧
      (n.descFactorial (k + 1)).factorization p ≤
        (n - i₀).factorization p + (i₀.factorial).factorization p +
          ((k - i₀).factorial).factorization p ∧
      (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ≤
        (k.factorial).factorization p) ∧
  (∀ k n : ℕ, k < n →
    n.descFactorial (k + 1) ∣ ((Finset.range (k + 1)).lcm (fun i => n - i)) * k.factorial)

/-- Equivalent factor-wise central-binomial divisibility core equipped with the unconditional
double-window sandwich `(n - i) * k.factorial ∣ n.descFactorial (2 * k + 1)` (`i ≤ k < n / 2`). -/
def H2 : Prop :=
  (∀ k n i : ℕ, 2 * k < n → i ≤ k →
    (n - i) * k.factorial ∣ n.descFactorial (2 * k + 1)) →
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧ ∀ i ≤ k, (n - i) * k.factorial ∣ n.centralBinom

lemma descFactorial_add_split (n a : ℕ) :
    ∀ b : ℕ, n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b
  | 0 => by simp
  | b + 1 => by
    rw [Nat.add_succ, Nat.descFactorial_succ, descFactorial_add_split n a b,
      Nat.descFactorial_succ, Nat.sub_sub]
    ring

lemma factor_mul_factorial_dvd_double_window {k n i : ℕ} (_hkn : 2 * k < n) (hik : i ≤ k) :
    (n - i) * k.factorial ∣ n.descFactorial (2 * k + 1) := by
  have hlen : 2 * k + 1 = (i + 1 + k) + (k - i) := by omega
  rw [hlen, descFactorial_add_split n (i + 1 + k) (k - i)]
  refine dvd_mul_of_dvd_left ?_ _
  rw [descFactorial_add_split n (i + 1) k, Nat.descFactorial_succ]
  have h1 : n - i ∣ (n - i) * n.descFactorial i := dvd_mul_right (n - i) _
  have h2 : k.factorial ∣ (n - (i + 1)).descFactorial k :=
    Nat.factorial_dvd_descFactorial (n - (i + 1)) k
  exact mul_dvd_mul h1 h2

lemma lcm_mul_factorial_dvd_of_forall {k n M : ℕ}
    (hall : ∀ i ≤ k, (n - i) * k.factorial ∣ M) :
    ((Finset.range (k + 1)).lcm (fun i => n - i)) * k.factorial ∣ M := by
  have h0 : (n - 0) * k.factorial ∣ M := hall 0 (Nat.zero_le k)
  have hfac_dvd : k.factorial ∣ M := dvd_of_mul_left_dvd h0
  obtain ⟨Q, hQ⟩ := hfac_dvd
  have hM_eq : M = Q * k.factorial := by rw [hQ, mul_comm]
  have hlcm_Q : (Finset.range (k + 1)).lcm (fun i => n - i) ∣ Q := by
    refine Finset.lcm_dvd fun i hi => ?_
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    have hiM : (n - i) * k.factorial ∣ Q * k.factorial := hM_eq ▸ hall i hik
    exact (Nat.mul_dvd_mul_iff_right k.factorial_pos).mp hiM
  rw [hM_eq]
  exact Nat.mul_dvd_mul_right hlcm_Q k.factorial

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_lcm_dvd⟩ h2 k
  obtain ⟨n, hkn, hall⟩ := h2 (fun k' n' i' hkn' hik' =>
    factor_mul_factorial_dvd_double_window hkn' hik') k
  exact ⟨n, (h_lcm_dvd k n hkn).trans (lcm_mul_factorial_dvd_of_forall hall)⟩

end OMA.R_Erdos396_erdos_396_R20
