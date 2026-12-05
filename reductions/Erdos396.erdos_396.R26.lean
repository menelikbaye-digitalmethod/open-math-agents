import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R26 of Erdős Problem 396

/-!
# Kummer Half-Interval Carry Count and Base-`p` Digit-Sum Duality (`R26`)

We reformulate and reduce Erdős Problem 396 completely free of factorials and `p`-adic valuations
via Kummer's half-interval carry-counting law and Legendre's base-`p` digit-sum identity:

1. **Kummer Half-Interval Carries, Quotient-Jump Sums, & Base-`p` Digit-Sum Equivalence (`H1`)**:
   for all `k < n` and every prime `p`, setting `b = Nat.log p (2 * n) + 1`:
   - **(Kummer Half-Interval Carry Count)**:
     `(n.centralBinom).factorization p =
       ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card`,
   - **(Legendre Quotient-Jump Sum)**:
     `(n.descFactorial (k + 1)).factorization p =
       ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i)`,
   - **(Exact `(p - 1)` Base-`p` Digit-Sum Duality)**:
     `(p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum = 2 * (p.digits n).sum`
     and
     `(p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
       (k + 1) + (p.digits (n - (k + 1))).sum`,
   - **(Pure Base-`p` Digit-Sum Divisibility Equivalence)**:
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔
       ∀ p : ℕ, p.Prime →
         (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum`.
2. **Unconditional `p > n` Digit-Sum Subadditivity & `p ≤ n` Digit-Sum Core (`main`)**:
   for every prime `p > n`, single-digit evaluation `(p.digits n).sum = n` and
   `(p.digits (n - (k + 1))).sum = n - (k + 1)` together with `(p.digits (2 * n)).sum ≤ 2 * n`
   discharge the inequality unconditionally, reducing Erdős Problem 396 strictly to primes `p ≤ n`
   in the pure base-`p` digit-sum inequality.
-/

namespace OMA.R_Erdos396_erdos_396_R26

open Finset
open scoped BigOperators

/-- Kummer half-interval carry count, Legendre quotient-jump sum, `(p - 1)` base-`p` digit-sum
identities, and exact base-`p` digit-sum characterization of `n.descFactorial (k + 1) ∣ n.centralBinom`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (∀ p : ℕ, p.Prime →
      (n.centralBinom).factorization p =
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun i => p ^ i ≤ 2 * (n % p ^ i))).card ∧
      (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) ∧
      (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum ∧
      (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime →
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum)

/-- Pure base-`p` digit-sum dominance core restricted to primes `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum

lemma digit_sum_of_lt {p x : ℕ} (hxp : x < p) : (p.digits x).sum = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Nat.digits_of_lt p x hx hxp]
    simp

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h_le_n⟩ := h2 k
  refine ⟨n, (h1 k n hkn).2.mpr fun p hp => ?_⟩
  by_cases hple : p ≤ n
  · exact h_le_n p hp hple
  · push Not at hple
    have hdn : (p.digits n).sum = n := digit_sum_of_lt hple
    have hdm : (p.digits (n - (k + 1))).sum = n - (k + 1) := digit_sum_of_lt (by omega)
    have hd2n : (p.digits (2 * n)).sum ≤ 2 * n := Nat.digit_sum_le p (2 * n)
    omega

end OMA.R_Erdos396_erdos_396_R26
