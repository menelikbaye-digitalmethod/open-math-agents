import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R43 of Erdős Problem 396

/-!
# Fine–Kummer Small-Digit Carry-Free Horizon and `p ^ (L + v_p) ≤ 2n` Exponential Ceiling (`R43`)

We reduce Erdős Problem 396 via **Fine's 1947 small-digit carry-free law** (`2 * d_m < p` for
`0 ≤ m < L` eliminates all carries in the bottom `L` base-`p` places) and the resulting
**`p ^ (L + v_p) ≤ 2 * n` exponential scale ceiling**:

1. **Small-Digit Carry-Free Horizon, Fine's Coprimality Law, & `p ^ (L + v_p) ≤ 2n` (`H1`)**:
   - **(Small-Digit Carry-Free Horizon)**: for every prime `p` and all `n, L : ℕ`, if every bottom
     base-`p` digit `(n / p ^ m) % p` (`m < L`) satisfies `2 * ((n / p ^ m) % p) < p`, then
     `∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j` and
     `(n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L`;
   - **(Fine's 1947 All-Small-Digit Coprimality Theorem)**: if `2 * n < p ^ L` and
     `∀ m < L, 2 * ((n / p ^ m) % p) < p`, then `(n.centralBinom).factorization p = 0`
     (`¬ p ∣ n.centralBinom`);
   - **(Exponential Scale Ceiling Under Divisibility)**: for all `k < n`, whenever
     `n.descFactorial (k + 1) ∣ n.centralBinom`, every prime `p ∣ n.descFactorial (k + 1)` and every
     carry-free prefix length `L` (`∀ m < L, 2 * ((n / p ^ m) % p) < p`) satisfy
     `p ^ (L + (n.descFactorial (k + 1)).factorization p) ≤ 2 * n`.
2. **Fine–Kummer Scale-Constrained Core (`main`)**:
   reduces `Erdos396.erdos_396` to `n > k` simultaneously satisfying divisibility and the
   Fine–Kummer small-digit prefix obstruction.
-/

namespace OMA.R_Erdos396_erdos_396_R43

open Finset

/-- Fine–Kummer small-digit carry-free horizon bound, all-small-digit coprimality (`¬ p ∣ C(2n, n)`),
and `p ^ (L + v_p) ≤ 2 * n` exponential ceiling under `n.descFactorial (k + 1) ∣ n.centralBinom`. -/
def H1 : Prop :=
  (∀ p n L : ℕ, p.Prime →
    (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
    (∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j) ∧
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L ∧
    (2 * n < p ^ L → ¬ p ∣ n.centralBinom)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p L : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
        p ^ (L + (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) ∧
      n.descFactorial (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` satisfying `n.descFactorial (k + 1) ∣ n.centralBinom` together with
the Fine–Kummer `p ^ (L + v_p) ≤ 2 * n` small-digit prefix ceiling. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p L : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
      p ^ (L + (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) ∧
    n.descFactorial (k + 1) ∣ n.centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr hcond⟩

end OMA.R_Erdos396_erdos_396_R43
