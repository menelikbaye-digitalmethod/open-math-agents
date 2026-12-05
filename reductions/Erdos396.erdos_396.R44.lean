import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R44 of Erdős Problem 396

/-!
# Erdős–Graham Zero-Tail Valuation Split and `p ^ (2 * v_p(n) + v_p(k!)) ≤ 2n` Penalty (`R44`)

We reduce Erdős Problem 396 via the **Erdős–Graham zero-tail falling-factorial valuation split**
whenever `k < p ^ n.factorization p`, **exact `p`-free quotient reduction** of `n.centralBinom`,
and the **sharp quadratic-factorial prime-power penalty**:

1. **Zero-Tail Falling-Factorial Split, `p`-Free Quotient Law, & Penalty Ceiling (`H1`)**:
   for every prime `p` and all `k < n`:
   - **(Exact `p`-Free Central-Binomial Quotient Reduction)**:
     `(n.centralBinom).factorization p = ((n / p ^ n.factorization p).centralBinom).factorization p`;
   - **(Zero-Tail Falling-Factorial Valuation Formula)**: whenever `k < p ^ n.factorization p`
     (including every prime `p > k` dividing `n`),
     `(n.descFactorial (k + 1)).factorization p = n.factorization p + (k.factorial).factorization p`;
   - **(Sharp Zero-Tail Exponential Penalty)**: whenever `n.descFactorial (k + 1) ∣ n.centralBinom`
     and `k < p ^ n.factorization p`, one has
     `p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n`.
2. **Zero-Tail Constrained Core (`main`)**:
   reduces `Erdos396.erdos_396` to `n > k` simultaneously satisfying divisibility and the zero-tail
   prime-power penalty `p ^ (2 * v_p(n) + v_p(k!)) ≤ 2 * n`.
-/

namespace OMA.R_Erdos396_erdos_396_R44

/-- Exact `p`-free central-binomial quotient reduction, zero-tail falling-factorial valuation split
for `k < p ^ n.factorization p`, and sharp `p ^ (2 * v_p(n) + v_p(k!)) ≤ 2 * n` penalty under
`n.descFactorial (k + 1) ∣ n.centralBinom`. -/
def H1 : Prop :=
  (∀ p k n : ℕ, p.Prime → k < n →
    (n.centralBinom).factorization p =
      ((n / p ^ n.factorization p).centralBinom).factorization p ∧
    (k < p ^ n.factorization p →
      (n.descFactorial (k + 1)).factorization p =
        n.factorization p + (k.factorial).factorization p)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
        p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n) ∧
      n.descFactorial (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` satisfying `n.descFactorial (k + 1) ∣ n.centralBinom` together with
the Erdős–Graham zero-tail penalty `p ^ (2 * v_p(n) + v_p(k!)) ≤ 2 * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
      p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n) ∧
    n.descFactorial (k + 1) ∣ n.centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr hcond⟩

end OMA.R_Erdos396_erdos_396_R44
