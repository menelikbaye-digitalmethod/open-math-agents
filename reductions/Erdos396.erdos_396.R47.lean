import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R47 of Erdős Problem 396

/-!
# Sylvester–Erdős Apex-Elimination Law and Exact Two-Factorial Valuation Formula (`R47`)

We reduce Erdős Problem 396 via **Erdős's 1934 Sylvester–Schur apex-elimination lemma**, the
**universal prime-power excess bound `p ^ (v_p - v_p(k!)) ≤ n`**, and the **exact two-factorial /
binomial valuation decomposition above `k`**:

1. **Apex Attainment, Two-Factorial Ceiling, & Exact Decomposition Above `k` (`H1`)**:
   for every prime `p` and all `k < n`, with maximum block valuation
   `r = (Finset.range (k + 1)).sup (fun i => (n - i).factorization p)`:
   - **(Apex Attainment, Two-Factorial Ceiling, & Excess Bound `p ^ (v_p - v_p(k!)) ≤ n`)**:
     there exists `i₀ ∈ Finset.range (k + 1)` such that `(n - i₀).factorization p = r`,
     `(n.descFactorial (k + 1)).factorization p ≤ r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p`,
     `(n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p`, and
     `p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n`;
   - **(Unique Apex & Exact Binomial Identity for `k < p ^ r`)**:
     whenever `k < p ^ r`, that apex `i₀ ∈ Finset.range (k + 1)` is unique
     (`∀ i ∈ Finset.range (k + 1), (n - i).factorization p = r → i = i₀`),
     `(n.descFactorial (k + 1)).factorization p = r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p`,
     and `(n.descFactorial (k + 1)).factorization p + (k.choose i₀).factorization p = r + (k.factorial).factorization p`;
   - **(Sylvester–Erdős Divisibility Equivalence)**:
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if** every prime divisor of
     `n.descFactorial (k + 1)` obeys `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`
     together with `p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n`.
2. **Sylvester–Erdős Apex-Elimination Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to the apex-elimination core `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R47

open Finset

/-- Erdős's 1934 Sylvester–Schur apex-elimination ceiling, universal excess bound
`p ^ (v_p - v_p(k!)) ≤ n`, and exact two-factorial / binomial valuation formula when `k < p ^ r`. -/
def H1 : Prop :=
  (∀ p k n : ℕ, p.Prime → k < n →
    let r := (Finset.range (k + 1)).sup (fun i => (n - i).factorization p)
    p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
    ∃ i₀ ∈ Finset.range (k + 1),
      (n - i₀).factorization p = r ∧
      (n.descFactorial (k + 1)).factorization p ≤
        r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
      (n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p ∧
      (k < p ^ r →
        (∀ i ∈ Finset.range (k + 1), (n - i).factorization p = r → i = i₀) ∧
        (n.descFactorial (k + 1)).factorization p =
          r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
        (n.descFactorial (k + 1)).factorization p + (k.choose i₀).factorization p =
          r + (k.factorial).factorization p)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p)))

/-- Core: existence of `n > k` satisfying central-binomial valuation dominance alongside the
Sylvester–Erdős prime-power excess bound `p ^ (v_p - v_p(k!)) ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr hcond⟩

end OMA.R_Erdos396_erdos_396_R47
