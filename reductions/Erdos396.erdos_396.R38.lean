import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R38 of Erdős Problem 396

/-!
# Kummer Block-Split Additivity (`2 * t < p ^ r`), Prime-Power Scaling Invariance, and Residue-Anchor Sieve (`R38`)

We reduce Erdős Problem 396 via **Kummer's exact base-`p ^ r` block-splitting additivity law** for
central binomial valuations whenever doubling the lower block `t = n % p ^ r` produces no carry
across the `p ^ r` boundary (`2 * t < p ^ r`):

1. **Block-Split Additivity, Prime-Power Scaling Invariance, & Anchored Floor (`H1`)**:
   - **(Exact Kummer Block-Split Additivity)**: for every prime `p` and all `r, q, t : ℕ` with
     `2 * t < p ^ r`,
     `((p ^ r * q + t).centralBinom).factorization p = (q.centralBinom).factorization p + (t.centralBinom).factorization p`;
   - **(Exact Prime-Power Scaling Invariance)**: for every prime `p` and all `r, q : ℕ`,
     `((p ^ r * q).centralBinom).factorization p = (q.centralBinom).factorization p`;
   - **(Residue-Anchored Uniform Carry Floor & Divisibility Equivalence)**: for all `n, p, r : ℕ`
     with `p.Prime` and `2 * (n % p ^ r) < p ^ r`,
     `((n % p ^ r).centralBinom).factorization p ≤ (n.centralBinom).factorization p`, so for all
     `k < n`, `n.descFactorial (k + 1) ∣ n.centralBinom` holds whenever every prime factor `p` of
     `n.descFactorial (k + 1)` either admits a carry-isolated modulus `p ^ r` (`2 * (n % p ^ r) < p ^ r`)
     whose remainder `n % p ^ r` supplies `(n.descFactorial (k + 1)).factorization p` carries on its
     own, or satisfies `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`.
2. **Block-Split Residue-Anchored Core (`main`)**:
   via `H1`, bounded/anchored primes can be paid purely through their residue `n % p ^ r`
   independently of the quotient `n / p ^ r`.
-/

namespace OMA.R_Erdos396_erdos_396_R38

/-- Exact Kummer base-`p ^ r` block-splitting additivity (`2 * t < p ^ r`), pure prime-power scaling
invariance (`t = 0`), and residue-anchored sufficiency for `n.descFactorial (k + 1) ∣ n.centralBinom`. -/
def H1 : Prop :=
  (∀ p r q t : ℕ, p.Prime → 2 * t < p ^ r →
    ((p ^ r * q + t).centralBinom).factorization p =
      (q.centralBinom).factorization p + (t.centralBinom).factorization p) ∧
  (∀ p r q : ℕ, p.Prime →
    ((p ^ r * q).centralBinom).factorization p = (q.centralBinom).factorization p) ∧
  (∀ k n : ℕ, k < n →
    ((∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∃ r : ℕ, 2 * (n % p ^ r) < p ^ r ∧
          (n.descFactorial (k + 1)).factorization p ≤
            ((n % p ^ r).centralBinom).factorization p) ∨
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) →
      n.descFactorial (k + 1) ∣ n.centralBinom))

/-- Residue-anchored core: existence of `n > k` where every prime dividing `n.descFactorial (k + 1)`
is paid either by an isolated lower base-`p ^ r` block (`2 * (n % p ^ r) < p ^ r`) or by full
central-binomial valuation dominance. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      (∃ r : ℕ, 2 * (n % p ^ r) < p ^ r ∧
        (n.descFactorial (k + 1)).factorization p ≤
          ((n % p ^ r).centralBinom).factorization p) ∨
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_suff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, h_suff k n hkn hcond⟩

end OMA.R_Erdos396_erdos_396_R38
