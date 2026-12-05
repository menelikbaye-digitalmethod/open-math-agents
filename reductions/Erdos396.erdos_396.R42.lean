import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R42 of Erdős Problem 396

/-!
# Shifted Base-`p` Digit-Run Carry Burst and Explicit CRT Progression Payment (`R42`)

We reduce Erdős Problem 396 via **Kummer's shifted internal digit-run carry burst law**
(`p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a → r ≤ (n.centralBinom).factorization p`) and the **explicit
single-congruence CRT progression** simultaneously minimizing falling-factorial valuation and
supplying all required central-binomial carries:

1. **Shifted Digit-Run Carry Burst & Simultaneous CRT Progression Payment (`H1`)**:
   - **(Shifted Digit-Run Carry Burst)**: for every prime `p` (including `p = 2`) and all
     `n, a, r : ℕ`, whenever `p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a` (all `r` base-`p` digits of `n`
     in `[a, a + r)` equal `p - 1`), every scale `j ∈ [a + 1, a + r]` produces a carry in `n + n`,
     forcing `r ≤ (n.centralBinom).factorization p`;
   - **(Explicit Single-Congruence CRT Payment)**: for every prime `p` and all `k, n, a : ℕ` with
     `k < n` and `k + 1 < p ^ a`, letting `v := ((k + 1).factorial).factorization p`, whenever
     `n % p ^ (a + v) = (p ^ v - 1) * p ^ a + (k + 1)`, one has BOTH
     `(n.descFactorial (k + 1)).factorization p = v` AND `v ≤ (n.centralBinom).factorization p`,
     hence `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`;
   - **(Divisibility Sufficiency)**: `n.descFactorial (k + 1) ∣ n.centralBinom` holds whenever every
     prime factor `p` either lies in such an explicit CRT progression or satisfies direct valuation
     dominance.
2. **Explicit CRT Progression Core (`main`)**:
   via `H1`, any finite family of primes is paid unconditionally by a single Chinese-Remainder
   congruence class.
-/

namespace OMA.R_Erdos396_erdos_396_R42

/-- Shifted internal base-`p` digit-run carry burst, simultaneous falling-factorial minimization
plus carry payment along `n % p ^ (a + v) = (p ^ v - 1) * p ^ a + (k + 1)`, and divisibility
sufficiency. -/
def H1 : Prop :=
  (∀ p n a r : ℕ, p.Prime → p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a →
    r ≤ (n.centralBinom).factorization p) ∧
  (∀ p k n a : ℕ, p.Prime → k < n → k + 1 < p ^ a →
    n % p ^ (a + ((k + 1).factorial).factorization p) =
      (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1) →
    (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p ∧
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
  (∀ k n : ℕ, k < n →
    ((∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∃ a : ℕ, k + 1 < p ^ a ∧
          n % p ^ (a + ((k + 1).factorial).factorization p) =
            (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∨
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) →
      n.descFactorial (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` where every prime dividing `n.descFactorial (k + 1)` either lies in
an explicit shifted digit-run CRT progression `n % p ^ (a + v) = (p ^ v - 1) * p ^ a + (k + 1)` or
satisfies direct central-binomial valuation dominance. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      (∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∨
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_suff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, h_suff k n hkn hcond⟩

end OMA.R_Erdos396_erdos_396_R42
