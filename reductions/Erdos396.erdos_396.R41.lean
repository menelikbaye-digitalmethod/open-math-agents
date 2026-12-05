import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R41 of Erdős Problem 396

/-!
# Hensel Periodic Falling-Factorial Invariance and Exact `(k + 1)!` Minimum Attainment (`R41`)

We reduce Erdős Problem 396 via **Hensel's `p ^ L`-periodic valuation invariance law** for falling
factorials and **exact attainment of the global `((k + 1)!).factorization p` lower bound** along the
CRT congruence `n % p ^ L = k + 1`:

1. **Ultrametric Shift Law, Hensel Falling-Factorial Periodicity, & `(k + 1)!` Minimum (`H1`)**:
   - **(Ultrametric Shift Valuation Invariance)**: for every prime `p` and all `L, q, u : ℕ` with
     `0 < u` and `u < p ^ L`, `u.factorization p < L` and
     `(p ^ L * q + u).factorization p = u.factorization p`;
   - **(Hensel Periodic Falling-Factorial Invariance)**: for every prime `p` and all `k, L, q, m : ℕ`
     with `k < m` and `m < p ^ L`,
     `((p ^ L * q + m).descFactorial (k + 1)).factorization p = (m.descFactorial (k + 1)).factorization p`
     (completely independent of the quotient `q`);
   - **(Global `(k + 1)!` Lower Bound & Exact Attainment at `n % p ^ L = k + 1`)**: for all `k < n`
     and `p : ℕ`, `((k + 1).factorial).factorization p ≤ (n.descFactorial (k + 1)).factorization p`,
     with **equality** whenever `p.Prime`, `k + 1 < p ^ L`, and `n % p ^ L = k + 1`; hence
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds whenever every prime divisor `p` either lies in
     the minimal Hensel residue class `n % p ^ L = k + 1` (`k + 1 < p ^ L`) with
     `((k + 1).factorial).factorization p ≤ (n.centralBinom).factorization p` or satisfies direct
     valuation dominance.
2. **Hensel Minimal-Residue Core (`main`)**:
   via `H1`, any prime `p ≤ k` placed in `n ≡ k + 1 (mod p ^ L)` has zero binomial excess
   `(n.choose (k + 1)).factorization p = 0` and requires only `((k + 1).factorial).factorization p`
   Kummer carries in `n.centralBinom`.
-/

namespace OMA.R_Erdos396_erdos_396_R41

/-- Ultrametric shift valuation invariance, Hensel `p ^ L`-periodic falling-factorial invariance,
global `(k + 1)!` valuation lower bound, exact attainment at `n % p ^ L = k + 1`, and divisibility
sufficiency. -/
def H1 : Prop :=
  (∀ p L q u : ℕ, p.Prime → 0 < u → u < p ^ L →
    u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p) ∧
  (∀ p k L q m : ℕ, p.Prime → k < m → m < p ^ L →
    ((p ^ L * q + m).descFactorial (k + 1)).factorization p =
      (m.descFactorial (k + 1)).factorization p) ∧
  (∀ k n : ℕ, k < n →
    (∀ p : ℕ, ((k + 1).factorial).factorization p ≤ (n.descFactorial (k + 1)).factorization p) ∧
    (∀ p L : ℕ, p.Prime → k + 1 < p ^ L → n % p ^ L = k + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) ∧
    ((∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∃ L : ℕ, k + 1 < p ^ L ∧ n % p ^ L = k + 1 ∧
          ((k + 1).factorial).factorization p ≤ (n.centralBinom).factorization p) ∨
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) →
      n.descFactorial (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` where every prime dividing `n.descFactorial (k + 1)` either attains
the minimal `(k + 1)!` valuation via `n % p ^ L = k + 1` (`k + 1 < p ^ L`) or satisfies direct
central-binomial valuation dominance. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      (∃ L : ℕ, k + 1 < p ^ L ∧ n % p ^ L = k + 1 ∧
        ((k + 1).factorial).factorization p ≤ (n.centralBinom).factorization p) ∨
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_min⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_min k n hkn).2.2 hcond⟩

end OMA.R_Erdos396_erdos_396_R41
