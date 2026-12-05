import Mathlib

/-!
# A304524 conjecture: maximal residue of primes in the 3x+1 problem

Source: https://oeis.org/A304524

Credit: @max-otc

Claim: for every prime p, res(p) < res(993) = 2^61/(3^32*993), where
res(n) = 2^h(n) / (n * 3^t(n)), h(n) is the number of halving steps and t(n) the number of tripling steps for n to reach 1 under the 3x+1 map.
Conventions: the orbit is stopped at the first time T with iterate T n = 1. The statement quantifies over all such T, so it is only about primes whose orbit reaches 1 (as for A006666, where -1 marks 'never').
Not stated here: that the Collatz conjecture holds, and the sequence A304524 itself (record-setting primes) and its finiteness.
-/

namespace OMA.S_oeis_a304524

/-- One step of the 3x+1 map. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of halving steps among the first T steps from n. -/
def halvings (n T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun i => (collatzStep^[i] n) % 2 = 0)).card

/-- Number of tripling steps among the first T steps from n. -/
def triplings (n T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun i => (collatzStep^[i] n) % 2 = 1)).card

/-- The residue 2^h / (n * 3^t) after T steps. -/
noncomputable def res (n T : ℕ) : ℝ :=
  (2 : ℝ) ^ halvings n T / ((n : ℝ) * (3 : ℝ) ^ triplings n T)

theorem main : ∀ p : ℕ, p.Prime → ∀ T : ℕ, collatzStep^[T] p = 1 →
    (∀ i < T, collatzStep^[i] p ≠ 1) →
    res p T < (2 : ℝ) ^ 61 / ((3 : ℝ) ^ 32 * 993) := by
  sorry

end OMA.S_oeis_a304524
