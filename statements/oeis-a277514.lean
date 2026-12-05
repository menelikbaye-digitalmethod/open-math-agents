import Mathlib

/-!
# OEIS A277514: Primes with n balanced ternary digits of which 2k+1 are nonzero

Source: https://oeis.org/A277514
Credit: Sudharsan Rajendiran

T(n,k), for n ≥ 3 and 3 ≤ 2k+1 ≤ n, is the number of primes with n balanced ternary digits of
which exactly 2k+1 are nonzero. The entry reports no zero among the first 10^5 terms and states
the conjecture that all terms are greater than zero, or else there are infinitely many zero
terms. We state exactly this disjunction for the set of index pairs (n,k) with T(n,k) = 0.

Conventions: a positive number with n balanced ternary digits is written uniquely as
sum_{i < n} t_i 3^i with t_i ∈ {-1, 0, 1} and leading digit t_{n-1} = 1 (a positive number
has a positive leading trit), so T(n,k) counts digit vectors `t : Fin n → ℤ` with entries in
{-1, 0, 1}, top entry 1, exactly 2k+1 nonzero entries and prime value. The definition
reproduces the first 36 listed terms (rows n = 3..12, checked numerically).
-/

namespace OMA.S_oeis_a277514

/-- The value of a balanced ternary digit vector (least significant digit first). -/
def val {n : ℕ} (t : Fin n → ℤ) : ℤ := ∑ i, t i * 3 ^ i.val

/-- T(n,k): the number of primes with n balanced ternary digits, 2k+1 of them nonzero. -/
noncomputable def T (n k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)).filter fun t =>
    (∀ i : Fin n, i.val + 1 = n → t i = 1) ∧
    (Finset.univ.filter fun i => t i ≠ 0).card = 2 * k + 1 ∧
    (val t).natAbs.Prime).card

theorem main :
    {p : ℕ × ℕ | 3 ≤ 2 * p.2 + 1 ∧ 2 * p.2 + 1 ≤ p.1 ∧ T p.1 p.2 = 0} = ∅ ∨
    Set.Infinite {p : ℕ × ℕ | 3 ≤ 2 * p.2 + 1 ∧ 2 * p.2 + 1 ≤ p.1 ∧ T p.1 p.2 = 0} := by
  sorry

end OMA.S_oeis_a277514
