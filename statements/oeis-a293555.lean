import Mathlib

/-!
# OEIS A293555: indices of records in A243822

Source: https://oeis.org/A293555
Credit: Sudharsan Rajendiran

A293555 lists the indices of records in A243822, where A243822(n) is the number of `k < n` such
that `rad(k)` divides `n` but `k` does not divide `n`. A244052 lists the positions of records in
A010846, where A010846(n) is the number of numbers `k ≤ n` whose set of prime factors is a subset
of the set of prime factors of `n`. Michael De Vlieger conjectured (Nov 17 2017): all terms `a(n)`
with `n > 92` also appear in A244052, and all terms in A244052 greater than `a(92) = 6276270`
appear in A293555. Both sequences are strictly increasing and the entry gives `a(92) = 6276270`,
so the terms with `n > 92` are exactly the terms greater than `6276270`; we state the conjecture
in that form.

Conventions: `k` ranges over positive integers; `rad k` is the product of the prime factors of
`k`. A record position of `f` is an `m ≥ 1` with `f k < f m` for all `1 ≤ k < m` (so `1` is
always one, matching both entries).
-/

namespace OMA.S_oeis_a293555

/-- The radical of `k`: the product of its distinct prime factors. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- A243822(n): the number of `1 ≤ k < n` with `rad k ∣ n` and `¬ k ∣ n`. -/
def A243822 (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun k => rad k ∣ n ∧ ¬ k ∣ n)).card

/-- A010846(n): the number of `1 ≤ k ≤ n` whose prime factors are all prime factors of `n`. -/
def A010846 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => k.primeFactors ⊆ n.primeFactors)).card

/-- `m` is a position of a record of `f` (for sequences with offset `1`). -/
def IsRecord (f : ℕ → ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k, 1 ≤ k → k < m → f k < f m

theorem main :
    (∀ m, 6276270 < m → IsRecord A243822 m → IsRecord A010846 m) ∧
      (∀ m, 6276270 < m → IsRecord A010846 m → IsRecord A243822 m) := by
  sorry

end OMA.S_oeis_a293555
