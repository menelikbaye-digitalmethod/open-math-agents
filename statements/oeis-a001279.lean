import Mathlib

/-!
# Permutations with exactly 3 maximal nontrivial succession runs

Sources: https://oeis.org/A001279 and https://oeis.org/A136123.

Count adjacent pairs i,i+1 in that order. If gluing all selected bonds
leaves r blocks, n-r bonds were selected. Exactly 3 blocks must be
nontrivial, giving binomial(r,3) choices. The positive lengths of the
3 runs of bonds sum to n-r. Their 2 cuts correspond to a strict
chain of 2 intermediate integers between r and n. The 3 nested
sums in layers enumerate exactly these chains.

The r labeled blocks can be arranged in avoid(r,r-1) ways: each of the
remaining r-1 potential successor bonds must be absent. Inclusion-exclusion
for a forbidden bond subtracts the count obtained by gluing it; the
initial count with no forbidden bonds is the factorial. This independent
count also gives zeros below the original offset 6. The recurrence below
covers all indices with nonnegative lags, including the entire published
sequence wherever all its arguments are indexed.
-/

namespace OMA.S_oeis_a001279

def avoid : ℕ → ℕ → ℤ
  | r,0 => r.factorial
  | r,b+1 => avoid r b - avoid (r-1) b

def f (r : ℕ) : ℤ := (r.choose 3 : ℤ)*avoid r (r-1)

def layers : ℕ → ℕ → ℤ
  | 0,n => f n
  | t+1,n => ∑ r ∈ Finset.range n, layers t r

def a (n : ℕ) : ℤ := layers 3 n

theorem main : ∀ n : ℕ, 6≤n →
    (3*(-(n:ℤ)+6))*a n +
      (3*(n:ℤ)^2-23*(n:ℤ)+67)*a (n-1) +
      (5*(n:ℤ)^2-58*(n:ℤ)+179)*a (n-2) +
      ((n:ℤ)^2-51*(n:ℤ)+128)*a (n-3) +
      (-17*(n:ℤ)^2+183*(n:ℤ)-364)*a (n-4) +
      (-4*((n:ℤ)-4)*((n:ℤ)-11))*a (n-5) +
      (12*((n:ℤ)-4)*((n:ℤ)-5))*a (n-6) = 0 := by
  sorry

end OMA.S_oeis_a001279
