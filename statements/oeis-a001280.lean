import Mathlib

/-!
# Permutations with exactly 4 maximal nontrivial succession runs

Sources: https://oeis.org/A001280 and https://oeis.org/A136123.

Count adjacent pairs i,i+1 in that order. If gluing all selected bonds
leaves r blocks, n-r bonds were selected. Exactly 4 blocks must be
nontrivial, giving binomial(r,4) choices. The positive lengths of the
4 runs of bonds sum to n-r. Their 3 cuts correspond to a strict
chain of 3 intermediate integers between r and n. The 4 nested
sums in layers enumerate exactly these chains.

The r labeled blocks can be arranged in avoid(r,r-1) ways: each of the
remaining r-1 potential successor bonds must be absent. Inclusion-exclusion
for a forbidden bond subtracts the count obtained by gluing it; the
initial count with no forbidden bonds is the factorial. This independent
count also gives zeros below the original offset 8. The recurrence below
covers all indices with nonnegative lags, including the entire published
sequence wherever all its arguments are indexed.
-/

namespace OMA.S_oeis_a001280

def avoid : ℕ → ℕ → ℤ
  | r,0 => r.factorial
  | r,b+1 => avoid r b - avoid (r-1) b

def f (r : ℕ) : ℤ := (r.choose 4 : ℤ)*avoid r (r-1)

def layers : ℕ → ℕ → ℤ
  | 0,n => f n
  | t+1,n => ∑ r ∈ Finset.range n, layers t r

def a (n : ℕ) : ℤ := layers 4 n

theorem main : ∀ n : ℕ, 5≤n →
    (((n:ℤ)-8)*((n:ℤ)-9))*a n +
      (-((n:ℤ)-9)*((n:ℤ)^2-6*(n:ℤ)-2))*a (n-1) +
      (2*(n:ℤ)^3-33*(n:ℤ)^2+143*(n:ℤ)-118)*a (n-2) +
      (5*(n:ℤ)^2-27*(n:ℤ)+16)*a (n-3) +
      (-2*((n:ℤ)-5)*((n:ℤ)-3)*((n:ℤ)-4))*a (n-4) +
      (((n:ℤ)-5)*((n:ℤ)-3)*((n:ℤ)-4))*a (n-5) = 0 := by
  sorry

end OMA.S_oeis_a001280
