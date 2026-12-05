import Mathlib

/-!
# A105750: real part of `Product_{k=0..n} (1 + k*i)`

Source: https://oeis.org/A105750 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`a(n)` is the real part of `Product_{k=0..n} (1 + k*i)`, `i = sqrt(-1)`. The product lies in the
Gaussian integers, so we compute it in `GaussianInt` (`ℤ[i]`) and take `.re`.

Conjecture (R. J. Mathar, May 23 2014):
`a(n) - 3*a(n-1) + (n^2-n+3)*a(n-2) + (-n^2+4*n-5)*a(n-3) = 0` for `n >= 3`.
We state it with `n` replaced by `n + 3`, so it covers all `n >= 3`. Peter Bala notes in the entry
that this recurrence follows from Moll's second-order recurrence, so this is a formalization of a
known result. Peter Bala's conjectures in the entry about which primes divide the terms are
not covered here (one of them uses a notion the entry calls not precisely defined).
-/

namespace OMA.S_oeis_a105750

/-- `a(n) = Re(Product_{k=0..n} (1 + k*i))`. -/
def a (n : ℕ) : ℤ := (∏ k ∈ Finset.range (n + 1), (⟨1, k⟩ : GaussianInt)).re

theorem main : ∀ n : ℕ,
    a (n + 3) - 3 * a (n + 2) + (((n : ℤ) + 3) ^ 2 - ((n : ℤ) + 3) + 3) * a (n + 1) +
      (-((n : ℤ) + 3) ^ 2 + 4 * ((n : ℤ) + 3) - 5) * a n = 0 := by
  sorry

end OMA.S_oeis_a105750
