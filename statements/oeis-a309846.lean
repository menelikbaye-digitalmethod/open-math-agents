import Mathlib

/-!
# A309846: Degree-`n` `{0, 1}`-polynomials divisible by 4 at all integers

Source: https://oeis.org/A309846

`0, 0, 0, 0, 1, 2, 6, 10, 20, 32, 64, 120, 256, 512, 1056, 2080, 4160, 8192, 16384, 32640, …`
(offset `1`): `a(n)` is the number of degree-`n` polynomials `f` with all nonzero coefficients
equal to `1` such that `4 ∣ f(k)` for all integers `k`.

Conjecture (OEIS A309846): All terms are of the form `2^(n - 5)`, `2^k * (2^(n - k - 5) + 1)`, or
`2^k * (2^(n - k - 5) - 1)` for some value of `k`.

## Encoding

* `zeroOnePolys n` is the finite set of all degree-`n` polynomials `f : Polynomial ℤ` whose
  nonzero coefficients are all equal to `1` (namely `X ^ n + ∑ i ∈ S, X ^ i` for
  `S ⊆ Finset.range n`).
* `a n` (offset `1`) is the number of `f ∈ zeroOnePolys n` such that `∀ k : ℤ, 4 ∣ f.eval k`.
* `main` states the conjecture both in `ℕ` for all `n ≥ 5` (with `k : ℕ`, `k ≤ n - 5`) and in `ℚ`
  for all `n ≥ 1` (with `k : ℤ`, covering the initial zero terms `a(1) = … = a(4) = 0` via
  `k = n - 5`).
-/

namespace OMA.S_oeis_a309846

/-- The finite set of all degree-`n` polynomials over `ℤ` with all nonzero coefficients equal
to `1`. -/
noncomputable def zeroOnePolys (n : ℕ) : Finset (Polynomial ℤ) :=
  (Finset.range n).powerset.image fun S => Polynomial.X ^ n + ∑ i ∈ S, Polynomial.X ^ i

/-- A309846 (offset `1`): number of degree-`n` polynomials with all nonzero coefficients equal
to `1` such that `4 ∣ f(k)` for all integers `k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((zeroOnePolys n).filter (fun f => ∀ k : ℤ, (4 : ℤ) ∣ f.eval k)).card

theorem main :
    (∀ n : ℕ, 5 ≤ n →
      a n = 2 ^ (n - 5) ∨
      ∃ k : ℕ, k ≤ n - 5 ∧
        (a n = 2 ^ k * (2 ^ (n - k - 5) + 1) ∨
         a n = 2 ^ k * (2 ^ (n - k - 5) - 1))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 5) ∨
      ∃ k : ℤ,
        (a n : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ ((n : ℤ) - k - 5) + 1) ∨
        (a n : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ ((n : ℤ) - k - 5) - 1)) := by
  sorry

end OMA.S_oeis_a309846
