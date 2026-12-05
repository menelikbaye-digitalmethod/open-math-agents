import Mathlib

/-!
# A120629: Numbers k with property that -k is not a perfect power and the
# squarefree part of -k is not congruent to 1 modulo 4.

Source: https://oeis.org/A120629
Credit: @prbuckley

A comment of G. P. Michon (the author of the entry) records Artin's 1927 conjecture
on primitive roots, as modified by Dick Lehmer: these negative numbers (i.e. the integers
`-k` for k in the sequence) are primitive roots modulo each prime of a set whose density
among the primes equals Artin's constant (A005596).

Conventions:
- `-k` is a perfect power when `-k = n ^ m` for some `n : ℤ` and some `m > 1`. The
  examples `-32 = (-2)^5` and `-1 = (-1)^odd` are excluded this way.
- The squarefree part of a nonzero integer `a` is the unique squarefree integer `a₀`
  such that `a = a₀ * b^2` for some `b : ℤ`. The entry excludes those `-k` whose
  squarefree part is ≡ 1 (mod 4), e.g. `-3` and `-12` (both have squarefree part `-3`).
- `-k` is a primitive root modulo a prime `p` when the multiplicative order of `-k`
  in `(ℤ/pℤ)ˣ` is `p - 1` (so in particular `p` does not divide `k`).
- Artin's constant is `∏_{p prime} (1 - 1 / (p (p - 1)))` (A005596). The density of
  a set `S` of primes among all primes is the limit of `# (S ∩ {p < N}) / # {p < N}`
  as `N → ∞`.
- The companion sequence of positive integers with the same arithmetic conditions is
  A085397; it is not restated here.
-/

namespace OMA.S_oeis_a120629

/-- Membership in A120629: `-k` is not a perfect power, and the squarefree part of
`-k` is not congruent to 1 modulo 4. -/
def IsA120629 (k : ℕ) : Prop :=
  0 < k ∧
    (∀ n : ℤ, ∀ m : ℕ, 1 < m → (-k : ℤ) ≠ n ^ m) ∧
      ∃ a0 b : ℤ, (-k : ℤ) = a0 * b ^ 2 ∧ Squarefree a0 ∧ ¬ a0 ≡ 1 [ZMOD 4]

/-- Artin's constant (OEIS A005596). -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The integer `a` is a primitive root modulo the prime `p`. -/
def IsPrimitiveRootMod (a : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (a : ZMod p) = p - 1

/-- Number of primes strictly less than `N` at which `a` is a primitive root. -/
noncomputable def primitiveRootPrimeCount (a : ℤ) (N : ℕ) : ℕ :=
  open Classical in ((Finset.range N).filter (fun p => IsPrimitiveRootMod a p)).card

/-- Number of primes strictly less than `N`. -/
noncomputable def primeCountLt (N : ℕ) : ℕ :=
  open Classical in ((Finset.range N).filter Nat.Prime).card

/-- For every term `k` of A120629, the primes modulo which `-k` is a primitive root
have density equal to Artin's constant among all primes. -/
theorem main :
    ∀ k : ℕ, IsA120629 k →
      Filter.Tendsto
        (fun N : ℕ => (primitiveRootPrimeCount (-k : ℤ) N : ℝ) / (primeCountLt N : ℝ))
        Filter.atTop (nhds artinConstant) := by
  sorry

end OMA.S_oeis_a120629
