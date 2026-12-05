import Mathlib

/-!
# A179076: number of primes of the form k^2 + 1 less than n

Sequence A179076: `a(n)` is the number of primes of the form `k^2 + 1` that are
less than `n`. First values (n = 1, 2, ...):
0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, ...
For example, `a(3) = 1` (the prime `1^2 + 1 = 2`), `a(6) = 2` (the primes 2 and
`2^2 + 1 = 5`), `a(18) = 3` (the primes 2, 5 and `4^2 + 1 = 17`), and the first
`n` with `a(n) = 5` is `n = 102` (the primes 2, 5, 17, 37, 101).

Hardy and Littlewood conjectured (Conjecture E, 1923) that, asymptotically,
  a(n) ~ c * sqrt(n) / log n,
where `c` is the Hardy–Littlewood constant for the polynomial `n^2 + 1`,
  c = ∏_{p odd prime} (1 - (-1/p) / (p - 1)) ≈ 1.37281346...,
with `(-1/p)` the Legendre symbol. For an odd prime `p` this is `1` if
`p ≡ 1 (mod 4)` and `-1` if `p ≡ 3 (mod 4)`, so the local factor is
`(p - 2) / (p - 1)` for `p ≡ 1 (mod 4)` and `p / (p - 1)` for `p ≡ 3 (mod 4)`.

Whether there are infinitely many primes of the form `k^2 + 1` is Landau's
fourth problem (1912) and is open; the asymptotic above is a special case of
the Bateman–Horn conjecture.

References:
- OEIS A179076, https://oeis.org/A179076
- G. H. Hardy and J. E. Littlewood, "Some problems of 'Partitio numerorum';
  III: On the expression of a number as a sum of primes", Acta Math. 44 (1923).
- R. K. Guy, Unsolved Problems in Number Theory, 2nd ed., Springer, 1994, A1.

Source: https://oeis.org/A179076
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a179076

open Filter Topology

/-- A prime of the form `k^2 + 1`: `p` is prime and `p - 1` is a perfect square.
The witness `k` is bounded by `p`, which makes the predicate decidable. -/
def IsLandauPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k ∈ Finset.range p, p = k ^ 2 + 1

/-- Decidability of being a prime of the form `k^2 + 1`, from the bounded
quantifier on `k`. -/
instance : DecidablePred IsLandauPrime := fun p => by
  show Decidable (p.Prime ∧ ∃ k ∈ Finset.range p, p = k ^ 2 + 1)
  infer_instance

/-- `a n` is the number of primes of the form `k^2 + 1` that are less than `n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter IsLandauPrime).card

/-- The Hardy–Littlewood constant for primes of the form `k^2 + 1`,
`c = ∏_{p odd prime} (1 - (-1/p) / (p - 1)) ≈ 1.37281346...`, written as an
Euler product over the odd primes with `(-1/p)` the Legendre symbol. -/
noncomputable def hardyLittlewoodConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ p ≠ 2},
    (1 - (@legendreSym p.1 ⟨p.2.1⟩ (-1) : ℝ) / ((p.1 : ℝ) - 1))

/-- Hardy–Littlewood Conjecture E for `n^2 + 1`: the number `a(n)` of primes of
the form `k^2 + 1` less than `n` satisfies `a(n) ~ c * sqrt(n) / log n`, i.e.
the ratio `a(n) / (sqrt(n) / log n)` tends to the constant `c`. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (Real.sqrt n / Real.log n)) atTop
      (𝓝 hardyLittlewoodConst) := by
  sorry

end OMA.S_oeis_a179076
