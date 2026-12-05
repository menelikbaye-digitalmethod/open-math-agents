import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Which sums-of-two-squares are totients?

Source: https://mathoverflow.net/questions/371240.
Credit: @yhay81

Let `A` be the set of natural numbers of the form `x^2 + y^2` (`x, y ∈ ℤ`) and `B` the set of
values of Euler's totient `φ`. The question asks for a characterization of `A ∩ B`, or failing
that a better estimate of its density. It first explains why `A ∩ B` is infinite: for a prime `p`
of the form `x^2 + y^2 + 1` one has `p - 1 = φ(p) ∈ A ∩ B`, and "by multiplicativity", if
`p_1, ..., p_k` are primes of this form then `φ(p_1 ⋯ p_k) ∈ A ∩ B`.

That claim is stated here for distinct primes (a finite set `P` of primes, each of the form
`x^2 + y^2 + 1`), which is the case in which `φ` is multiplicative on the product: then
`φ(∏_{p ∈ P} p)` is a sum of two squares and is a totient. (With repeated primes the claim can
fail: `3 = 1^2 + 1^2 + 1` but `φ(9) = 6` is not a sum of two squares.)

Not stated here: the characterization of `A ∩ B` and the density estimates, which the source
leaves open (a comment gives an upper bound from the literature).
-/

namespace OMA.S_mo_371240

/-- If every element of the finite set `P` is a prime of the form `x^2 + y^2 + 1`, then
`φ(∏_{p ∈ P} p)` is both a sum of two squares and a totient. -/
theorem main : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 + 1) →
    (∃ x y : ℤ, ((∏ p ∈ P, p).totient : ℤ) = x ^ 2 + y ^ 2) ∧
    ∃ m : ℕ, m.totient = (∏ p ∈ P, p).totient := by
  sorry

end OMA.S_mo_371240
