import Mathlib

/-!
# Runs of three equal quadratic characters in finite fields

For the quadratic character `χ` of a finite field `F` of odd characteristic the question asks for
a result of the form: if `|F| > N` (explicit small `N`) then there is `x ∈ F` with
`χ(x - 1) = χ(x) = χ(x + 1)`.

This statement formalizes only the case of prime fields `F = ℤ/p` with `3 ≤ p ≤ 150`: for such `p`
a point `x` with `χ(x-1) = χ(x) = χ(x+1)` exists exactly when `p ≥ 11` (so `N = 7` works for prime
fields in this range and is sharp). Here `chi p a` is the quadratic character of `ℤ/p` computed
directly from the definition (`0` if `p ∣ a`, `1` if `a` is a nonzero square mod `p`, `-1`
otherwise). Prime powers and larger `p` are not covered.

Source: https://mathoverflow.net/questions/406597

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_406597

/-- The quadratic character of `ℤ/p` evaluated at the residue of `a`. -/
def chi (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if ∃ x ∈ Finset.range p, x * x % p = a % p then 1 else -1

theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 150 →
    ((∃ x : ℕ, x < p ∧ chi p (x + p - 1) = chi p x ∧ chi p x = chi p (x + 1)) ↔ 11 ≤ p) := by sorry

end OMA.S_mo_406597
