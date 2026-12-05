import Mathlib

/-!
# Reverse mathematics strength of identically zero polynomials are the zero polynomial

Source: https://mathoverflow.net/questions/44410
Credit: @yhay81

The question names the statement "izizp": for every (countably) infinite field `F` and all
`c₀, …, cₙ ∈ F`, if `∑ cₘ xᵐ` is identically zero on `F` then `c₀ = ⋯ = cₙ = 0`; and asks how
strong it is over the weak base theories `RCA₀*` and `RCA₀` of reverse mathematics. A comment
proves the finite version: if `F` contains at least `n + 1` distinct elements, every polynomial of
degree at most `n` that vanishes on `F` has all coefficients zero (by Lagrange interpolation, or
the Vandermonde determinant).

Stated here, as a conjunction, in ordinary mathematics (Lean's classical foundations): the
comment's finite version, where the polynomial vanishes on a finite set of more than `n` points,
and izizp itself, for every infinite field.

Not stated here: the reverse mathematics questions (provability in `RCA₀*`, equivalence with
`RCA₀`), which concern weak subsystems of second-order arithmetic.
-/

namespace OMA.S_mo_44410

/-- A polynomial of degree at most `n` vanishing at more than `n` points of a field has all
coefficients zero; in particular (izizp) a polynomial vanishing identically on an infinite field
is the zero polynomial. -/
theorem main :
    (∀ (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F), n < s.card →
        (∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0) ∧
    (∀ (F : Type) [Field F], Infinite F → ∀ (n : ℕ) (c : Fin (n + 1) → F),
        (∀ x : F, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0) := by
  sorry

end OMA.S_mo_44410
