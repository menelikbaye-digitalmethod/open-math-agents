import Mathlib

/-!
# Hanna's residues modulo 10 for A317345

Source: https://oeis.org/A317345
Conjecture: Paul D. Hanna

A317345 has e.g.f. A(x) with [x^n] exp(n^3 x) / A(x)^(n^2) = 0 for n >= 1. Hanna's conjecture:
periodic modulo 10, a(5n + k) = [1, 1, 5, 5, 5](k) (mod 10) for n >= 0 and k = 0..4.

The e.g.f. is taken in `ℚ⟦X⟧` with `A(0) = 1`, and `exp(n^3 x)` is `rescale (n^3) (exp ℚ)`. The
statement asserts that exactly one such series exists, that every `a(m) = m! [x^m] A(x)` is an
integer, and that `a(5n + k) ≡ [1, 1, 5, 5, 5](k) (mod 10)`. The definition follows the
Apache-2.0 formalization of Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs,
`OeisA317345`), which treats the family with `exp(n^a x) / A(x)^(n^b)`.
-/

namespace OMA.S_oeis_a317345

open PowerSeries

/-- The family `F(a, b)`: `A(0) = 1` and `[x^n] exp(n^a x) A(x)^(-n^b) = 0` for every `n ≥ 1`. -/
def IsSolution (a b : ℕ) (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧
    ∀ n : ℕ, 1 ≤ n → coeff n (rescale ((n : ℚ) ^ a) (exp ℚ) * A⁻¹ ^ (n ^ b)) = 0

/-- **Hanna's conjecture**: the e.g.f. with `[x^n] exp(n^3 x) / A(x)^(n^2) = 0` exists and is
unique, and `a(5n + k)` is an integer congruent to `[1, 1, 5, 5, 5](k)` modulo 10. -/
theorem main :
    (∃! A : ℚ⟦X⟧, IsSolution 3 2 A) ∧
      ∀ A : ℚ⟦X⟧, IsSolution 3 2 A → ∀ n k : ℕ, k < 5 →
        ∃ z : ℤ, ((5 * n + k).factorial : ℚ) * coeff (5 * n + k) A = z ∧
          z ≡ [1, 1, 5, 5, 5].getD k 0 [ZMOD 10] := by
  sorry

end OMA.S_oeis_a317345
