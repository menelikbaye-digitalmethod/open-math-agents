import Mathlib

/-! # Elkies' supersingularity theorem in higher dimension (in terms of the associated Newton polygon)
Source: https://mathoverflow.net/questions/234306
-/
namespace OMA.S_mo_234306

/-- The integral short Weierstrass equation `y² = x³ + A*x + B`. -/
def good (A B : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ (-16 * (4 * A^3 + 27 * B^2))

/-- The Frobenius trace of the reduction, counting the single point at infinity. -/
noncomputable def trace (A B : ℤ) (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - Fintype.card {xy : ZMod p × ZMod p //
    xy.2^2 = xy.1^3 + (A : ZMod p) * xy.1 + (B : ZMod p)}

/-- Restrict the proposed infinitude assertion to abelian surfaces `E × E`
with `E : y² = x³ + A*x + B`, and to degree `a = 1`.
The reciprocal Frobenius polynomial of the square is
`(1 - trace*T + p*T²)^2`. The number of zero slopes, with horizontal
multiplicity, is the degree of this reciprocal polynomial modulo `p`:
its coefficients are integral and its constant coefficient is 1, so the
horizontal part of the lower Newton polygon ends at the last unit coefficient.
Discarding the finitely many primes dividing the model discriminant does not
affect infinitude. -/
theorem main : ∀ (A B : ℤ), 4 * A^3 + 27 * B^2 ≠ 0 →
    Set.Infinite {p : ℕ | ∃ hp : good A B p,
      letI : NeZero p := ⟨hp.1.ne_zero⟩
      4 - (((1 : Polynomial (ZMod p)) - Polynomial.C (trace A B p : ZMod p) *
        Polynomial.X)^2).natDegree = 1} := by sorry
end OMA.S_mo_234306
