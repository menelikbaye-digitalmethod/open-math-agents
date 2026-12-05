import Mathlib

/-! # Techniques for showing that a curve is not smoothable
Source: https://mathoverflow.net/questions/115222

Negative-intersection obstruction for image cycles on a smooth projective
surface, expressed in intersection-theoretic data. `P` indexes prime curves;
`I` is their intersection pairing, whose off-diagonal entries are nonnegative.
Effective image cycles, including multiple covers, have natural multiplicities.
`H` records auxiliary divisor degrees. Numerically invariant deformations of a
cycle with negative intersection against `e` must contain `e`. If its auxiliary
degree is not a multiple of that of `e`, they must also contain another prime.
Thus their image, and hence their source, cannot be irreducible.
-/
namespace OMA.S_mo_115222

def degree {P : Type*} (z : P →₀ ℕ) (w : P → ℤ) : ℤ :=
  z.sum (fun i m => (m : ℤ) * w i)

theorem main : ∀ {P : Type*} (I : P → P → ℤ),
    (∀ i j, i ≠ j → 0 ≤ I i j) →
    ∀ (e : P) (H : P → ℤ) (special : P →₀ ℕ),
    degree special (I e) < 0 →
    (∀ m : ℕ, degree special H ≠ (m : ℤ) * H e) →
    ∀ z : P →₀ ℕ, degree z (I e) = degree special (I e) →
      degree z H = degree special H → z e ≠ 0 ∧ ∃ j, j ≠ e ∧ z j ≠ 0 := by sorry
end OMA.S_mo_115222
