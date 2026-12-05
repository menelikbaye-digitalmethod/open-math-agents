import Mathlib

/-!
# Simultaneous reductions of elliptic curves with the same number of points

Source: https://mathoverflow.net/questions/394457
Credit: @journeyseeker29-dotcom

Let `E, E'` be two elliptic curves over `ℚ`. Is there at least one prime `p ≥ 5` of good
reduction for both `E` and `E'` such that `|E(𝔽_p)| = |E'(𝔽_p)|`?
(Example from the source: `y² = x³ - 3x - 3` and `y² = x³ + x + 6`, smallest such prime `3121`.)

## Formalization notes

* Every elliptic curve over `ℚ` has a short Weierstrass model `y² = x³ + A x + B` with
  `A, B ∈ ℤ`, `4A³ + 27B² ≠ 0`, which is minimal at every prime `ℓ ≥ 5`, i.e. there is no
  prime `ℓ` with `ℓ⁴ ∣ A` and `ℓ⁶ ∣ B` (rescale `(A, B) ↦ (A/u⁴, B/u⁶)`). We quantify over
  such models; we impose the minimality condition at every prime, which is always achievable
  and only matters at `ℓ ≥ 5`.
* For a prime `p ≥ 5` and such a model, `E` has good reduction at `p` exactly when
  `p ∤ 4A³ + 27B²` (the discriminant is `-16(4A³ + 27B²)` and `p ∤ 16`).
* `|E(𝔽_p)|` counts the affine solutions of `y² = x³ + A x + B` over `ZMod p` plus the point at
  infinity; since both curves have exactly one point at infinity, equality of `|E(𝔽_p)|` is
  equality of the affine counts.
* The question is stated in the affirmative direction, as asked.
-/

namespace OMA.S_mo_394457

/-- Number of affine points of `y² = x³ + A x + B` over `ZMod p`, counted via the
representatives `0, 1, ..., p - 1` of the residues. -/
def affineCount (p : ℕ) (A B : ℤ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter (fun xy : ℕ × ℕ =>
    ((xy.2 : ZMod p) ^ 2 = (xy.1 : ZMod p) ^ 3 + (A : ZMod p) * (xy.1 : ZMod p) + (B : ZMod p)))).card

/-- `(A, B)` is a short Weierstrass model of an elliptic curve over `ℚ`, minimal at every prime. -/
def IsMinimalShortModel (A B : ℤ) : Prop :=
  4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ ∀ ℓ : ℕ, ℓ.Prime → ¬ ((ℓ : ℤ) ^ 4 ∣ A ∧ (ℓ : ℤ) ^ 6 ∣ B)

theorem main :
    ∀ A B A' B' : ℤ, IsMinimalShortModel A B → IsMinimalShortModel A' B' →
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
        ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
        affineCount p A B = affineCount p A' B' := by
  sorry

end OMA.S_mo_394457
