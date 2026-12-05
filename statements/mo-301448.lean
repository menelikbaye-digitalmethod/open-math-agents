import Mathlib

/-!
# Balancing points with lines

Source: https://mathoverflow.net/questions/301448
Credit: @zarnab222-dev

For a prime p and a positive integer k < p/2 the source takes k distinct directions in the affine
plane over F_p, the k pencils of p parallel lines in these directions, and integer weights on the
lines of each pencil that are not all equal within a pencil; the weight of a point is the sum of the
weights of the k lines through it. It states: it is quite easy to see that for k = 2 there are at
least 2p - 2 points with non-zero weights.
This states that claim (the case k = 2, so p > 4). Conventions: a direction is a nonzero vector
d = (d.1, d.2) of F_p^2, and two directions are distinct when d1.1 d2.2 - d1.2 d2.1 is nonzero (which
also forces both vectors to be nonzero); the line of direction d through the point x is labelled by
the value d.2 x.1 - d.1 x.2 in F_p, which is the same for two points exactly when they lie on a
common line of that direction; weights on a pencil are a function from these labels to the integers
that is not constant.
-/

namespace OMA.S_mo_301448

/-- The label of the line of direction `d` through the point `x`. -/
def lineIdx (p : ℕ) (d x : ZMod p × ZMod p) : ZMod p := d.2 * x.1 - d.1 * x.2

theorem main : ∀ (p : ℕ) [Fact p.Prime], 4 < p →
    ∀ d₁ d₂ : ZMod p × ZMod p, d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 →
    ∀ w₁ w₂ : ZMod p → ℤ, (∃ s t, w₁ s ≠ w₁ t) → (∃ s t, w₂ s ≠ w₂ t) →
      2 * p - 2 ≤ (Finset.univ.filter (fun x : ZMod p × ZMod p =>
        w₁ (lineIdx p d₁ x) + w₂ (lineIdx p d₂ x) ≠ 0)).card := by
  sorry

end OMA.S_mo_301448
