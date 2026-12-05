import Mathlib

/-!
# Which subsets of the plane are similar to all their affine images?

Source: https://mathoverflow.net/questions/375339
Credit: @zarnab222-dev

In an addition to the question the asker computes which subgroup of Aff(R^2) preserves the graph of y = x^2:
If my calculations are correct, this group consists of the transformations tau(s, t) with matrix
(s, 0 | t ; 2st, s^2 | t^2) for s != 0, and tau(s,t) . tau(s',t') = tau(ss', t + st').
This states both claims. An affine map of the plane is (x, y) to (a x + b y + e, c x + d y + f) with
a d - b c != 0; it preserves the parabola P = {y = x^2} when it maps P onto P; this happens exactly when the map
equals tau(s, t) for some s != 0, where tau(s, t) sends (x, y) to (s x + t, 2 s t x + s^2 y + t^2). The product
of transformations is composition of maps.
-/

namespace OMA.S_mo_375339

/-- The affine map `(x, y) ↦ (a x + b y + e, c x + d y + f)`. -/
def aff (a b c d e f : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (a * p.1 + b * p.2 + e, c * p.1 + d * p.2 + f)

/-- The transformation `tau(s, t)`. -/
def tau (s t : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (s * p.1 + t, 2 * s * t * p.1 + s ^ 2 * p.2 + t ^ 2)

/-- The graph of `y = x^2`. -/
def P : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 2}

theorem main :
    (∀ a b c d e f : ℝ, a * d - b * c ≠ 0 →
      (aff a b c d e f '' P = P ↔ ∃ s t : ℝ, s ≠ 0 ∧ aff a b c d e f = tau s t)) ∧
    ∀ s t s' t' : ℝ, tau s t ∘ tau s' t' = tau (s * s') (t + s * t') := by
  sorry

end OMA.S_mo_375339
