import Mathlib

/-!
# On harmonic pairs of n-sets of points

Source: https://mathoverflow.net/questions/507875
Credit: @zarnab222-dev

The source calls (X, Y), for points x_1..x_n and y_1..y_n of the Riemann sphere, a harmonic pair
if the sum over all permutations sigma of S_n of the product over i of (x_i - y_sigma(i)) is 0,
and says the notion is invariant under the action of SL(2, C).
This states the invariance for points in C (not infinity) and Moebius maps
z -> (a z + b)/(c z + d) with a d - b c = 1 that send none of the points to infinity
(c x_i + d and c y_i + d nonzero): (X, Y) is a harmonic pair if and only if its image is.
-/

namespace OMA.S_mo_507875

/-- The harmonic-pair condition: the sum over sigma of the product of x_i - y_sigma(i) is 0. -/
def Harmonic {n : ℕ} (x y : Fin n → ℂ) : Prop :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i - y (σ i)) = 0

/-- The Moebius map z -> (a z + b)/(c z + d). -/
noncomputable def mob (a b c d : ℂ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

theorem main : ∀ (n : ℕ) (a b c d : ℂ) (x y : Fin n → ℂ), a * d - b * c = 1 →
    (∀ i, c * x i + d ≠ 0) → (∀ i, c * y i + d ≠ 0) →
    (Harmonic (fun i => mob a b c d (x i)) (fun i => mob a b c d (y i)) ↔ Harmonic x y) := by
  sorry

end OMA.S_mo_507875
