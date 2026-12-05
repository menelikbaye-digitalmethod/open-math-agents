import Mathlib

/-!
# Erdős–Kakutani: failure of CH versus aleph_0-regularity of x1 + x2 - x3 - x4 = 0

Source: https://mathoverflow.net/questions/296181

Credit: @max-otc

Claim (Erdős–Kakutani, Theorem 1): 2^aleph_0 > aleph_1 holds if and only if the equation
x1 + x2 - x3 - x4 = 0 is aleph_0-regular, i.e. every coloring of the reals with countably many
colors (modelled as a map ℝ → ℕ) has a monochromatic solution in pairwise distinct reals.

Conventions: the four variables are given by an injective map Fin 4 → ℝ.
Not stated here: the Fox generalization, which is cut off in the source text.
-/

namespace OMA.S_mo_296181

/-- A linear homogeneous equation with real coefficients `a` is aleph_0-regular if every coloring
of the reals by countably many colors has a monochromatic solution in pairwise distinct reals. -/
def AlephZeroRegular (n : ℕ) (a : Fin n → ℝ) : Prop :=
  ∀ c : ℝ → ℕ, ∃ x : Fin n → ℝ, Function.Injective x ∧
    (∀ i j, c (x i) = c (x j)) ∧ ∑ i, a i * x i = 0

theorem main :
    (Cardinal.aleph 1 < (2 : Cardinal) ^ Cardinal.aleph0) ↔
      AlephZeroRegular 4 ![1, 1, -1, -1] := by
  sorry

end OMA.S_mo_296181
