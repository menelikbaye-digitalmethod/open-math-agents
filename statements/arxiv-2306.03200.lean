import Mathlib

/-!
# Classes of `E₈ / 2E₈` and the norms of their vectors

Source: https://arxiv.org/abs/2306.03200, Lemma `lem:parities-classf` (François Greer, Joseph
Helfer and John Sheridan, "Severi curves of rational elliptic surfaces"): each non-zero class in
`E₈/2E₈` contains a vector of norm `2` and consists entirely of vectors of norm `≡ 2 mod 4`, or
contains a vector of norm `4` and consists entirely of vectors of norm `≡ 0 mod 4`.

Conventions: the paper defines `E₈` as the vectors of `ℝ⁸` whose coordinates are all integers or
all half-integers (in `½ℤ ∖ ℤ`) and sum to an even integer, with the standard norm `v² = ∑ vᵢ²`.
Here a vector `v` is written by its doubled coordinates `x = 2v ∈ ℤ⁸`: `InE8 x` says that the
`xᵢ` are all even or all odd and that `4 ∣ ∑ xᵢ`, and the norm is `v² = (∑ xᵢ²)/4` (`e8norm`; for
vectors of `E₈` the division is exact). Doubling is an isomorphism of groups, so `2E₈` is
`{2y : y ∈ E₈}` in these coordinates (`In2E8`), and two vectors lie in the same class of
`E₈/2E₈` when their difference is in `2E₈`; a class is non-zero when its vectors are not in `2E₈`.

Not stated: the paper's results on Severi curves of rational elliptic surfaces and its
conjecture, and the count of classes (`120` and `135`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2306_03200

/-- `x ∈ ℤ⁸` is the doubled coordinate vector of a vector of `E₈`: the coordinates are all even
or all odd, and their sum is divisible by `4` (the sum of the original coordinates is even). -/
def InE8 (x : Fin 8 → ℤ) : Prop :=
  ((∀ i, Even (x i)) ∨ (∀ i, Odd (x i))) ∧ 4 ∣ ∑ i, x i

/-- `z` (doubled coordinates) lies in `2E₈`. -/
def In2E8 (z : Fin 8 → ℤ) : Prop :=
  ∃ w : Fin 8 → ℤ, InE8 w ∧ ∀ i, z i = 2 * w i

/-- The norm `v² = ∑ vᵢ²` of the vector with doubled coordinates `x`. -/
def e8norm (x : Fin 8 → ℤ) : ℤ := (∑ i, x i ^ 2) / 4

/-- Every non-zero class `v + 2E₈` contains a vector of norm `2` and all its vectors have norm
`≡ 2 mod 4`, or contains a vector of norm `4` and all its vectors have norm `≡ 0 mod 4`. -/
theorem main : ∀ v : Fin 8 → ℤ, InE8 v → ¬ In2E8 v →
    ((∃ u, InE8 u ∧ In2E8 (u - v) ∧ e8norm u = 2) ∧
        ∀ u, InE8 u → In2E8 (u - v) → e8norm u % 4 = 2) ∨
      ((∃ u, InE8 u ∧ In2E8 (u - v) ∧ e8norm u = 4) ∧
        ∀ u, InE8 u → In2E8 (u - v) → e8norm u % 4 = 0) := by
  sorry

end OMA.S_arxiv_2306_03200
