import Mathlib

/-!
# The inclusion-exclusion inequality for three rows of probabilities

Source: https://mathoverflow.net/questions/210236

The question asks about the second inequality in the post under the given
nonnegativity and row-sum assumptions. The denominators must be nonzero
for the displayed real fractions to be defined.
-/

namespace OMA.S_mo_210236

def pairDenom (a b : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  2 - b i - a j

def tripleDenom (a b c : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  3 - b i - c i - a j - c j - a k - b k

noncomputable def pairSum (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then 2 * a i * b j / pairDenom a b i j else 0

noncomputable def tripleSum (a b c : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then
      a i * b j * c k / tripleDenom a b c i j k *
        (2 / pairDenom b c j k + 2 / pairDenom a c i k + 2 / pairDenom a b i j)
    else 0

theorem main :
    ∀ a b c : Fin 3 → ℝ,
      (∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i) →
      (∑ i, a i) ≤ 1 → (∑ i, b i) ≤ 1 → (∑ i, c i) ≤ 1 →
      (∀ i j, i ≠ j → pairDenom a b i j ≠ 0 ∧ pairDenom b c i j ≠ 0 ∧
        pairDenom a c i j ≠ 0) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → tripleDenom a b c i j k ≠ 0) →
      1 - (∑ i, a i) - (∑ i, b i) - (∑ i, c i) +
          pairSum a b + pairSum b c + pairSum a c - tripleSum a b c ≤
        (1 - ∑ i, a i) * (1 - ∑ i, b i) * (1 - ∑ i, c i) := by sorry

end OMA.S_mo_210236
