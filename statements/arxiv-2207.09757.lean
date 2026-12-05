import Mathlib

/-!
# Where the coefficients `|L_{ij}|` peak (odd dimension)

Source: https://arxiv.org/abs/2207.09757, the Lemma labelled `lem-conv2` in the subsection
"Proof of analyticity for odd dimension" (Rafael Vazquez, Jing Zhang, Jie Qi and Miroslav
Krstic, "Output Feedback Control of Radially-Dependent Reaction-Diffusion PDEs on Balls of
Arbitrary Dimensions").

The paper sets, for non-integer `γ'`, `L_{i0} = 1` and for `j > 0`
`L_{ij} = C(i, j) (i + γ')(i - 1 + γ') ⋯ (i - j + 1 + γ') / ((1 - γ')(2 - γ') ⋯ (j - γ'))`.
The lemma: let `N = γ' - 1/2` and `i > 2N + 1`, and `j* = ⌊(i - 1 + N)/2⌋`; then
`|L_{ij}| ≤ |L_{ij*}|` (for every `j`, `0 ≤ j ≤ i`).

Conventions: `N` is a natural number (in odd dimension `γ'` is a half-integer, and the paper
uses `N!`), so `γ' = N + 1/2`; values are in `ℚ`; the floor is natural-number division.
`L γ i j` below is the paper's `L_{ij}` (both products are empty for `j = 0`).

Credit: @yhay81

Not stated: the paper's other lemmas and its main analyticity and control results.
-/

namespace OMA.S_arxiv_2207_09757

/-- The coefficient `L_{ij}` for the parameter `γ'`. -/
def L (γ : ℚ) (i j : ℕ) : ℚ :=
  (i.choose j : ℚ) * (∏ k ∈ Finset.range j, ((i : ℚ) - k + γ)) /
    (∏ k ∈ Finset.range j, ((k : ℚ) + 1 - γ))

theorem main : ∀ N i : ℕ, 2 * N + 1 < i → ∀ j ≤ i,
    |L (N + 1 / 2) i j| ≤ |L (N + 1 / 2) i ((i - 1 + N) / 2)| := by
  sorry

end OMA.S_arxiv_2207_09757
