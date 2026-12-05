import Mathlib

/-!
# Mass identity for the autoconvolution and one step of the deautoconvolution algorithm

Source: https://arxiv.org/abs/2111.14430, Proposition 2.4 (identity (5)) and Proposition 4.3,
parts (ii) and (iv) (Lorenzo Finesso and Peter Spreij, "The inverse problem of positive
autoconvolution")

A signal x = (x_0, ..., x_m) has autoconvolution (x * x)_i = sum of x_a x_b over a + b = i, for
0 ≤ i ≤ 2m. Proposition 2.4 says that the total mass of x * x is the square of the total mass of
x, for any real x. Given nonnegative data y = (y_0, ..., y_2m), put c = sqrt (y_0 + ... + y_2m).
Algorithm 4.1 maps a strictly positive x to the vector with components
x_j (1/c) (sum over l = 0..m of x_l y_(l+j) / (x * x)_(l+j)), j = 0..m. Proposition 4.3 (ii) says
that the result lies in the simplex of nonnegative vectors with total mass c, and part (iv) says
that x is a fixed point when y = x * x.

Modelling notes. Signals are functions on the naturals of which only the entries 0..m (for x) and
0..2m (for y) are used. The paper starts the algorithm from a strictly positive vector, and the
theorem is stated for one step from an arbitrary strictly positive x, which is what the paper's
argument for (ii) and (iv) establishes; the second half of Proposition 2.4 (about minimizers) and
the remaining parts of Proposition 4.3 are not stated here.
-/

namespace OMA.S_arxiv_2111_14430

/-- The autoconvolution of the signal `x = (x_0, ..., x_m)`: the entry `i` is the sum of
`x a * x b` over `a, b ≤ m` with `a + b = i`. -/
noncomputable def autoconv (m : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then x a * x b else 0

/-- The update map of Algorithm 4.1 (equation (21)) for the data `y = (y_0, ..., y_2m)`, with
`c = sqrt (y_0 + ... + y_2m)`. -/
noncomputable def update (m : ℕ) (y x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j * (1 / Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)) *
    ∑ l ∈ Finset.range (m + 1), x l * y (l + j) / autoconv m x (l + j)

theorem main : ∀ (m : ℕ) (x y : ℕ → ℝ),
    (∑ i ∈ Finset.range (2 * m + 1), autoconv m x i = (∑ j ∈ Finset.range (m + 1), x j) ^ 2) ∧
    ((∀ j ≤ m, 0 < x j) → (∀ i ≤ 2 * m, 0 ≤ y i) →
      (∀ j ≤ m, 0 ≤ update m y x j) ∧
      (∑ j ∈ Finset.range (m + 1), update m y x j =
        Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)) ∧
      ((∀ i ≤ 2 * m, y i = autoconv m x i) → ∀ j ≤ m, update m y x j = x j)) := by
  sorry

end OMA.S_arxiv_2111_14430
