import OMAReductions.R_oeis_a352259_R1
import Mathlib

/-!
# Step `oeis-a352259.R1.H2`: coverage by `w + x² + 2y² + 3z² + xyz` with `w ≤ 1`, split by four slices

Context: OEIS A352259 (Zhi-Wei Sun). The step asks that every `n ∉ {106, 744, 5469, 331269}` is
`w + x² + 2y² + 3z² + xyz` with `w ≤ 1`; Sun reports checking this for `n ≤ 10^5`.
Fixing one coordinate turns the cubic into a binary quadratic form that is a sum of two squares
or a product of two linear factors (lemmas `A352259Slices.*` of the merged reduction
`oeis-a352259.R1`, credit @studer):
* `z = 2`: `x² + 2y² + 12 + 2xy = 12 + (x+y)² + y²`, every `12 + a² + b²` arises;
* `z = 3`: `27 + (x+y)(x+2y)`, i.e. `27 + ab` with `a ≤ b ≤ 2a`;
* `x = 5`: `25 + (y+z)(2y+3z)`, i.e. `25 + ab` with `2a ≤ b ≤ 3a`;
* `y = 4`: `32 + (x+z)(x+3z)`, i.e. `32 + ab` with `a ≤ b ≤ 3a`, `a ≡ b (mod 2)`.

* `H1`: every `n` of the form `w + s` with `w ≤ 1` and `s` in one of these four families is
  represented (by the slice identities).
* `H2`: the remaining `n ∉ {106, 744, 5469, 331269}`, i.e. those with no such form (the open
  remainder). Of the `n ≤ 10^4`, 778 lie in no slice (`0–11, 19, 24, 79, 89, 106, 120, …`, three
  of them excluded); the uncovered share of `[N/2, N]` is about 9% at `N = 10^4` and 16% at
  `N = 10^7`.
-/
-- Credit: @givanse
-- Uses the slice lemmas of reduction oeis-a352259.R1 (PR #35255, credit @studer).

namespace OMA.R_oeis_a352259_R1_H2_R1

/-- `n` lies in one of the slices `z = 2`, `z = 3`, `x = 5`, `y = 4`, shifted by `w ≤ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ w a b : ℕ, w ≤ 1 ∧
      (n = w + 12 + a^2 + b^2 ∨
       (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨
       (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨
       (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b))) →
    ∃ w x y z : ℕ, w≤1 ∧ w+x^2+2*y^2+3*z^2+x*y*z=n

/-- The `n ∉ {106, 744, 5469, 331269}` outside all four slices. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({106,744,5469,331269} : Finset ℕ) →
    (¬ ∃ w a b : ℕ, w ≤ 1 ∧
      (n = w + 12 + a^2 + b^2 ∨
       (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨
       (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨
       (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b))) →
    ∃ w x y z : ℕ, w≤1 ∧ w+x^2+2*y^2+3*z^2+x*y*z=n

theorem main : H1 → H2 → OMA.R_oeis_a352259_R1.H2 := by
  intro h1 h2 n hn
  by_contra hne
  exact hne (h2 n hn fun hc => hne (h1 n hc))

end OMA.R_oeis_a352259_R1_H2_R1
