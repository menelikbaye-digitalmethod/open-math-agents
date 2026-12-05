import OMAStatements.S_oeis_a271099

-- Reduction oeis-a271099.R1 of A271099: Number of ordered ways to write n as u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3, where u, v, x, y and z are nonnegative integers with u <=
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A271099: finite part and open tail

* `H1` (finite, provable with explicit witnesses): for `n ≤ 1000`, `a n > 0`, and `a n = 1` only
  for the 20 listed values. Each unlisted `n ≤ 1000` has two distinct representations, and each
  listed `n` has one.
* `H2` (open core, Waring type): every `n > 1000` has at least two representations.

A convolution count up to `n = 2 * 10^5` confirms the data: `a n = 1` exactly on the listed set,
`a n ≥ 2` for `n > 534`, and `a n ≥ 4` for `1000 < n ≤ 2 * 10^5`.

`main` splits at `1000`.
-/

namespace OMA.R_oeis_a271099_R1

open OMA.S_oeis_a271099

/-- Finite part: positivity and the exceptions up to `1000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 →
    0 < a n ∧ (a n = 1 →
      n ∈ ({0, 1, 10, 14, 15, 17, 22, 38, 39, 45, 47, 50, 52, 76, 102, 103, 188, 295, 366, 534} :
      Finset ℕ))

/-- Open tail: every `n > 1000` has at least two representations. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271099.main := by
  intro h1 h2 n
  rcases le_or_gt n 1000 with h | h
  · exact h1 n h
  · have h2n := h2 n h
    refine ⟨by omega, fun h1n => ?_⟩
    omega

end OMA.R_oeis_a271099_R1
