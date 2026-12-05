import Mathlib

/-!
# The number of independence equations for finite experiments

Source: https://mathoverflow.net/questions/188724

The question asks why Kolmogorov counts only
(r_1 cdots r_n - r_1 - cdots - r_n + (n-1)) independent equations among
the (r_1 cdots r_n) joint probability factorization equations.

Formalization notes:
* There are (n>0) experiments. Experiment (i) has `r i + 1` outcomes,
  so every experiment has at least one outcome.
* The joint cells of the partitions give a nonnegative table of total mass one.
  Conversely every such table is realized on the finite space of joint outcomes.
  The marginal of an outcome is the sum of the joint cells having that outcome.
* A set of equations suffices when, for every such table, those equations
  imply all the factorization equations. The theorem gives the least size
  of such a set. The expression subtracts (1 + \sum_i r_i) in the Lean
  indexing, which equals the source's sum of outcome counts minus (n-1).
* The source's example of two three-outcome experiments gives (9-5=4).
-/

namespace OMA.S_mo_188724

/-- Joint outcomes for experiments with `r i + 1` outcomes each. -/
abbrev Joint (n : ℕ) (r : Fin n → ℕ) := ∀ i : Fin n, Fin (r i + 1)

/-- Sum of the joint masses in the given one-experiment outcome. -/
noncomputable def marginal {n : ℕ} {r : Fin n → ℕ} (p : Joint n r → ℝ)
    (i : Fin n) (a : Fin (r i + 1)) : ℝ :=
  ∑ x : Joint n r, if x i = a then p x else 0

/-- Checking the indicated joint cells implies mutual independence. -/
def Sufficient {n : ℕ} {r : Fin n → ℕ} (S : Finset (Joint n r)) : Prop :=
  ∀ p : Joint n r → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
    (∀ x ∈ S, p x = ∏ i, marginal p i (x i)) →
    ∀ x, p x = ∏ i, marginal p i (x i)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (r : Fin n → ℕ),
    ∃ S : Finset (Joint n r), Sufficient S ∧
      S.card = (∏ i, (r i + 1)) - (1 + ∑ i, r i) ∧
      ∀ T : Finset (Joint n r), Sufficient T → S.card ≤ T.card := by
  sorry

end OMA.S_mo_188724
