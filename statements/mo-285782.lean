import Mathlib

/-!
# Number of sparse union-closed families
A family F of subsets of [n] is union-closed if A ∪ B ∈ F for all A, B ∈ F, and sparse if
the average size of a member is less than n/2 (so F is nonempty). The question asks for
bounds on the number f(n) of sparse union-closed families. This file formalizes only the
exact values for small n: f(1) = 1, f(2) = 3, f(3) = 28.

Source: https://mathoverflow.net/questions/285782

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_285782

/-- `f n`: the number of sparse union-closed families of subsets of `Fin n`.
Sparse means `(∑_{A ∈ F} |A|) / |F| < n / 2`, written without division
(for the empty family the inequality fails, as the average is undefined). -/
def f (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter (fun F =>
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    2 * (∑ A ∈ F, A.card) < n * F.card)).card

theorem main : f 1 = 1 ∧ f 2 = 3 ∧ f 3 = 28 := by sorry

end OMA.S_mo_285782
