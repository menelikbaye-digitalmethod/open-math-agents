import Mathlib

/-!
The question asks whether |A|·|B - C| ≤ |A - B|·|A - C| holds for arbitrary non-empty subsets
A, B, C of an abelian group without the Axiom of Choice. This file states the case of finite sets,
the Ruzsa triangle inequality, in the form |A - C|·|B| ≤ |A - B|·|C - B| (rename the sets and use
|X - Y| = |Y - X| to get the question's form).

Source: https://mathoverflow.net/questions/402136
-/

namespace OMA.S_mo_402136

open scoped Pointwise

/-- Ruzsa's triangle inequality for finite subsets of an abelian group. -/
theorem main : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A B C : Finset G),
    (A - C).card * B.card ≤ (A - B).card * (C - B).card := by
  sorry

end OMA.S_mo_402136
