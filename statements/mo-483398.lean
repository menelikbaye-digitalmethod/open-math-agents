import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Nonabelian groups where every element has small order

Source: https://mathoverflow.net/questions/483398 (29 November 2024).

Let `G` be a finite nonabelian group such that every `g ∈ G` has `ord(g) ≤ 10 log₂ |G|`
(the constant 10 is not important). The question asks for a characterization of such groups
and adds: "If not, I would also be interested in hearing about any infinite family of
nonabelian groups which has this property."

A characterization is not a single precise statement, so this file states the second request:
there is an infinite family of finite nonabelian groups with this property, that is, such
groups exist of every large enough order bound `N ≤ |G|`.
-/

namespace OMA.S_mo_483398

/-- For every `N` there is a finite nonabelian group `G` with `|G| ≥ N` in which every element
has order at most `10 log₂ |G|`. -/
theorem main :
    ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      N ≤ Fintype.card G ∧ (∃ a b : G, a * b ≠ b * a) ∧
        ∀ g : G, (orderOf g : ℝ) ≤ 10 * Real.logb 2 (Fintype.card G) := by
  sorry

end OMA.S_mo_483398
