import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# Boolean-Valued Models vs. the Infinite-valued Logic of Lukasiewicz and set theory

Source: https://mathoverflow.net/questions/86151
Credit: @yhay81

The question asks whether the consistency of the comprehension axiom in Łukasiewicz's
infinite-valued logic (Chang, White) can be obtained in some Boolean-valued model. A comment on
the question (by Emil Jeřábek) answers that Boolean-valued models are models of classical logic:
the comprehension axiom is inconsistent with classical logic, hence it cannot hold in any
Boolean-valued model, while a model satisfying only Łukasiewicz logic has truth values in an
MV-algebra instead.

This is stated here for the parameter-free comprehension instance of Russell's paradox,
`∃ r ∀ x (x ∈ r ↔ ¬ x ∈ x)`, with the usual algebra-valued semantics of a structure with a
membership relation `mem` (`∃ = ⨆`, `∀ = ⨅`):

* in a complete Boolean algebra `B` (with `¬ = ᶜ` and `↔` the meet of the two implications
  `⇨`), its value is `⊥` for every `B`-valued membership relation on every set `M`;
* in the standard MV-algebra `[0, 1]` of Łukasiewicz logic (with `¬ a = 1 - a` and
  `a ↔ b = 1 - |a - b|`), its value is `1` for some `[0, 1]`-valued membership relation.

Not stated here: the full comprehension scheme and the results of Chang and White, and forcing
over Łukasiewicz logic.
-/

namespace OMA.S_mo_86151

/-- Russell's instance of comprehension is `⊥` in every Boolean-valued structure, and can be `1`
in a Łukasiewicz-valued one. -/
theorem main :
    (∀ (B : Type) [CompleteBooleanAlgebra B] (M : Type) (mem : M → M → B),
        (⨆ r, ⨅ x, ((mem x r ⇨ (mem x x)ᶜ) ⊓ ((mem x x)ᶜ ⇨ mem x r))) = ⊥) ∧
      ∃ (M : Type) (mem : M → M → ℝ), (∀ x y, 0 ≤ mem x y ∧ mem x y ≤ 1) ∧
        (⨆ r, ⨅ x, (1 - |mem x r - (1 - mem x x)|)) = 1 := by
  sorry

end OMA.S_mo_86151
