import Mathlib

/-!
Under the classical choice principles used by Lean's cardinal arithmetic,
every infinite cardinal κ satisfies 1·κ=2·κ although 1≠2. This formalizes
the choice-based observation in the question; it does not settle the ZF case.

Source: https://mathoverflow.net/questions/235798
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235798

theorem main : ∀ κ : Cardinal, Cardinal.aleph0 ≤ κ →
    (1 : Cardinal) * κ = 2 * κ ∧ (1 : Cardinal) ≠ 2 := by sorry

end OMA.S_mo_235798