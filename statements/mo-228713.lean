import Mathlib

/-!
# Doubling-invariant functions over F₅

In the p = 5 and ε = 0 case of part (a) of the question, we show that a
function invariant under doubling is constant on the nonzero elements. This
applies in particular to polynomial functions; the value at zero is not forced.

Source: https://mathoverflow.net/questions/228713
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_228713

theorem main : ∀ f : ZMod 5 → ZMod 5,
    (∀ x, f (2*x) = f x) → ∀ x, x ≠ 0 → f x = f 1 := by sorry

end OMA.S_mo_228713