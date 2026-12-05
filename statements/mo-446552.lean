import Mathlib

/-!
# A supremum representation of a Baire-one function
For the function f(y) = y on [0,1], the supremum construction (A) in the
question already equals f(x) for every natural n ≥ 1 and x ∈ [0,1].

Source: https://mathoverflow.net/questions/446552
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_446552

theorem main : ∀ (n : ℕ) (x : ℝ), 1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
    sSup (Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - n * |x - y|)) = x := by sorry

end OMA.S_mo_446552