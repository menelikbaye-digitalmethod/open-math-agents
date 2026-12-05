import Mathlib

/-!
# A small finite-field point count

For q = 5, b = 2 and d = 1 in the question, we count the affine solutions
of y² = x² + 4x + 1. There are four; the two points at infinity discussed
in the question are outside the scope of this affine count.

Source: https://mathoverflow.net/questions/218929
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_218929

theorem main :
    (Finset.univ.filter (fun p : ZMod 5 × ZMod 5 =>
      p.2^2 = p.1^2 + 4*p.1 + 1)).card = 4 := by sorry

end OMA.S_mo_218929