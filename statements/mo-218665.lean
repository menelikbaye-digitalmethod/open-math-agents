import Mathlib

/-!
A polynomial of a graph Laplacian need not be a Laplacian with nonnegative
edge weights. For the three-vertex path with positive edge weights a,b, the
(0,2) entry of L² is ab > 0, whereas off-diagonal entries of an ordinary
nonnegative-weight Laplacian are nonpositive.

Source: https://mathoverflow.net/questions/218665
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_218665

open Matrix

def L (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, -a, 0; -a, a + b, -b; 0, -b, b]

theorem main : ∀ a b : ℝ, 0 < a → 0 < b →
    (L a b * L a b) 0 2 = a * b ∧ 0 < (L a b * L a b) 0 2 ∧
    (∀ i : Fin 3, ∑ j : Fin 3, L a b i j = 0) := by sorry

end OMA.S_mo_218665