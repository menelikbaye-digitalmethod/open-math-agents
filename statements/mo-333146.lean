import Mathlib

/-!
# A common root of a polynomial and its reciprocal

For even k, the polynomial displayed in the question always vanishes at
z = -1 over ℤ/pℤ. Since (-1)(-1) = 1, this value is its own multiplicative
inverse, so it is also a root after replacing z by 1/z. The result holds for
any modulus p, without the question's size restriction.

Source: https://mathoverflow.net/questions/333146
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_333146

def f (p k : ℕ) (z : ZMod p) : ZMod p :=
  (∏ j ∈ Finset.range k, (2 * ((j + 1 : ℕ) : ZMod p) - z)) +
    (-1) ^ (k + 1) * (∏ j ∈ Finset.range k, (2 * ((j + 1 : ℕ) : ZMod p) + 1))

theorem main : ∀ p k : ℕ, Even k → f p k (-1) = 0 ∧ (-1 : ZMod p) * (-1) = 1 := by sorry

end OMA.S_mo_333146