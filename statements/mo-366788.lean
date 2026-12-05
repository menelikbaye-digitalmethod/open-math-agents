import Mathlib

/-!
# Inverse of a block permutation
The question defines the permutation Πᵢⱼₖ which fixes an initial block and
exchanges adjacent blocks of lengths j and k. On indices below i+j+k, its
inverse is Πᵢₖⱼ. The definition follows the piecewise formula in the question.

Source: https://mathoverflow.net/questions/366788
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_366788

def blockSwap (i j k x : ℕ) : ℕ :=
  if x < i then x else if x < i+j then x+k else x-j

theorem main : ∀ i j k x : ℕ, x < i+j+k →
    blockSwap i k j (blockSwap i j k x) = x := by sorry

end OMA.S_mo_366788