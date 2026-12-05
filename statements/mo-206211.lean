import Mathlib

/-!
# Orthogonal partners for a bilinear form over F₂
The question asks about subspaces on which a bilinear form vanishes. For
the standard dot product on F₂², vectors orthogonal to a fixed nonzero
vector are mutually linearly dependent: their determinant vanishes. The
last clause gives a nonzero vector orthogonal to itself.

Source: https://mathoverflow.net/questions/206211
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_206211

theorem main : (∀ a b c d e f : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
    a*c+b*d=0 → a*e+b*f=0 → c*f-d*e=0) ∧
    ((1:ZMod 2)*1 + 1*1 = 0) := by sorry

end OMA.S_mo_206211