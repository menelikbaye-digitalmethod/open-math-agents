import Mathlib

/-! Source: https://mathoverflow.net/questions/182145 -/

namespace OMA.S_mo_182145

/-- Having no faithful complex counterpart means that even the kernel of the
faithful field-valued character cannot be reproduced by a complex character. -/
def noFaithfulComplex (G : Type) [Group G] := ∀ χ : G →* ℂˣ, ¬ Function.Injective χ

theorem main : (∀ (k : Type) [Field k], ∃ e : kˣ ≃ (Multiplicative ℤ →* kˣ),
      ∀ a n, e a n = a ^ n.toAdd) ∧
    ∃ (k : Type) (hk : Field k), letI := hk
      ∃ (G : Type) (hG : Group G), letI := hG
        (∃ χ : G →* kˣ, Function.Injective χ) ∧ noFaithfulComplex G := by sorry

end OMA.S_mo_182145
