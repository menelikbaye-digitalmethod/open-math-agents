import Mathlib

/-! Source: Saúl RM, https://mathoverflow.net/questions/508555 (CC BY-SA).
The field can be chosen, as in the question. The last quantifier says that
all products in the two translates lie outside the subgroup. -/

namespace OMA.S_mo_508555

theorem main : ∃ (Q : Type) (_ : Field Q) (_ : CharP Q 2) (_ : Countable Q)
    (H : AddSubgroup Q), H.index = 2 ∧
    ∀ F : Finset Q, ∃ x y : Q, ∀ a ∈ F, ∀ b ∈ F, (a + x) * (b + y) ∉ H := by sorry

end OMA.S_mo_508555
