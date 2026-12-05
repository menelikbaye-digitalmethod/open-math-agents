import Mathlib

/-! # Definition of a Lubin Tate group
https://mathoverflow.net/questions/334514

Test the proposed group-of-integers interpretation on the Lubin–Tate law explicitly identified in the question: for the multiplicative law over ℚ_p, can the whole ring of integers carry the asserted group operation? -/
namespace OMA.S_mo_334514

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ G : Group (PadicInt p),
    ∀ x y : PadicInt p, @Mul.mul _ G.toMul x y = x + y + x * y := by sorry

end OMA.S_mo_334514
