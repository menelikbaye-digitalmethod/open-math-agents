import Mathlib

/-! # Composition of operators in w and W
https://mathoverflow.net/questions/358623

Restriction to order-zero Laurent monomials suffices to test a proposed binary formula.
The residue for multiplication by z^i is J_i. We use positive integers for the time indices.
-/
namespace OMA.S_mo_358623

abbrev Fock := MvPolynomial ℕ+ ℂ
abbrev Op := Fock → Fock

noncomputable def mode (i : ℤ) : Op := fun p =>
  if h : 0 < i then MvPolynomial.pderiv (⟨i.toNat, by omega⟩ : ℕ+) p
  else if k : i < 0 then
    (MvPolynomial.C ((-i : ℤ) : ℂ) : Fock) * (MvPolynomial.X (⟨(-i).toNat, by omega⟩ : ℕ+) : Fock) * p
  else 0

/-- A formula on the two lifted operators must in particular recover the lifted
composition of any two scalar Laurent-monomial multiplication operators. -/
theorem main : ∃ f : Op → Op → Op, ∀ (a b : ℂ) (i j : ℤ),
    f (fun p => a • mode i p) (fun p => b • mode j p) =
      fun p => (a*b) • mode (i+j) p := by sorry

end OMA.S_mo_358623
