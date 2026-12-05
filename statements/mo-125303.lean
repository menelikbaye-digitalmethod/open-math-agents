import Mathlib
/-! # Hopf Algebra Pairings and Module-Comodule-Equivalences
https://mathoverflow.net/questions/125303

In group-like coordinates on the complex group Hopf algebra of ℤ the coproduct is diagonal, the counit is one and the antipode negates the exponent. Thus the bicharacter identities are the Hopf pairing axioms on basis elements. In the regular representation the orbit of the identity basis vector under these elements consists of all basis vectors. Even the coaction tensor of this single vector cannot exist.
-/
namespace OMA.S_mo_125303
abbrev A := ℤ →₀ ℂ
noncomputable def e (i : ℤ) : A := Finsupp.single i 1
noncomputable def b (i j : ℤ) : ℂ := (2 : ℂ) ^ (i*j)
noncomputable def pair : A →ₗ[ℂ] A →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun i => Finsupp.linearCombination ℂ (b i))
noncomputable def contract (i : ℤ) : TensorProduct ℂ A A →ₗ[ℂ] A := TensorProduct.lift ((LinearMap.lsmul ℂ A).flip.compl₂ (pair (e (-i))))
theorem main :
  ((∀ i j, pair (e i) (e j) = b i j) ∧
   (∀ i j k, b (i+j) k = b i k * b j k ∧ b i (j+k) = b i j * b i k) ∧
   (∀ i, b 0 i = 1 ∧ b i 0 = 1) ∧
   (∀ x, (∀ y, pair x y = 0) → x = 0) ∧
   (∀ y, (∀ x, pair x y = 0) → y = 0)) ∧
  ¬ ∃ z : TensorProduct ℂ A A, ∀ i, contract i z = e i := by sorry
end OMA.S_mo_125303
