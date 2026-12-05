import Mathlib

/-!
# Multiplicities in tensor products and induction to the Drinfeld center

Source: https://mathoverflow.net/questions/328391 (Sébastien Palcoux, Questions 1 and 2)
Credit: @saphitv

The two questions ask whether every positive multiplicity occurs equally often
in the tensor-product coefficients for a fixed simple object and in the
corresponding row of the center-induction matrix. The first question concerns
finite groups, the second finite-dimensional complex Hopf C*-algebras.

For groups we use the description by conjugacy classes and representations of
centralizers. Forgetting the grading gives the corresponding induced group
representation, so Frobenius reciprocity expresses its entries by restriction.
See Section 2.2 of https://doi.org/10.1112/plms.12509 .
-/

namespace OMA.S_mo_328391

/-- Ordinary irreducible characters, with isomorphic representations counted once.
Characters are taken from actual finite-dimensional simple representations. -/
def IrrChar (G : Type) [Group G] :=
  {χ : G → ℂ // ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = χ}

/-- The multiplicity of the irreducible character ψ in θ. -/
noncomputable def multiplicity {G : Type} [Group G] [Fintype G] (ψ θ : G → ℂ) : ℂ :=
  (∑ g : G, ψ g⁻¹ * θ g) / (Fintype.card G : ℂ)

noncomputable def representative {G : Type} [Group G] (c : ConjClasses G) : G :=
  Classical.choose (ConjClasses.exists_rep c)

abbrev central {G : Type} [Group G] (g : G) := Subgroup.centralizer ({g} : Set G)

noncomputable abbrev centralFintype {G : Type} [Group G] [Fintype G] (g : G) :
    Fintype (central g) := Fintype.ofFinite _

/-- The simple objects of the center of Rep(G) are indexed by a conjugacy class
and an ordinary irreducible character of its centralizer. -/
abbrev CenterLabel (G : Type) [Group G] :=
  (c : ConjClasses G) × IrrChar (central (representative c))

/-- Frobenius reciprocity computes a center-induction matrix entry by restriction. -/
noncomputable def centerEntry {G : Type} [Group G] [Fintype G] (χ : IrrChar G)
    (l : CenterLabel G) : ℂ :=
  @multiplicity (central (representative l.1)) _ (centralFintype (representative l.1))
    l.2.val (fun h => χ.val h.val)

/-- Question 1. A bijection expresses equality of the two finite cardinalities. -/
def GroupEquality : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (χ : IrrChar G) (a : ℕ), 0 < a →
    Nonempty ({p : IrrChar G × IrrChar G //
        multiplicity χ.val (p.1.val * p.2.val) = a} ≃
      {l : CenterLabel G // centerEntry χ l = a})

namespace Hopf

open scoped TensorProduct Coalgebra Matrix
noncomputable section

/-- A finite-dimensional complex representation, in a chosen basis. -/
structure HRep (H : Type) [Ring H] [Algebra ℂ H] where
  dim : ℕ
  act : H →ₐ[ℂ] Matrix (Fin dim) (Fin dim) ℂ

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

/-- A left-left Yetter–Drinfeld module. Write the coaction on basis vector
`e j` as the sum of `coeff i j ⊗ e i`. The last equation is
`(h₁ v)₋₁ h₂ ⊗ (h₁ v)₀ = h₁ v₋₁ ⊗ h₂ v₀`, summed over the coproduct. -/
structure CenterRep (H : Type) [Ring H] [HopfAlgebra ℂ H] extends HRep H where
  coeff : Fin dim → Fin dim → H
  counit_coeff : ∀ i j, Coalgebra.counit (R := ℂ) (coeff i j) = if i = j then 1 else 0
  comul_coeff : ∀ i j, Coalgebra.comul (R := ℂ) (coeff i j) =
    ∑ l, coeff l j ⊗ₜ[ℂ] coeff i l
  compatible : ∀ (h : H) (i j : Fin dim),
    ∑ p ∈ (ℛ ℂ h).index, ∑ u, (act p.1 u j) • (coeff i u * p.2) =
    ∑ p ∈ (ℛ ℂ h).index, ∑ u, (act p.2 i u) • (p.1 * coeff u j)

/-- The dual operators encode the whole coaction, since linear functionals separate points. -/
def centerOperators (V : CenterRep H) :
    H ⊕ (H →ₗ[ℂ] ℂ) → Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  Sum.elim V.act (fun f i j => f (V.coeff i j))

/-- The coproduct gives the action of H on a tensor product. -/
def tensorOperators (V W : HRep H) (h : H) :
    Matrix (Fin V.dim × Fin W.dim) (Fin V.dim × Fin W.dim) ℂ :=
  ∑ p ∈ (ℛ ℂ h).index, Matrix.kronecker (V.act p.1) (W.act p.2)

variable {J I K : Type} [Fintype I] [Fintype K]

/-- Simplicity means that the matrices have no proper nonzero common invariant subspace. -/
def simpleOperators (A : J → Matrix I I ℂ) : Prop :=
  Nonempty I ∧ ∀ U : Submodule ℂ (I → ℂ),
    (∀ s v, v ∈ U → A s *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Ordinary H-linear maps, or maps intertwining both action and coaction
when the family consists of the operators of a center representation. -/
def intertwiners (A : J → Matrix I I ℂ) (B : J → Matrix K K ℂ) :
    Submodule ℂ (Matrix K I ℂ) where
  carrier := {T | ∀ s, B s * T = T * A s}
  zero_mem' := by simp
  add_mem' ha hb s := by simp only [Matrix.mul_add, Matrix.add_mul, ha s, hb s]
  smul_mem' r _ ha s := by simp only [Matrix.mul_smul, Matrix.smul_mul, ha s]

/-- Invertible intertwiner, in possibly different coordinate spaces. -/
def isoOperators [DecidableEq I] [DecidableEq K]
    (A : J → Matrix I I ℂ) (B : J → Matrix K K ℂ) : Prop :=
  ∃ (T : Matrix K I ℂ) (S : Matrix I K ℂ),
    T ∈ intertwiners A B ∧ S * T = 1 ∧ T * S = 1

/-- Each isomorphism class of simples occurs once. -/
def completeFamily {O : Type} (simple : O → Prop) (iso : O → O → Prop)
    {r : ℕ} (F : Fin r → O) : Prop :=
  (∀ i, simple (F i)) ∧ (∀ V, simple V → ∃! i, iso V (F i))

/-- The second question. In finite dimension the Drinfeld center of Rep(H)
is the category of Yetter–Drinfeld modules. Under this identification the
forgetful functor forgets the coaction, and its adjunction computes the entries
of the induction matrix by ordinary intertwiner dimensions. -/
def hopfMultiplicityQuestion : Prop :=
  ∀ (H : Type) [NormedRing H] [StarRing H] [CompleteSpace H] [CStarRing H]
    [HopfAlgebra ℂ H] [StarModule ℂ H] [FiniteDimensional ℂ H],
    (∀ (z : ℂ) (h : H), ‖z • h‖ ≤ ‖z‖ * ‖h‖) →
    (∀ h : H, Coalgebra.comul (R := ℂ) (star h) = star (Coalgebra.comul (R := ℂ) h)) →
    (∀ h : H, Coalgebra.counit (R := ℂ) (star h) = star (Coalgebra.counit (R := ℂ) h)) →
    ∀ (r s : ℕ) (V : Fin r → HRep H) (Z : Fin s → CenterRep H),
      completeFamily (fun T => simpleOperators T.act) (fun T U => isoOperators T.act U.act) V →
      completeFamily (fun T => simpleOperators (centerOperators T))
        (fun T U => isoOperators (centerOperators T) (centerOperators U)) Z →
      ∀ (k : Fin r) (a : ℕ), 0 < a →
        Nat.card {p : Fin r × Fin r //
          Module.finrank ℂ (intertwiners (V k).act (tensorOperators (V p.1) (V p.2))) = a} =
        Nat.card {l : Fin s // Module.finrank ℂ (intertwiners (V k).act (Z l).act) = a}

end

end Hopf

/-- The two universal equal-multiplicity assertions. -/
theorem main : GroupEquality ∧ Hopf.hopfMultiplicityQuestion := by
  sorry

end OMA.S_mo_328391
