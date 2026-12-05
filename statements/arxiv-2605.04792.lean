import Mathlib

/-!
# Dixit–Pasupulati's zero genus density conjecture

Source: https://arxiv.org/html/2605.04792v2, Conjecture 1.4.
Credit: @kumagi
-/

namespace OMA.S_arxiv_2605_04792

open Set Filter
open scoped NumberField Topology

abbrev Subfield := IntermediateField ℚ (AlgebraicClosure ℚ)

/-- Finite subextensions in a fixed algebraic closure. -/
abbrev NumberSubfield := {K : Subfield // FiniteDimensional ℚ K}

instance (K : NumberSubfield) : NumberField K.val where
  to_charZero := inferInstance
  to_finiteDimensional := K.property

def AbelianStep (A B : Subfield) : Prop :=
  ∃ h : A < B,
    letI : Algebra A B := (IntermediateField.inclusion h.le).toRingHom.toAlgebra
    IsAbelianGalois A B

/-- A chain from ℚ to K with at least one strict abelian extension. -/
def HasAbelianTower (K : Subfield) : Prop :=
  ∃ fields : List Subfield,
    2 ≤ fields.length ∧ fields.head? = some ⊥ ∧ fields.getLast? = some K ∧
      fields.IsChain AbelianStep

/-- The degrees of composita with absolutely abelian fields that are
unramified over K at the finite places, as in Section 1. -/
def genusDegrees (K : NumberSubfield) : Set ℕ :=
  {r | ∃ A : NumberSubfield, IsAbelianGalois ℚ A.val ∧
    let L := K.val ⊔ A.val
    letI : Algebra K.val L :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
    Algebra.Unramified (𝓞 K.val) (𝓞 L) ∧ Module.finrank K.val L = r}

/-- The degree of the maximal compositum in the definition of the genus field. -/
def HasGenus (K : NumberSubfield) (t : ℕ) : Prop :=
  IsGreatest (genusDegrees K) t

/-- The conjecture stipulates that the degree equals the order of G.
The degree of the normal closure is then already the degree of K.
Distinct normal subfields of the fixed closure are nonisomorphic over ℚ,
so each field in the family is represented once. -/
def family (G : Type*) [Group G] (n : ℕ) (X : ℝ) : Set NumberSubfield :=
  {K | Module.finrank ℚ K.val = n ∧ IsGalois ℚ K.val ∧
      Nonempty ((K.val ≃ₐ[ℚ] K.val) ≃* G) ∧
      (NumberField.discr K.val).natAbs ≤ X ∧ HasAbelianTower K.val}

/-- Density relative to the abelian-tower family, with empty counts giving zero. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G] (n t : ℕ),
    Nat.card G = n → 0 < t →
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2605_04792
