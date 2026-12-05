import OMAStatements.S_mo_130089
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink

/-! # Comparison by the additive quotient type of an order -/

namespace OMA.R_mo_130089_R1

open OMA.S_mo_130089

private theorem count_by_property {R : Type*} [Ring R] (i : ℕ) (P : Subring R → Prop) :
    subringCount R i =
      {S : Subring R | S.toAddSubgroup.index = i ∧ P S}.encard +
      {S : Subring R | S.toAddSubgroup.index = i ∧ ¬ P S}.encard := by
  have hd : Disjoint {S : Subring R | S.toAddSubgroup.index = i ∧ P S}
      {S : Subring R | S.toAddSubgroup.index = i ∧ ¬ P S} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  rw [← Set.encard_union_eq hd, subringCount]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun h => (em (P S)).elim (fun hp => Or.inl ⟨h, hp⟩)
    (fun hp => Or.inr ⟨h, hp⟩), fun h => h.elim And.left And.left⟩

private theorem count_equiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (i : ℕ) :
    subringCount R i = subringCount S i := by
  let E : Subring R ≃ Subring S :=
    { toFun := fun T => T.map (e : R →+* S)
      invFun := fun T => T.map (e.symm : S →+* R)
      left_inv := by intro T; ext x; simp
      right_inv := by intro T; ext x; simp }
  unfold subringCount
  rw [← Set.encard_preimage_of_bijective E.bijective
    {T : Subring S | T.toAddSubgroup.index = i}]
  congr 1
  ext T
  change T.toAddSubgroup.index = i ↔
    (T.toAddSubgroup.map (e.toAddEquiv : R →+ S)).index = i
  rw [AddSubgroup.index_map_equiv]

-- Quotients killed by p² are controlled by one layer of stable subspaces.
-- With at most two generators the lifted quotient has rank at most two.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    {S : Subring (NumberField.RingOfIntegers K) | S.toAddSubgroup.index = p ^ r ∧
      ((∀ x : NumberField.RingOfIntegers K, p ^ 2 • x ∈ S) ∨
        ∃ g h : NumberField.RingOfIntegers K, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard ≤
    {S : Subring (Fin (Module.finrank ℚ K) → ℤ) | S.toAddSubgroup.index = p ^ r ∧
      ((∀ x : Fin (Module.finrank ℚ K) → ℤ, p ^ 2 • x ∈ S) ∨
        ∃ g h : Fin (Module.finrank ℚ K) → ℤ, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard

-- The remaining quotients have exponent at least p³ and need at least
-- three generators. Their additional layers carry multiplication constraints.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    {S : Subring (NumberField.RingOfIntegers K) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : NumberField.RingOfIntegers K, p ^ 2 • x ∈ S) ∨
        ∃ g h : NumberField.RingOfIntegers K, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard ≤
    {S : Subring (Fin (Module.finrank ℚ K) → ℤ) | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : Fin (Module.finrank ℚ K) → ℤ, p ^ 2 • x ∈ S) ∨
        ∃ g h : Fin (Module.finrank ℚ K) → ℤ, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard

theorem main : H1 → H2 → type_of% @OMA.S_mo_130089.main := by
  intro hsmall hlarge K _ _ p r hp hu
  let : Small.{0} K := small_of_injective ((Module.finBasis ℚ K).equivFun.injective)
  let L := Shrink.{0} K
  let e : L ≃+* K := Shrink.ringEquiv K
  let : NumberField L := NumberField.of_ringEquiv K L e.symm
  have hd := NumberField.discr_eq_discr_of_ringEquiv L e
  have hf : Module.finrank ℚ L = Module.finrank ℚ K :=
    (SemilinearEquivClass.semilinearEquiv e : L ≃ₗ[ℚ] K).finrank_eq
  rw [← count_equiv (NumberField.RingOfIntegers.mapRingEquiv e) (p ^ r), ← hf]
  have hlu : ¬ ((p : ℤ) ∣ NumberField.discr L) := by simpa only [hd] using hu
  rw [count_by_property (p ^ r) (fun S : Subring (NumberField.RingOfIntegers L) =>
    (∀ x : NumberField.RingOfIntegers L, p ^ 2 • x ∈ S) ∨
        ∃ g h : NumberField.RingOfIntegers L, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)]
  rw [count_by_property (p ^ r) (fun S : Subring (Fin (Module.finrank ℚ L) → ℤ) =>
    (∀ x : Fin (Module.finrank ℚ L) → ℤ, p ^ 2 • x ∈ S) ∨
        ∃ g h : Fin (Module.finrank ℚ L) → ℤ, ∀ x, ∃ k l : ℤ, x - k • g - l • h ∈ S)]
  exact add_le_add (hsmall L p r hp hlu) (hlarge L p r hp hlu)

end OMA.R_mo_130089_R1
