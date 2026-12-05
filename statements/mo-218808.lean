import Mathlib

namespace OMA.S_mo_218808

universe u v

/-- The relation defining the associated bundle `G ×_H V`. -/
def assocRel (G : Type u) [Group G] (H : Subgroup G) (V : Type v) [MulAction H V] :
    G × V → G × V → Prop :=
  fun p q => ∃ h : H, q.1 = p.1 * (h : G) ∧ q.2 = (h⁻¹ : H) • p.2

/-- The setoid whose quotient is the associated bundle `G ×_H V`. -/
def assocSetoid (G : Type u) [Group G] (H : Subgroup G) (V : Type v) [MulAction H V] :
    Setoid (G × V) where
  r := assocRel G H V
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro p
      refine ⟨1, ?_, ?_⟩
      · simp
      · simp
    · intro p q hpq
      rcases hpq with ⟨h, hq1, hq2⟩
      refine ⟨h⁻¹, ?_, ?_⟩
      · rw [hq1]
        simp [mul_assoc]
      · rw [hq2]
        simp
    · intro p q r hpq hqr
      rcases hpq with ⟨h, hq1, hq2⟩
      rcases hqr with ⟨k, hr1, hr2⟩
      refine ⟨h * k, ?_, ?_⟩
      · rw [hr1, hq1]
        simp [mul_assoc]
      · rw [hr2, hq2]
        simp [mul_smul]

/-- The associated bundle `G ×_H V`. -/
def AssociatedBundle (G : Type u) [Group G] (H : Subgroup G) (V : Type v)
    [MulAction H V] : Type (max u v) :=
  Quotient (assocSetoid G H V)

/-- The relation defining the right coset space `G/H`. -/
def rightCosetRel (G : Type u) [Group G] (H : Subgroup G) : G → G → Prop :=
  fun a b => ∃ h : H, b = a * (h : G)

/-- The setoid whose quotient is the right coset space `G/H`. -/
def rightCosetSetoid (G : Type u) [Group G] (H : Subgroup G) : Setoid G where
  r := rightCosetRel G H
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro a
      exact ⟨1, by simp⟩
    · intro a b hab
      rcases hab with ⟨h, hb⟩
      refine ⟨h⁻¹, ?_⟩
      rw [hb]
      simp [mul_assoc]
    · intro a b c hab hbc
      rcases hab with ⟨h, hb⟩
      rcases hbc with ⟨k, hc⟩
      refine ⟨h * k, ?_⟩
      rw [hc, hb]
      simp [mul_assoc]

/-- The right coset space `G/H`. -/
def RightCoset (G : Type u) [Group G] (H : Subgroup G) : Type u :=
  Quotient (rightCosetSetoid G H)

/-- The condition that the `H`-representation on `V` extends to a `G`-representation. -/
def ExtendsRepresentation (G : Type u) [Group G] (H : Subgroup G) (V : Type v)
    [MulAction H V] [MulAction G V] : Prop :=
  ∀ (h : H) (v : V), (h : G) • v = h • v

/--
If a representation of a subgroup `H ≤ G` on `V` extends to a representation of `G`,
then the associated bundle `G ×_H V → G/H` is trivial.
-/
theorem main :
    ∀ (G : Type u) [Group G] (H : Subgroup G) (V : Type v)
      [MulAction H V] [MulAction G V],
      ExtendsRepresentation G H V →
      Nonempty (AssociatedBundle G H V ≃ RightCoset G H × V) := by
  sorry

end OMA.S_mo_218808
