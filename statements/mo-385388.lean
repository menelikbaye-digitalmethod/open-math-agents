import Mathlib

/-!
# Stationary and club forms of Chang's conjecture

Jing Zhang, https://mathoverflow.net/questions/385388/martins-maximum-implies-stationary-club-changs-conjecture.
Martin's Maximum is expressed using stationary-set-preserving complete Boolean
algebras. A Boolean-valued subset of `ω₁` specifies the truth value of
membership at each ordinal below `ω₁`.
-/

namespace OMA.S_mo_385388

universe u

noncomputable def omegaOne : Ordinal.{u} := (Cardinal.aleph 1).ord
noncomputable def omegaTwo : Ordinal.{u} := (Cardinal.aleph 2).ord

abbrev Below (δ : Ordinal.{u}) := Set.Iio δ

/-- Boolean truth value that the named set is cofinal below `δ`. -/
def cofinalValue {B : Type u} [CompleteBooleanAlgebra B]
    (name : Below omegaOne.{u} → B) (δ : Ordinal.{u}) : B :=
  ⨅ a : {a : Below omegaOne.{u} // a.val < δ},
    ⨆ b : {b : Below omegaOne.{u} // a.val.val < b.val ∧ b.val < δ}, name b.val

/-- The named set is cofinal in `ω₁` and contains each nonzero limit point. -/
noncomputable def clubValue {B : Type u} [CompleteBooleanAlgebra B]
    (name : Below omegaOne.{u} → B) : B :=
  cofinalValue name omegaOne.{u} ⊓
    (⨅ a : {a : Below omegaOne.{u} // a.val ≠ 0},
      (cofinalValue name a.val.val)ᶜ ⊔ name a.val)

/-- Every Boolean-valued club meets each ground-model stationary subset of `ω₁`. -/
def PreservesStationarySets (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ S : Set (Below omegaOne.{u}), IsStationary S →
    ∀ name : Below omegaOne.{u} → B, clubValue name ≤ ⨆ a : S, name a.val

def MartinMaximum : Prop :=
  ∀ (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B],
    PreservesStationarySets B →
    ∀ D : Below omegaOne.{u} → Set B,
      (∀ i, ∀ b : B, b ≠ ⊥ → ∃ c ∈ D i, c ≠ ⊥ ∧ c ≤ b) →
      ∃ G : Set B, ⊤ ∈ G ∧ ⊥ ∉ G ∧
        (∀ a ∈ G, ∀ b, a ≤ b → b ∈ G) ∧
        (∀ a ∈ G, ∀ b ∈ G, a ⊓ b ∈ G) ∧
        (∀ i, (G ∩ D i).Nonempty)

def ChangWith (condition : (δ : Ordinal.{u}) → Set (Below δ) → Prop) : Prop :=
  ∀ f : Finset (Below omegaTwo.{u}) → Below omegaOne.{u},
    ∃ (X : Set (Below omegaTwo.{u})) (δ : Ordinal.{u}),
      Nonempty (Below omegaOne.{u} ≃o ↥X) ∧
      IsLUB (Subtype.val '' X) δ ∧
      condition δ (Subtype.val ⁻¹' (Subtype.val '' X)) ∧
      (f '' {s | ∀ a ∈ s, a ∈ X}).Countable

/-- The stationary and closed strengthenings, respectively. -/
theorem main : MartinMaximum.{u} →
    ChangWith.{u} (fun _ S => IsStationary S) ∧
    ChangWith.{u} (fun _ S => DirSupClosed S) := by
  sorry

end OMA.S_mo_385388
