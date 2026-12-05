import Mathlib

/-! # Why may club Berkeley cardinals not be Berkeley?
https://mathoverflow.net/questions/421885 -/

namespace OMA.S_mo_421885

universe u

/-- The language with just the binary membership relation. -/
def memLanguage : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun n => PLift (n = 2)

abbrev Domain (M : ZFSet.{u}) := {x : ZFSet.{u} // x ∈ M}

instance (M : ZFSet.{u}) : memLanguage.Structure (Domain M) where
  funMap f := nomatch f
  RelMap r v := (v ⟨0, by have := r.down; omega⟩).val ∈
    (v ⟨1, by have := r.down; omega⟩).val

/-- An elementary self-embedding with least moved ordinal `κ` in its domain. -/
def HasCriticalPoint (M : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  ∃ (j : memLanguage.ElementaryEmbedding (Domain M) (Domain M))
    (hκ : κ.toZFSet ∈ M),
    j ⟨κ.toZFSet, hκ⟩ ≠ ⟨κ.toZFSet, hκ⟩ ∧
    ∀ (ξ : Ordinal.{u}), ξ < κ → ∀ hξ : ξ.toZFSet ∈ M,
      j ⟨ξ.toZFSet, hξ⟩ = ⟨ξ.toZFSet, hξ⟩

/-- Closed under nonzero limit points below `δ`, and strictly unbounded in `δ`. -/
def ClubIn (δ : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  C ⊆ Set.Iio δ ∧
  (∀ η < δ, ∃ ξ ∈ C, η < ξ) ∧
  (∀ b < δ, b ≠ 0 → (∀ η < b, ∃ ξ ∈ C, η < ξ ∧ ξ < b) → b ∈ C)

def IsClubBerkeley (δ : Ordinal.{u}) : Prop :=
  ∃ c : Cardinal.{u}, c.IsRegular ∧ c.ord = δ ∧
    ∀ C, ClubIn δ C → ∀ M : ZFSet.{u}, M.IsTransitive → δ.toZFSet ∈ M →
      ∃ κ ∈ C, HasCriticalPoint M κ

def IsBerkeley (δ : Ordinal.{u}) : Prop :=
  ∀ M : ZFSet.{u}, M.IsTransitive → δ.toZFSet ∈ M →
    ∀ η < δ, ∃ κ, η < κ ∧ κ < δ ∧ HasCriticalPoint M κ

theorem main : ∀ δ : Ordinal.{u}, IsClubBerkeley δ → IsBerkeley δ := by sorry

end OMA.S_mo_421885
