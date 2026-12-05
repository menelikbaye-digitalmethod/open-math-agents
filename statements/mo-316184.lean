import Mathlib

/-! # The surreal numbers under a change of universe
https://mathoverflow.net/questions/316184

In the sign-expansion presentation of the surreals, changing from a transitive
set universe to its ambient universe gives a strict enlargement and changes the
induced order topology: zero becomes isolated among the old numbers. Here `old`
is the collection of old sign expansions and `height` is the old ordinal height.
We allow arbitrary old sign functions rather than assuming that all ambient sign
functions of old length belong to the old universe. The two explicit new bounds
are minus followed by pluses and plus followed by minuses, of length `height`.
The lexicographic comparison places an absent sign between minus and plus.
-/
namespace OMA.S_mo_316184
universe u
structure SignExpansion where
  length : Ordinal.{u}
  signs : {i : Ordinal.{u} // i < length} → Bool
noncomputable def digit (s : SignExpansion.{u}) (i : Ordinal.{u}) : ℤ :=
  if h : i < s.length then if s.signs ⟨i, h⟩ then 1 else -1 else 0
def SignLT (s t : SignExpansion.{u}) : Prop :=
  ∃ i : Ordinal.{u}, (∀ j < i, digit s j = digit t j) ∧ digit s i < digit t i
def zeroExpansion : SignExpansion.{u} := ⟨0, fun _ => false⟩
def ordinalExpansion (a : Ordinal.{u}) : SignExpansion.{u} := ⟨a, fun _ => true⟩
theorem main :
    ∀ (old : Set SignExpansion.{u}) (height : Ordinal.{u}),
      0 < height → (∀ s ∈ old, s.length < height) →
      (∀ a < height, ordinalExpansion a ∈ old) →
      (∀ a < height, SignLT (ordinalExpansion a) (ordinalExpansion height)) ∧
      ordinalExpansion height ∉ old ∧
      ∃ lo hi : SignExpansion.{u},
        lo ∉ old ∧ hi ∉ old ∧ SignLT lo zeroExpansion ∧ SignLT zeroExpansion hi ∧
        ∀ s ∈ old, (SignLT lo s ∧ SignLT s hi ↔ s = zeroExpansion) := by
  sorry
end OMA.S_mo_316184
