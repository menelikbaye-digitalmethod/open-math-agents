import Mathlib
/-! # Π¹₀-weakly indescribable cardinals are exactly the regulars
Source: https://mathoverflow.net/questions/77617
-/
namespace OMA.S_mo_77617
open FirstOrder
inductive Rel : ℕ → Type
| mem : Rel 2
| pred : Rel 1

def L : Language := ⟨fun _ => Empty, Rel⟩

def structureOn (a : Ordinal) (R : Set Ordinal) : L.Structure (Set.Iio a) where
  funMap := fun f => nomatch f
  RelMap := fun {n} r v => match r with
    | .mem => v 0 < v 1
    | .pred => (v 0).val ∈ R

def Holds (φ : L.Sentence) (a : Ordinal) (R : Set Ordinal) : Prop :=
  letI := structureOn a R
  φ.Realize (Set.Iio a)

def Weak (k : Cardinal) : Prop := ∀ (φ : L.Sentence) (R : Set Ordinal), R ⊆ Set.Iio k.ord → Holds φ k.ord R → ∃ a < k.ord, Holds φ a (R ∩ Set.Iio a)

theorem main : ∀ k : Cardinal, Weak k ↔ k.IsRegular := by sorry
end OMA.S_mo_77617
