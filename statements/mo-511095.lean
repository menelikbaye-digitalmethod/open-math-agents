import Mathlib

/-!
# A conjecture on formulas in large subdirect powers

Source: https://mathoverflow.net/questions/511095
Credit: Sudharsan Rajendiran

Conjecture formulated by the asker. Let X be an L-structure and let Y be a substructure of the power
X^κ (κ any index set) such that for every finite F ⊆ κ the projection Y → X^F is surjective.
Then for every L-formula φ(x) in one free variable there are an L-formula φ'(x) in one free variable
and a natural number n such that for every y = (y_i) ∈ Y there are indices i_1, …, i_n ∈ κ
(repetitions allowed) with Y ⊨ φ(y) iff X^n ⊨ φ'((y_{i_1}, …, y_{i_n})).

Formalization conventions:
* Powers X^I are I → X with the coordinatewise structure: function symbols act coordinatewise and a
  relation holds iff it holds in every coordinate (the standard direct-product structure).
* Y is a `FirstOrder.Language.Substructure` of κ → X, with its induced structure.
* Surjectivity of π_F for finite F: every g : κ → X agrees on F with some element of Y.
* Formulas in one free variable are `L.Formula Unit`. The choice of φ' and n is uniform in y; the
  indices may depend on y. Languages, structures and index types are taken in `Type`.
-/

namespace OMA.S_mo_511095

open FirstOrder FirstOrder.Language

/-- The direct power structure on I → X (coordinatewise functions and relations). -/
instance powStructure {L : FirstOrder.Language.{0, 0}} {X : Type} [L.Structure X] (I : Type) :
    L.Structure (I → X) where
  funMap f xs := fun i => Structure.funMap f (fun j => xs j i)
  RelMap r xs := ∀ i, Structure.RelMap r (fun j => xs j i)

theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (X : Type) [L.Structure X] (κ : Type) (Y : L.Substructure (κ → X)),
      (∀ (F : Finset κ) (g : κ → X), ∃ y ∈ Y, ∀ i ∈ F, y i = g i) →
      ∀ φ : L.Formula Unit, ∃ φ' : L.Formula Unit, ∃ n : ℕ,
        ∀ y : Y, ∃ idx : Fin n → κ,
          (φ.Realize (fun _ => y) ↔
            φ'.Realize (M := Fin n → X) (fun _ => fun j => (y : κ → X) (idx j))) := by
  sorry

end OMA.S_mo_511095
