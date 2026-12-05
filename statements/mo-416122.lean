import Mathlib
/-! # Constructing lax limits from lax limits
https://mathoverflow.net/questions/416122

Test both implications on a locally discrete 2-category. Its objects are all small
nonempty sets, arrows are functions and 2-cells are equalities. Hence all the
representing properties below are ordinary set-valued universal properties.
The test weight is terminal on the walking parallel pair: it is the coequalizer
of the two maps from the target-corepresentable to the source-corepresentable
(objectwise it identifies the two elements at the target). Thus it is essentially
finite. A terminal-weight lax limit here is exactly an ordinary diagram limit.
-/
namespace OMA.S_mo_416122
structure Obj where
  carrier : Type
  inhabited' : Nonempty carrier
instance : CoeSort Obj Type := ⟨Obj.carrier⟩
def Products : Prop := ∀ (I : Type) (D : I → Obj), ∃ (P : Obj) (π : ∀ i, P → D i), ∀ (X : Obj) (a : ∀ i, X → D i), ∃! u : X → P, ∀ i, π i ∘ u = a i
def Split : Prop := ∀ (X : Obj) (e : X → X), e ∘ e = e → ∃ (Y : Obj) (i : Y → X) (r : X → Y), i ∘ r = e ∧ r ∘ i = id
def ArrowLimits : Prop := ∀ (A B : Obj) (f : A → B), ∃ (L : Obj) (p : L → A) (q : L → B), f ∘ p = q ∧ ∀ (X : Obj) (a : X → A) (b : X → B), f ∘ a = b → ∃! u : X → L, p ∘ u = a ∧ q ∘ u = b
def PairLimits : Prop := ∀ (A B : Obj) (f g : A → B), ∃ (L : Obj) (p : L → A), f ∘ p = g ∘ p ∧ ∀ (X : Obj) (a : X → A), f ∘ a = g ∘ a → ∃! u : X → L, p ∘ u = a
theorem main : Products → Split → ArrowLimits → PairLimits := by sorry
end OMA.S_mo_416122
