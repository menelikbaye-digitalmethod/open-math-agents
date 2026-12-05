import Mathlib

/-!
# What is the Fourier transform in modular representation theory?

Source: https://mathoverflow.net/questions/457964
Credit: @marcusbuffett
-/

namespace OMA.S_mo_457964

open scoped BigOperators

open MonoidAlgebra

def block {k G : Type} [Field k] [Group G] (e : MonoidAlgebra k G) :=
  {x : MonoidAlgebra k G // x * e = x}

noncomputable def fourierCoordinate {k G : Type} [Field k] [Group G]
    (f : MonoidAlgebra k G) (e : MonoidAlgebra k G) : MonoidAlgebra k G :=
  f.coeff.sum fun g c => single g c * e

def centralIdempotent {R : Type} [Ring R] (e : R) : Prop :=
  e * e = e ∧ ∀ r : R, e * r = r * e

def primitiveCentral {R : Type} [Ring R] (e : R) : Prop :=
  e ≠ 0 ∧ ∀ a b : R, centralIdempotent a → centralIdempotent b →
    a * b = 0 → a + b = e → a = 0 ∨ b = 0

theorem main : ∀ (k G ι : Type) [Field k] [Group G] [Fintype G] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP k p], p ∣ Fintype.card G →
    ∀ e : ι → MonoidAlgebra k G,
      (∀ i x, e i * x = x * e i) →
      (∀ i, e i * e i = e i) →
      (∀ i, primitiveCentral (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) →
      ∑ i, e i = 1 →
      ∃ F : MonoidAlgebra k G ≃ (∀ i, block (e i)),
        (∀ f i, (F f i).val = fourierCoordinate f (e i)) ∧
        (∀ v, F.symm v = ∑ i, (v i).val) ∧
        (∀ f g i, (F (f * g) i).val = (F f i).val * (F g i).val) := by
  sorry

end OMA.S_mo_457964
