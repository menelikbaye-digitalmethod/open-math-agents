import Mathlib

namespace OMA.S_mo_472243

/-- Inhabited, rounded, separated and located rational cuts. -/
structure Cut where
  lo : ℚ → Prop
  hi : ℚ → Prop
  hasLo : ∃ p, lo p
  hasHi : ∃ q, hi q
  down : ∀ {p q}, p < q → lo q → lo p
  up : ∀ {p q}, p < q → hi p → hi q
  roundLo : ∀ {p}, lo p → ∃ q, p < q ∧ lo q
  roundHi : ∀ {q}, hi q → ∃ p, p < q ∧ hi p
  sep : ∀ {p q}, lo p → hi q → p < q
  located : ∀ {p q}, p < q → lo p ∨ hi q

def Below (x y : Cut) : Prop :=
  (∀ q, x.lo q → y.lo q) ∧ (∀ q, y.hi q → x.hi q)

/-- Openness in the topology with rational open intervals as a basis. -/
def OpenSet (U : Cut → Prop) : Prop :=
  ∀ x, U x → ∃ a b, x.lo a ∧ x.hi b ∧ ∀ y, y.lo a → y.hi b → U y

/-- Every indexed open cover admits a finitely enumerable subcover. -/
def CompactSet (S : Cut → Prop) : Prop :=
  ∀ (I : Type) (U : I → Cut → Prop), (∀ i, OpenSet (U i)) →
    (∀ x, S x → ∃ i, U i x) →
    ∃ indices : List I, ∀ x, S x → ∃ i ∈ indices, U i x

theorem main :
    ∀ (trans : ∀ {p q r : ℚ}, p < q → q < r → p < r)
    (between : ∀ {p q : ℚ}, p < q → ∃ r, p < r ∧ r < q)
    (above : ∀ p : ℚ, ∃ q, p < q),
    ∀ S : Cut → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → Below x b) →
      CompactSet S → ∃ s : Cut, (∀ x, S x → Below x s) ∧
        (∀ q : ℚ, s.lo q → ∃ x, S x ∧ x.lo q) := by
  sorry

end OMA.S_mo_472243
