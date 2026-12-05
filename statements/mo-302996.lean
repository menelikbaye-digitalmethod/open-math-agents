import Mathlib
/-! # What is the consistency limit of accumulative typing below ω₁ᶜᴷ?
https://mathoverflow.net/questions/302996

We present formulas with numbered variables and capture-avoiding de Bruijn binding.
Indexing by the order type forgets the inessential choice of ordinal notation.
-/
namespace OMA.S_mo_302996
inductive Form (a : Ordinal) where
| eq (v w : Nat)
| mem (v w : Nat)
| typed (i : {i : Ordinal // i < a}) (v : Nat)
| neg (p : Form a)
| conj (p q : Form a)
| ex (p : Form a)
def val {a : Ordinal} {D : Type} (m : D → D → Prop) (t : Ordinal → D → Prop) : Form a → (Nat → D) → Prop
| .eq v w, e => e v = e w
| .mem v w, e => m (e v) (e w)
| .typed i v, e => t i.val (e v)
| .neg p, e => ¬ val m t p e
| .conj p q, e => val m t p e ∧ val m t q e
| .ex p, e => ∃ x, val m t p (fun n => Nat.casesOn n x e)
structure Models (a : Ordinal) (D : Type) (m : D → D → Prop) (t : Ordinal → D → Prop) : Prop where
  ext : ∀ x y, (∀ z, m z x ↔ m z y) → x = y
  comp : ∀ i, i + 1 < a → ∀ (p : Form a) (e : Nat → D), ∃ x, t (i+1) x ∧ ∀ y, m y x ↔ t i y ∧ val m t p (fun n => Nat.casesOn n y e)
  member : ∀ i, i + 1 < a → ∀ x y, m y x → (t (i+1) x ↔ t i y)
  accum : ∀ i j, i < j → j < a → ∀ x, t i x → t j x
  ground : 0 < a → ∀ x, t 0 x → ∀ y, ¬ m y x

theorem main : ∀ a : Ordinal, (∃ (D : Type) (_ : Nonempty D) (m : D → D → Prop) (t : Ordinal → D → Prop), Models a D m t) ↔ a ≤ 3 := by sorry
end OMA.S_mo_302996
