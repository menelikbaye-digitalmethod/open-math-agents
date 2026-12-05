import Mathlib
/-! # An elementary embedding that is identic on cardinals
https://mathoverflow.net/questions/489815 -/
namespace OMA.S_mo_489815
universe u
abbrev V := ZFSet.{u}
/-- Membership formulas with parameters, using the definable ordered-pair operation. -/
inductive Term (n : ℕ) where
| var : Fin n → Term n
| pair : Term n → Term n → Term n
inductive F : ℕ → Type where
| mem {n} : Term n → Term n → F n
| eq {n} : Term n → Term n → F n
| imp {n} : F n → F n → F n
| bot {n} : F n
| ex {n} : F (n+1) → F n
def Term.val {n} (v : Fin n → V) : Term n → V
| .var i => v i
| .pair a b => (a.val v).pair (b.val v)
def F.holds (M : Set V) {n} (v : Fin n → V) : F n → Prop
| .mem a b => a.val v ∈ b.val v
| .eq a b => a.val v = b.val v
| .imp a b => a.holds M v → b.holds M v
| .bot => False
| .ex a => ∃ x ∈ M, a.holds M (Fin.cons x v)
theorem main : ¬ ∃ (M : Set V) (j : V → V) (κ : Ordinal),
    (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧ (∀ x, j x ∈ M) ∧
    (∀ n (φ : F n) (v : Fin n → V), φ.holds Set.univ v ↔ φ.holds M (j ∘ v)) ∧
    (∀ i < κ, j i.toZFSet = i.toZFSet) ∧ j κ.toZFSet ≠ κ.toZFSet ∧
    ∃ B : Cardinal, ∀ c ≥ B, j c.ord.toZFSet = c.ord.toZFSet := by sorry
end OMA.S_mo_489815
