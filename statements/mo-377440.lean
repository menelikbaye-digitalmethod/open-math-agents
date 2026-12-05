import Mathlib
/-! # Uncountable Mittag-Leffler condition?
https://mathoverflow.net/questions/377440 -/
namespace OMA.S_mo_377440
universe u v
abbrev Idx (k : Cardinal.{u}) := {a : Ordinal.{u} // a < k.ord}
structure System (I : Type*) [LinearOrder I] (A : I → Type v) [∀ i, AddCommGroup (A i)] where
  f : ∀ i j, i ≤ j → A j →+ A i
  ident : ∀ i x, f i i le_rfl x = x
  comp : ∀ i j l h g x, f i j h (f j l g x) = f i l (h.trans g) x
variable {I : Type*} [LinearOrder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
def Lift (S : System I A) (Y : ∀ i, AddSubgroup (A i)) : Prop := ∀ j (a : ∀ i, i < j → A i), (∀ i h, a i h ∈ Y i) → (∀ i l (h : i < l) (g : l < j), S.f i l h.le (a l g) = a i (h.trans g)) → ∃ x ∈ Y j, ∀ i (h : i < j), S.f i j h.le x = a i h
 def Vanish (S : System I A) : Prop := ∀ c : ∀ i j, i < j → A i, (∀ i j l (h : i < j) (g : j < l), c i l (h.trans g) = c i j h + S.f i j h.le (c j l g)) → ∃ x : ∀ i, A i, ∀ i j (h : i < j), c i j h = x i - S.f i j h.le (x j)
theorem main : ∀ (k : Cardinal.{u}) (_ : k.IsRegular) (_ : Cardinal.aleph0 < k) (A : Idx k → Type v) [∀ i, AddCommGroup (A i)] (S : System (Idx k) A), (∃ Y : ∀ i, AddSubgroup (A i), Lift S Y ∧ ∀ i j (h : i < j) x, S.f i j h.le x ∈ Y i) → Vanish S := by sorry
end OMA.S_mo_377440
