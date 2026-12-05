import Mathlib
/-! # Can this weakish system of arithmetic express multiplication for second-sort numbers?
https://mathoverflow.net/questions/394324 -/
namespace OMA.S_mo_394324
inductive T where
| zero | var (i : ℕ) | app (j : ℕ) (t : T)
inductive P where
| eq (t u : T) | lt (t u : T) | neg (p : P) | conj (p q : P) | allN (p : P) | allF (p : P)
structure M where
  N : Type
  F : Type
  z : N
  f0 : F
  lt : N → N → Prop
  ap : F → N → N
def push {α : Type} (x : α) (v : ℕ → α) : ℕ → α
| 0 => x
| i+1 => v i
def term (m : M) (v : ℕ → m.N) (w : ℕ → m.F) : T → m.N
| .zero => m.z
| .var i => v i
| .app j t => m.ap (w j) (term m v w t)
def sat (m : M) (v : ℕ → m.N) (w : ℕ → m.F) : P → Prop
| .eq t u => term m v w t = term m v w u
| .lt t u => m.lt (term m v w t) (term m v w u)
| .neg p => ¬ sat m v w p
| .conj p q => sat m v w p ∧ sat m v w q
| .allN p => ∀ x, sat m (push x v) w p
| .allF p => ∀ f, sat m v (push f w) p
def succR (m : M) (x y : m.N) := m.lt x y ∧ ¬ ∃ z, m.lt x z ∧ m.lt z y
def theory (m : M) : Prop :=
  (∀ x, ¬ m.lt x m.z) ∧ (∀ x y, x = y ∨ m.lt x y ∨ m.lt y x) ∧
  (∀ x y z, m.lt x y → m.lt y z → m.lt x z) ∧
  (∀ p v w, sat m (push m.z v) w p → (∀ x y, sat m (push x v) w p → succR m x y → sat m (push y v) w p) → ∀ x, sat m (push x v) w p) ∧
  (∀ f c i, ∃ g, m.ap g i = c ∧ ∀ x, x ≠ i → m.ap f x = m.ap g x) ∧
  (∃ x, ∀ y, x = y ∨ m.lt y x)
def num (m : M) : ℕ → m.N → Prop
| 0, x => x = m.z
| n+1, x => ∃ y, num m n y ∧ succR m y x
def digits (m : M) (s n : ℕ) (f : m.F) := ∀ i ≤ Nat.log s n, ∃ x, num m i x ∧ num m ((n / s^i) % s) (m.ap f x)
/-- Validity in all models expresses theoremhood by first-order completeness. -/
def prov (s a b c : ℕ) (p : P) := ∀ m, theory m → ∀ v w, digits m s a (w 0) → digits m s b (w 1) → digits m s c (w 2) → sat m v w p
theorem main : ∀ s : ℕ, 1 < s → ∃ p : P, ∀ a b c : ℕ, a*b = c ↔ prov s a b c p := by sorry
end OMA.S_mo_394324
