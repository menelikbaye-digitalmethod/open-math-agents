import Mathlib
/-! # Is there Calculus for (Almost) Continuous functions?
https://mathoverflow.net/questions/291370
-/
namespace OMA.S_mo_291370

def Gap {X : Type*} (e : ℝ) (f : X → ℝ) := ∀ i j, f i ≠ f j → e < |f i - f j|

def Other {X : Type*} (f g : X → ℝ) (a i : X) := f i ≠ f a ∨ g i ≠ g a

def Meet {X : Type*} (f g : X → ℝ) (a i : X) (t : ℝ) := f a + g a*t = f i + g i*t

theorem main :
 (∀ (X : Type) [Finite X] (e C : ℝ) (f g : X → ℝ) (a : X), 0 < e → (∀ i, 0 ≤ f i ∧ 0 ≤ g i) → Gap e f → Gap e g → (∃ i, Other f g a i) → (∀ i, Other f g a i → ∃ t, Meet f g a i t) → ∃ i, Other f g a i ∧ Meet f g a i ((f i-f a)/(g a-g i)) ∧ ∀ j t, Other f g a j → Meet f g a j t → |C-(f i-f a)/(g a-g i)| ≤ |C-t|) ∧
 (∀ e C : ℝ, 0 < e → ∃ (f g : Bool → ℝ), (∀ i, 0 ≤ f i ∧ 0 ≤ g i) ∧ Gap e f ∧ Gap e g ∧ Other f g false true ∧ Meet f g false true C) := by sorry
end OMA.S_mo_291370
