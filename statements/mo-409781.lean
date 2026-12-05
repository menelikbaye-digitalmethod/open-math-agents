import Mathlib

/-! # Bounds on exponential and character sums of ratio of linear recurrences
https://mathoverflow.net/questions/409781 -/

namespace OMA.S_mo_409781
open scoped BigOperators

/-- A recurrence with a nonzero trailing coefficient, indexed from 1. -/
def Recurs {F : Type*} [Field F] (n : ℕ) (a : ℕ → F) : Prop :=
  ∃ c : Fin n → F, (∃ i : Fin n, i.val = 0 ∧ c i ≠ 0) ∧
    ∀ x : ℕ, 1 ≤ x → a (x+n) = ∑ i : Fin n, c i * a (x+i.val)

def HasOrder {F : Type*} [Field F] (n : ℕ) (a : ℕ → F) : Prop :=
  Recurs n a ∧ ∀ k < n, ¬ Recurs k a

def HasPeriod {F : Type*} [Field F] (t : ℕ) (a : ℕ → F) : Prop :=
  0 < t ∧ (∀ x : ℕ, 1 ≤ x → a (x+t) = a x) ∧
    ∀ s : ℕ, 0 < s → s < t → ¬ (∀ x : ℕ, 1 ≤ x → a (x+s) = a x)

def support {F : Type*} [Field F] [DecidableEq F] (t : ℕ) (b : ℕ → F) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun x => b x ≠ 0)

/-- The number of nonzero denominator terms is the sharp upper bound, for
both characters, even with the denominator and exact order and period fixed.
In fact every nonzero scalar multiple of the denominator attains both bounds. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (χ : AddChar F ℂ) (ψ : MulChar F ℂ),
      (∃ z, χ z ≠ 1) → (∃ z : F, z ≠ 0 ∧ ψ z ≠ 1) →
      ∀ (n t : ℕ) (b : ℕ → F), HasOrder n b → HasPeriod t b →
      (∀ a : ℕ → F, HasOrder n a → HasPeriod t a →
        ‖∑ x ∈ support t b, χ (a x / b x)‖ ≤ ((support t b).card : ℝ) ∧
        ‖∑ x ∈ support t b, ψ (a x / b x)‖ ≤ ((support t b).card : ℝ)) ∧
      (∀ v : F, v ≠ 0 →
        HasOrder n (fun x => v * b x) ∧ HasPeriod t (fun x => v * b x) ∧
        ‖∑ x ∈ support t b, χ ((v * b x) / b x)‖ = ((support t b).card : ℝ) ∧
        ‖∑ x ∈ support t b, ψ ((v * b x) / b x)‖ = ((support t b).card : ℝ)) := by sorry

end OMA.S_mo_409781
