import Mathlib

/-! Source: https://mathoverflow.net/questions/204519 -/

namespace OMA.S_mo_204519

open scoped BigOperators

def dot {n : ℕ} (x γ : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * γ i

def sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

def walsh {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) : ℤ :=
  ∑ x, (if f x then -1 else 1) * sign (dot x γ)

/-- The signed Walsh transform has its explicit zero-frequency coefficient.
Every nonzero coefficient has magnitude at most twice the support size.
When the support size is at most the dimension, this bound is attained at a
nonzero frequency, provided the dimension is positive. -/
theorem main :
    ∀ (n : ℕ) (f : (Fin n → ZMod 2) → Bool),
      let s := (Finset.univ.filter fun x => f x = true).card
      walsh f 0 = (2 : ℤ)^n - 2 * s ∧
      (∀ γ ≠ 0, |walsh f γ| ≤ 2 * (s : ℤ)) ∧
      (0 < n → s ≤ n → ∃ γ ≠ 0, |walsh f γ| = 2 * (s : ℤ)) := by sorry

end OMA.S_mo_204519
