import Mathlib

/-! Source: https://mathoverflow.net/questions/374497 -/

open scoped Padic
open Function

namespace OMA.S_mo_374497

def torsion (p : ℕ) [Fact p.Prime] (f : PadicAlgCl p → PadicAlgCl p)
    (n : ℕ) : Set (PadicAlgCl p) :=
  {x | ‖x‖ < 1 ∧ f^[n] x = 0 ∧ f^[n-1] x ≠ 0}

def preFixed (p : ℕ) [Fact p.Prime] (f : PadicAlgCl p → PadicAlgCl p)
    (n : ℕ) : Set (PadicAlgCl p) :=
  {x | ‖x‖ < 1 ∧ f^[n] x = f^[n-1] x}

/-- The question of whether the exact-order torsion points and the
points fixed after the preceding iterate are in bijection. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (a : ℕ → PadicAlgCl p) (f : PadicAlgCl p → PadicAlgCl p) (r : ℕ),
    (∀ i, a i ∈ K ∧ ‖a i‖ ≤ 1) → a 0 = 0 →
    (∃ i, a i ≠ 0 ∧ ‖a i‖ < 1 ∧ ∀ j < i, a j = 0) →
    ‖a (p ^ r)‖ = 1 → (∀ i < p ^ r, ‖a i‖ < 1) →
    (∀ x, ‖x‖ < 1 → HasSum (fun i => a i * x ^ i) (f x)) →
    ∀ n : ℕ, 0 < n → Nonempty (torsion p f n ≃ preFixed p f n) := by sorry

end OMA.S_mo_374497
