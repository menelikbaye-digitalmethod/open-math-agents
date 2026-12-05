import Mathlib

namespace OMA.S_mo_32961

open Polynomial

noncomputable abbrev overComplex (p : ℤ[X]) : ℂ[X] := p.map (Int.castRingHom ℂ)

theorem main : ∀ p q : ℤ[X], p.Monic → q.Monic →
    (∀ z : ℂ, (overComplex p).eval z = 0 → (overComplex q).eval z ≠ 0) →
    ((∀ z : ℂ, ‖(overComplex p).eval z‖ = ‖(overComplex q).eval z‖ → ‖z‖ ≤ 1) ↔
      ∃ n : ℕ, 0 < n ∧ ((p = X^n ∧ q = 1) ∨ (q = X^n ∧ p = 1))) := by
  sorry

end OMA.S_mo_32961
