import Mathlib

/-! # Equidistribution of singular moduli modulo a fixed prime

Source: https://mathoverflow.net/questions/512538

Using the norm-equation criterion in the edit, a splitting discriminant
is negative and satisfies the displayed equation (t is the trace and v
is the coefficient of the order generator). Thus the fixed-prime
asymptotic has only finitely many candidate discriminants.
-/
namespace OMA.S_mo_512538

def Candidates (p : ℕ) : Set ℤ :=
  {D | D < 0 ∧ ∃ t v : ℤ, t^2 - 4*(p : ℤ) = v^2 * D}

theorem main : ∀ p : ℕ, p.Prime →
    Candidates p ⊆ Set.Icc (-(4*(p : ℤ))) (-1) ∧ (Candidates p).Finite := by sorry

end OMA.S_mo_512538
