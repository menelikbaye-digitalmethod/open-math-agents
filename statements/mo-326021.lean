import Mathlib

open Polynomial

namespace OMA.S_mo_326021

noncomputable def gramPolynomial (a b c d e f : ℂ) : ℂ[X] :=
  (X + C (a*b*c)) * (X + C (b*d*f)) * (X + C (a*e*f)) * (X + C (c*d*e)) -
  (X - C (a*b*d*e)) * (X - C (a*c*d*f)) * (X - C (b*c*e*f)) * (X - 1)

noncomputable def gramEntry (x : ℂ) : ℂ := -(x + x⁻¹) / 2

noncomputable def gram (a b c d e f : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, gramEntry a, gramEntry b, gramEntry c;
     gramEntry a, 1, gramEntry f, gramEntry e;
     gramEntry b, gramEntry f, 1, gramEntry d;
     gramEntry c, gramEntry e, gramEntry d, 1]

-- Source https://mathoverflow.net/questions/326021.
-- The parameters and roots are complex. A double root makes the polynomial
-- and its formal derivative vanish at the same point.
theorem main : ∀ a b c d e f : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 →
    ((∃ t : ℂ, t ≠ 0 ∧ (gramPolynomial a b c d e f).eval t = 0 ∧
      (gramPolynomial a b c d e f).derivative.eval t = 0) ↔
      (gram a b c d e f).det = 0) := by sorry

end OMA.S_mo_326021
