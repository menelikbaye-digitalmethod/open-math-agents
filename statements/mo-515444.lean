import Mathlib

/-!
# Irreducibility for the shifted Pascal matrix

Source: https://mathoverflow.net/questions/515444
Author: Philip Weiss

Zero-based row and column indices give the entry choose (i + 1) j.
The characteristic polynomial is taken over the rationals.
-/

namespace OMA.S_mo_515444

def shiftedPascal (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((i.val + 1).choose j.val : ℚ)

theorem main :
    ∀ n : ℕ, 1 ≤ n → Irreducible (shiftedPascal n).charpoly := by
  sorry

end OMA.S_mo_515444
