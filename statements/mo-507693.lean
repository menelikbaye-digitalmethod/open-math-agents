import Mathlib

/-!
# Ramanujan's pi series and harmonic numbers

This states the identity in equation (2), asked as Question 1.
Source: https://mathoverflow.net/questions/507693/ramanujans-pi-series-and-harmonic-numbers
Credit: @rantech-za
-/

namespace OMA.S_mo_507693

theorem main :
    HasSum
      (fun k : ℕ =>
        ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) *
          ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k))
      (((Real.log 256 - Real.sqrt 3 * Real.pi) / 6) *
        ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) /
          (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4))) := by
  sorry

end OMA.S_mo_507693
