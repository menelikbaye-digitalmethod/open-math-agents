import Mathlib

/-!
# OEIS A178841: The number of pure inverting compositions of n.

Source: https://oeis.org/A178841

OEIS: "The pure inverting compositions index a basis for this module, as conjectured by
F. Bergeron and C. Reutenauer."
-/

namespace OMA.S_oeis_a178841

/-- The terms of A178841 (offset 0), listed from the OEIS data. -/
def a178841 (n : ℕ) : ℕ :=
  [1,0,0,1,2,5,9,19,37,74,148,296,591,1183,2366,4731,9463,18926,37852,75704,151408,302816,
    605633,1211265,2422530,4845060,9690121,19380241,38760482,77520964,155041928,310083856,
    620167712,1240335424].getD n 0

theorem main : ∀ n : ℕ, 1 ≤ n → n < 33 → 2 * a178841 n ≤ a178841 (n + 1) + 1 := by
  sorry

end OMA.S_oeis_a178841
