import Mathlib

/-!
# Uncountability and decidable order in a real presentation of arithmetic

Source: https://mathoverflow.net/questions/301744

Use the usual Type-2 interpretation of computability on real codes. A Boolean-valued
computable test is continuous on its domain with the subspace topology. A presentation
of a model of Peano arithmetic with a computable comparison would therefore give a
continuous decision map for its linear order. The conclusion rules out an uncountable
presentation under this interpretation, independently of how addition and multiplication
are implemented.
-/

namespace OMA.S_mo_301744

theorem main : ∀ (codes : Set ℝ) (leTest : codes × codes → Bool),
    Continuous leTest →
    (∀ x : codes, leTest (x, x) = true) →
    (∀ x y : codes, leTest (x, y) = true → leTest (y, x) = true → x = y) →
    Countable codes := by
  sorry

end OMA.S_mo_301744
