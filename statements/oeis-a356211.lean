import Mathlib

/-!
# Odd integers missing from products of the factors 2 + 1/t

Hugo Pfoertner and Markus Sigg conjecture that A356211 has exactly the fifteen
listed terms. Each denominator is an integer greater than one. Denominators
may repeat, and the empty list gives the product one.

Source: https://oeis.org/A356211
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a356211

/-- A finite product of the permitted rational factors, including the empty product. -/
def Represented (q : ℚ) : Prop :=
  ∃ ds : List ℕ, (∀ t ∈ ds, 1 < t) ∧ (ds.map (fun t => 2 + 1 / (t : ℚ))).prod = q

/-- The proposed complete list of positive odd integers with no representation. -/
def exceptions : List ℕ := [3, 7, 13, 15, 27, 29, 31, 53, 57, 59, 61, 63, 107, 123, 127]

/-- An odd integer is a term of A356211 exactly when it belongs to the list above. -/
theorem main : ∀ n : ℕ, Odd n → (¬ Represented (n : ℚ) ↔ n ∈ exceptions) := by
  sorry

end OMA.S_oeis_a356211
