import Mathlib

/-!
# Wild ramification in a quartic number field occurs only above 2 and 3

Source: https://mathoverflow.net/questions/496439
Credit: @zarnab222-dev

The question concerns a non-Galois quartic number field K, calls a rational prime p wildly
ramified in K if some prime of K above p has ramification index e > 1 with p dividing e, and
states: Since the ramification indices of a number field must be less than the degree of said
number field, it follows that the only possible prime numbers that can ramify wildly in K are
p = 2, 3. This file states that conclusion for every number field K of degree 4 over Q (the
argument does not use the non-Galois hypothesis, so it is dropped): if a prime ideal q of the
ring of integers lies over the rational prime p and its ramification index e (Mathlib's
`Ideal.ramificationIdx` over Z) satisfies e > 1 and p divides e, then p = 2 or p = 3.
-/

namespace OMA.S_mo_496439

open NumberField

theorem main : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ p : ℕ, p.Prime → ∀ q : Ideal (𝓞 K), q.IsPrime → q.LiesOver (Ideal.span {(p : ℤ)}) →
      1 < q.ramificationIdx ℤ → p ∣ q.ramificationIdx ℤ → p = 2 ∨ p = 3 := by
  sorry

end OMA.S_mo_496439
