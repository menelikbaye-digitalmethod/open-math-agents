import Mathlib

/-!
# Does there exist a ℚ-factorial, normal, projective variety, with finite class group over a char p>0, with a non-integral Cox ring?

Source: https://mathoverflow.net/questions/498644
Credit: @yhay81

The question quotes Lemma 1.5.1.5 of the book Cox Rings by Arzhantsev, Derenthal, Hausen and
Laface: if `K` is a field of characteristic zero containing all roots of unity, and `a ∈ K` is
not a proper power, then for any `n ∈ ℕ` the polynomial `1 - a t^n` is irreducible in the
Laurent polynomial ring `K[t^{±1}]`.

Stated here: that lemma, for every `n ≥ 1` (for `n = 0` the element `1 - a` is a unit or zero,
so the lemma is meant for `n ≥ 1`). "Containing all roots of unity" is read as: for every
`m ≥ 1` there is a primitive `m`-th root of unity in `K`. "`a` is not a proper power" is read
as: `a ≠ b^d` for all `b ∈ K` and all `d ≥ 2`.

Not stated here: the question itself (whether a normal, `ℚ`-factorial, projective variety over
a field of characteristic `p > 0` with finite class group can have a non-integral Cox ring) and
the example in the answer.
-/

namespace OMA.S_mo_498644

/-- Lemma 1.5.1.5 of Cox Rings: `1 - a t^n` is irreducible in `K[t^{±1}]`. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ m : ℕ, 0 < m → ∃ ζ : K, IsPrimitiveRoot ζ m) →
      ∀ a : K, (∀ b : K, ∀ d : ℕ, 2 ≤ d → b ^ d ≠ a) →
      ∀ n : ℕ, 1 ≤ n →
        Irreducible (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) :
          LaurentPolynomial K) := by
  sorry

end OMA.S_mo_498644
