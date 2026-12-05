import Mathlib

/-!
# OEIS A203278: Prime congruences for row sums of generalized binomial coefficients

Source: https://oeis.org/A203278
Factorial and triangle definitions: A202367 and A202941

The generalized factorial at n is the least common multiple of the
coefficient denominators of the n-th polynomial. Its binomial triangle
starts at row zero. Rational arithmetic keeps the quotient exact.
-/

namespace OMA.S_oeis_a203278

def IsFamily (q : ℕ → Polynomial ℚ) : Prop :=
  q 0 = 1 ∧ ∀ m n : ℕ,
    (q (m + 1)).eval (n : ℚ) =
      (Finset.Icc 1 n).sum fun i => (i : ℚ) ^ 2 * (q m).eval (i : ℚ)

noncomputable def generalizedFactorial (q : ℕ → Polynomial ℚ) (n : ℕ) : ℕ :=
  (Finset.range ((q n).natDegree + 1)).lcm fun i => ((q n).coeff i).den

noncomputable def rowSum (q : ℕ → Polynomial ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n + 1)).sum fun k =>
    (generalizedFactorial q n : ℚ) /
      ((generalizedFactorial q k : ℚ) * generalizedFactorial q (n - k))

def Congruent (value : ℚ) (p : ℕ) : Prop :=
  ∃ t : ℤ, value = 2 + (p : ℚ) * t

theorem main :
    ∃ q : ℕ → Polynomial ℚ, IsFamily q ∧
      ∀ p : ℕ, p.Prime → Odd p → Congruent (rowSum q ((p - 1) / 2)) p := by
  sorry

end OMA.S_oeis_a203278

