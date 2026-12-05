import Mathlib

/-!
# OEIS A202941: Prime divisibility in the generalized binomial triangle

Source: https://oeis.org/A202941

The factorial at n is A202367(n+1). Row (p-1)/2 has two unit endpoints
and (p-3)/2 interior entries divisible by the odd prime p.
-/

namespace OMA.S_oeis_a202941

def IsFamily (q : ℕ → Polynomial ℚ) : Prop :=
  q 0 = 1 ∧ ∀ m n : ℕ,
    (q (m + 1)).eval (n : ℚ) =
      (Finset.Icc 1 n).sum fun i => (i : ℚ) ^ 2 * (q m).eval (i : ℚ)

noncomputable def generalizedFactorial (q : ℕ → Polynomial ℚ) (n : ℕ) : ℕ :=
  (Finset.range ((q n).natDegree + 1)).lcm fun i => ((q n).coeff i).den

noncomputable def entry (q : ℕ → Polynomial ℚ) (n k : ℕ) : ℚ :=
  (generalizedFactorial q n : ℚ) /
    ((generalizedFactorial q k : ℚ) * generalizedFactorial q (n - k))

theorem main :
    ∃ q : ℕ → Polynomial ℚ, IsFamily q ∧
      ∀ p : ℕ, p.Prime → Odd p →
        let n := (p - 1) / 2
        entry q n 0 = 1 ∧ entry q n n = 1 ∧
          ∀ k : ℕ, 0 < k → k < n → ∃ t : ℤ, entry q n k = (p : ℚ) * t := by
  sorry

end OMA.S_oeis_a202941
