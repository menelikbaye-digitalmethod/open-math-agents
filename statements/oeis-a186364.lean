import Mathlib

/-!
# A186364: Number of cycle-up-down permutations of {1,2,...,n} having no fixed points. A permutation is said to be cycle-up-down if it is a product of up-down cycles. A cycle (b(1), b(2), ...) is said to be up-down if, when written with its smallest element in the first position, it satisfies b(1)<b(2)>b(3)<... .

Source: https://oeis.org/A186364
Credit: @sobrien032

The offset is 0. A186364(n) counts permutations of {1,2,...,n} with no fixed
points whose disjoint cycles are all up-down. In each cycle, start at its
least element and follow the permutation. The successive entries satisfy
b(1) < b(2) > b(3) < ... up to the last entry of the cycle. For n = 0 the
empty permutation contributes 1.

We specify the same sequence by the entry's exponential generating function
exp(-z)/(1-sin(z)), proved by Deutsch and Elizalde in Cycle up-down
permutations, Section 3.1. Thus A186364(n) is n! times its coefficient of z^n,
and those numbers are the coefficients of the ordinary generating function.

Gladkovskii's conjecture (November 21, 2013):
"G.f.: conjecture: T(0), where T(k) = 1 - x^2*(k+1)*(k+2)/(x^2*(k+1)*(k+2) - 2*(1-x*k)*(1-x*(k+1))/T(k+1) ); (continued fraction)."

Here x is a formal variable over the rationals and k ranges over the
nonnegative integers. The continued fraction is interpreted as a family of
formal tails with constant coefficient 1, the constant part of each displayed
tail. After clearing denominators, its recursion is
(T(k) - 1) * (2 * L(k) * L(k+1) - A(k) * T(k+1)) = A(k) * T(k+1),
where L(k) = 1 - k*x and A(k) = x^2*(k+1)*(k+2). The cleared factor has
constant coefficient 2, so the original divisions are by units. The initial
tail T(0) is the ordinary generating function. Each step multiplies a
difference between possible next tails by x^2 times a unit. This determines
a unique family and gives the coefficientwise limit of finite truncations
with terminal tail 1.
-/

namespace OMA.S_oeis_a186364

open PowerSeries

/-- The published exponential generating function of A186364. -/
noncomputable def egf : PowerSeries ℚ :=
  rescale (-1) (exp ℚ) * (1 - sin ℚ)⁻¹

/-- The ordinary generating function with the same sequence of coefficients. -/
noncomputable def ogf : PowerSeries ℚ :=
  mk fun n => (n.factorial : ℚ) * coeff n egf

/-- The factor 1 - k*x in the conjecture. -/
noncomputable def linearTerm (k : ℕ) : PowerSeries ℚ :=
  1 - C (k : ℚ) * X

/-- The repeated numerator x^2*(k+1)*(k+2) in the conjecture. -/
noncomputable def quadraticTerm (k : ℕ) : PowerSeries ℚ :=
  C ((k + 1 : ℚ) * (k + 2)) * X ^ 2

theorem main :
    ∃ T : ℕ → PowerSeries ℚ, T 0 = ogf ∧
      ∀ k : ℕ, constantCoeff (T k) = 1 ∧
        (T k - 1) * (2 * linearTerm k * linearTerm (k + 1) -
          quadraticTerm k * T (k + 1)) = quadraticTerm k * T (k + 1) := by
  sorry

end OMA.S_oeis_a186364
