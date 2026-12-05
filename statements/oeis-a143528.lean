import Mathlib

/-!
# A143528: Array D of denominators of Best Remaining Upper Approximates of x = sqrt(2)

Source: https://oeis.org/A143528

Name (from the entry): Array D of denominators of Best Remaining Upper Approximates of
x=sqrt(2), by antidiagonals.

Definition (from the FORMULA section of the entry): For any positive irrational number x,
define an array D by successive rows as follows: D(n,k) = least positive integer q not already
in D such that there exists an integer p such that 0 < p/q - x < c/d - x for every positive
rational number c/d that has 0 < d < q. Thus p/q is the best remaining upper approximate of x
when all better upper approximates are unavailable. For each q, define N(n,k)=p and
R(n,k)=p/q. Then R is the array of best remaining upper approximates of x, D is the
corresponding array of denominators and N, of numerators.

Conjectures (from the COMMENTS section of the entry, Clark Kimberling, Aug 23 2008):
(5) Conjecture: Every (N(n,k+1)-N(n,k))/(D(n,k+1)-D(n,k)) is a lower principal convergent
to x.
(6) Suppose n>=1 and p/q and s/t are consecutive terms in row n of R. Then (conjecture)
p*t-q*s=n.

Formalization notes.
* x = sqrt 2. Offsets as in the entry: rows n >= 1, columns k >= 1. Northwest corner of D:
  rows 1, 2, 7, 12, ... / 3, 4, 9, 14, ... / 5, 6, 11, 16, ... / 8, 13, 18, 23, ...
* Reading of the defining rule. Row n is built after rows 1, ..., n-1 are complete. The
  competitors c/d in the rule are the upper approximates (c/d - x > 0) whose denominators d are
  still available, i.e. not used in rows 1, ..., n-1. (Read literally with all c/d, only the
  row-1 denominators beat every upper approximate with a smaller denominator, so rows 2, 3, ...
  would be empty; the reading above reproduces the data of the entry, checked by computer
  for all 66 listed terms, and the example rows quoted above.) The candidates q of row n are therefore exactly the
  `q > 0` not in earlier rows such that some integer p has 0 < p/q - x < c/d - x for every
  available `0 < d < q` and every integer c with c/d - x > 0; this is the set `RowSet (n-1)`
  below. D(n,k) is the least such q not already chosen, i.e. the k-th smallest element of
  that set: `D n k = Nat.nth (· ∈ RowSet (n - 1)) (k - 1)`.
  `RowSet m` (0-based) is the set of denominators of row m + 1.
* N(n,k) = p: for each q the entry takes p = 1 + floor(q*x) (comment (4) of the entry: p =
  1 + floor(q*r) for every p/q in R), the least integer with p/q > x, i.e. the best upper
  approximate with denominator q. This is `num q`. So in (6), p/q = R(n,k) and s/t =
  R(n,k+1) with q = D(n,k), t = D(n,k+1), p = num q, s = num t; the identity p*t - q*s = n is
  stated in the integers.
* Lower principal convergents. sqrt 2 = [1; 2, 2, 2, ...], whose convergents h_i/k_i have
  h_0 = 1, h_1 = 3, h_(i+2) = 2*h_(i+1) + h_i and k_0 = 1, k_1 = 2, k_(i+2) = 2*k_(i+1) + k_i
  (`cH`, `cK`: 1/1, 3/2, 7/5, 17/12, 41/29, ...). The lower principal convergents (those below
  sqrt 2) are the even-indexed ones h_(2i)/k_(2i) = 1/1, 7/5, 41/29, ... Conjecture (5) says
  the rational number (N(n,k+1) - N(n,k))/(D(n,k+1) - D(n,k)) equals one of them.
* The statement is the conjunction of (5) and (6) for all n >= 1 and k >= 1.
-/

namespace OMA.S_oeis_a143528

/-- The numerator of the best upper approximate of sqrt 2 with denominator q: 1 + floor(q*sqrt 2). -/
noncomputable def num (q : ℕ) : ℤ := ⌊(q : ℝ) * Real.sqrt 2⌋ + 1

/-- `RowSet m` is the set of denominators in row m + 1 of D: the positive q not used in earlier
rows for which some integer p has 0 < p/q - sqrt 2 < c/d - sqrt 2 for every upper approximate
c/d of sqrt 2 whose denominator 0 < d < q is not used in earlier rows. -/
def RowSet (m : ℕ) : Set ℕ :=
  {q : ℕ | 0 < q ∧ (∀ i (_ : i < m), q ∉ RowSet i) ∧
    ∃ p : ℤ, 0 < (p : ℝ) / q - Real.sqrt 2 ∧
      ∀ d : ℕ, 0 < d → d < q → (∀ i (_ : i < m), d ∉ RowSet i) →
        ∀ c : ℤ, 0 < (c : ℝ) / d - Real.sqrt 2 →
          (p : ℝ) / q - Real.sqrt 2 < (c : ℝ) / d - Real.sqrt 2}
termination_by m
decreasing_by all_goals assumption

/-- D(n,k) for n >= 1, k >= 1: the k-th smallest denominator in row n. -/
noncomputable def D (n k : ℕ) : ℕ := Nat.nth (· ∈ RowSet (n - 1)) (k - 1)

/-- Numerators h_i of the convergents of sqrt 2 = [1; 2, 2, 2, ...]. -/
def cH : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | i + 2 => 2 * cH (i + 1) + cH i

/-- Denominators k_i of the convergents of sqrt 2 = [1; 2, 2, 2, ...]. -/
def cK : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | i + 2 => 2 * cK (i + 1) + cK i

/-- Conjectures (5) and (6) of A143528 for every row n >= 1 and column k >= 1. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (∃ i : ℕ, ((num (D n (k + 1)) - num (D n k) : ℚ) / ((D n (k + 1) : ℚ) - (D n k : ℚ))) =
        (cH (2 * i) : ℚ) / (cK (2 * i) : ℚ)) ∧
      num (D n k) * (D n (k + 1) : ℤ) - (D n k : ℤ) * num (D n (k + 1)) = n := by
  sorry

end OMA.S_oeis_a143528
