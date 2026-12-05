import Mathlib

/-!
# A145878: Triangle read by rows: T(n,k) is the number of permutations of [n] having k strong fixed points (0 <= k <= n).

Source: https://oeis.org/A145878
Credit: @xor2k

Daniel A. McGinnis (Oct 15 2018), in the formula section of A145878:
  T(n,k) = Sum_{i=1..n-k+1} T(n-i,k-1)*T(i-1,0).
  T(3+k,k)=3k+3, T(4+k,k)=(k+1)(k+28)/2, T(5+k,k)=(k+1)(3k+77), T(6+k,k)=(k+1)(k^2+110k+2982)/6,
  T(7+k,k)=(k+1)(3k^2+235k+7352)/2 (previous conjectures).
  See the link by Theresa Baren, et al.

Conventions:
* Permutations of [n] are permutations `p` of `Fin n` (the values 0, ..., n-1 instead of 1, ..., n).
* As in the comment of the entry, j is a strong fixed point (splitter) of p if p(i) < j for all i < j
  and p(i) > j for all i > j. `T n k` is the number of permutations of `Fin n` with exactly k strong
  fixed points (it is 0 for k > n).
* The whole formula block is stated: the recurrence on the triangle, for 1 ≤ k ≤ n (for k = 0 the term
  T(n-i,k-1) is undefined), and the five polynomial formulas for every k ≥ 0, as identities in ℚ.

Numerical check: a Python copy of the definition (brute force over all permutations, n ≤ 8) gives
1, 0, 1, 1, 0, 1, 3, 2, 0, 1, 14, 6, 3, 0, 1, 77, 29, 9, 4, 0, 1, 497, 160, 45, 12, 5, 0, 1, ...;
compared with DATA: identical for the first 45 terms (rows 0 to 8). The recurrence and the polynomial
formulas were also checked numerically (polynomials for k < 30).
-/

namespace OMA.S_oeis_a145878

/-- j is a strong fixed point of the permutation p of `Fin n`. -/
def IsStrongFixed {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  (∀ i, i < j → p i < j) ∧ (∀ i, j < i → j < p i)

/-- The number of strong fixed points of p. -/
noncomputable def sfix {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {j : Fin n // IsStrongFixed p j}

/-- A145878: the number of permutations of [n] having k strong fixed points. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // sfix p = k}

/-- McGinnis' recurrence and the five polynomial formulas. -/
theorem main :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      T n k = ∑ i ∈ Finset.Icc 1 (n - k + 1), T (n - i) (k - 1) * T (i - 1) 0) ∧
    (∀ k : ℕ, (T (3 + k) k : ℚ) = 3 * k + 3) ∧
    (∀ k : ℕ, (T (4 + k) k : ℚ) = (k + 1) * (k + 28) / 2) ∧
    (∀ k : ℕ, (T (5 + k) k : ℚ) = (k + 1) * (3 * k + 77)) ∧
    (∀ k : ℕ, (T (6 + k) k : ℚ) = (k + 1) * (k ^ 2 + 110 * k + 2982) / 6) ∧
    (∀ k : ℕ, (T (7 + k) k : ℚ) = (k + 1) * (3 * k ^ 2 + 235 * k + 7352) / 2) := by
  sorry

end OMA.S_oeis_a145878
