import Mathlib

/-!
# A121437: Matrix inverse of triangle A122177

Source: https://oeis.org/A121437

Name: "Matrix inverse of triangle A122177, where A122177(n,k) = C( k*(k+1)/2 + n-k + 2, n-k)
for n>=k>=0."

Conjecture (from the entry, Benedict W. J. Irwin, Nov 26 2016): "Conjecture: The sequence
(column 2 of triangle) 14, -62, 365, -2790, 26749, ... is described by a series of nested sums:
14    =  Sum_{i=1..4} (i+1),
-62   = -Sum_{i=1..4} (Sum_{j=1..i+1} (j+2)),
365   =  Sum_{i=1..4} (Sum_{j=1..i+1} (Sum_{k=1..j+2} (k+3))),
-2790 = -Sum_{i=1..4} (Sum_{j=1..i+1} (Sum_{k=1..j+2} (Sum_{l=1..k+3} (l+4))))."

Formalization notes.
* Offset 0: rows n >= 0 and columns 0 <= k <= n. `A122177 n k` is the entry of A122177 (zero
  above the diagonal). The triangle is lower unitriangular, so the leading (n+1) x (n+1) block
  of its inverse is the inverse of its leading (n+1) x (n+1) block; `T n k` is the entry (n, k)
  of the inverse of that block, computed in ℚ.
* "Column 2 of triangle" is the second column, k = 1: T(1,1), T(2,1), T(3,1), ... =
  1, -4, 14, -62, 365, -2790, 26749, ... The listed values 14, -62, 365, -2790 are
  T(3,1), T(4,1), T(5,1), T(6,1).
* The d-th listed value (d >= 1) is T(d+2, 1) = (-1)^(d+1) * (a nest of d sums). Level s of
  the nest (s = 1, ..., d) runs its variable from 1 to a bound: the outermost bound is 4, the
  bound of level s+1 is (variable of level s) + s, and the summand of the innermost level d is
  (its variable) + d. `L r s a` is the nest with r further levels below the current one,
  current level index s and current bound a:
  L 0 s a = Sum_{i=1..a} (i+s) and L (r+1) s a = Sum_{i=1..a} L r (s+1) (i+s).
  So L 0 1 4 = Sum_{i=1..4} (i+1), L 1 1 4 = Sum_{i=1..4} Sum_{j=1..i+1} (j+2), and so on;
  the d-th value of the conjecture is (-1)^(d+1) * L (d-1) 1 4.
* The conjecture is stated for every d >= 1, as the "..." of the entry indicates.
-/

namespace OMA.S_oeis_a121437

/-- A122177(n, k) = C(k(k+1)/2 + n-k + 2, n-k) for n >= k, and 0 above the diagonal. -/
def A122177 (n k : ℕ) : ℚ :=
  if k ≤ n then ((k * (k + 1) / 2 + (n - k) + 2).choose (n - k) : ℕ) else 0

/-- The leading (n+1) x (n+1) block of A122177. -/
def Mat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => A122177 i j

/-- A121437(n, k): entry (n, k) of the inverse of the triangle A122177. -/
noncomputable def T (n k : ℕ) : ℚ :=
  if h : k ≤ n then (Mat n)⁻¹ ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-- The nested sums: `L r s a` has r more levels below the current level s, whose variable
runs over 1..a; the innermost summand is (variable + level index). -/
def L : ℕ → ℕ → ℕ → ℕ
  | 0, s, a => ∑ i ∈ Finset.Icc 1 a, (i + s)
  | r + 1, s, a => ∑ i ∈ Finset.Icc 1 a, L r (s + 1) (i + s)

theorem main : ∀ d : ℕ, 1 ≤ d → T (d + 2) 1 = (-1) ^ (d + 1) * (L (d - 1) 1 4 : ℚ) := by
  sorry

end OMA.S_oeis_a121437
