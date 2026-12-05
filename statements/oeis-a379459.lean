import Mathlib

/-!
# A379459: Array read by downward antidiagonals: A(n,k) = A(n-1,k+1) + 2*(k+1)!*Sum_{j=0..k} A(n-1,j)/j! with A(0,k) = 2*(k+1)!, n >= 0, k >= 0.

Source: https://oeis.org/A379459
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry (Mikhail Kurkov, the author of
the entry, Dec 23 2024):

  Conjecture: A(n,0) = A006351(n+2).

Conventions.
* `A379459` is the array A379459 with n, k >= 0, exactly as in the name: A(0,k) = 2*(k+1)! and
  A(n,k) = A(n-1,k+1) + 2*(k+1)!*Sum_{j=0..k} A(n-1,j)/j!. It is computed in ℚ, so the divisions
  by j! are ordinary rational divisions (they are in fact exact). The definition was evaluated
  against all 45 terms of the OEIS DATA (antidiagonals 0..8, read downward, i.e. antidiagonal d
  lists A(i, d-i) for i = 0..d): 2; 4, 8; 12, 36, 52; 48, 192, 368, 472; ...
* `a` is A006351 (number of series-parallel networks with n labeled edges, offset 1). The entry
  A006351 gives its e.g.f. S(x) as the series reversion of 2*log(1+x) - x, equivalently S(0) = 0
  and S'(x) = (1 + S)/(1 - S). Comparing coefficients in S'*(1 - S) = 1 + S gives a(1) = 1 and,
  for m >= 1,
    a(m+1) = a(m) + Sum_{k=1..m} C(m,k) a(k) a(m+1-k),
  which is the definition used here (with the junk value a(0) = 0, the constant term of the
  e.g.f.; it is not used by the statement). This is the same definition as in the merged statement
  of A006351 in this repository. It was evaluated against the first 12 terms of the DATA of
  A006351: 1, 2, 8, 52, 472, 5504, 78416, 1320064, 25637824, 564275648, 13879795712,
  377332365568.
* The conjecture has no stated range; it is asserted for every n >= 0, the full range of the
  row index of the array. The index n+2 is at least 2, so the offset 1 of A006351 is respected.
* The equality is stated in ℚ, with the natural number a(n+2) cast to ℚ.
-/

namespace OMA.S_oeis_a379459

/-- A006351 (offset 1), by the coefficient recurrence of `S' * (1 - S) = 1 + S`, with `a 0 = 0`
and `a 1 = 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a (n + 1) +
      ∑ k : Fin (n + 1), (n + 1).choose (k.val + 1) * a (k.val + 1) * a (n + 1 - k.val)

/-- The array A379459: `A379459 0 k = 2 * (k + 1)!` and
`A379459 (n + 1) k = A379459 n (k + 1) + 2 * (k + 1)! * ∑ j ∈ {0, ..., k}, A379459 n j / j!`. -/
def A379459 : ℕ → ℕ → ℚ
  | 0, k => 2 * ((k + 1).factorial : ℚ)
  | n + 1, k => A379459 n (k + 1) +
      2 * ((k + 1).factorial : ℚ) *
        ∑ j ∈ Finset.range (k + 1), A379459 n j / (j.factorial : ℚ)

/-- Kurkov's conjecture: `A(n,0) = A006351(n+2)` for every `n ≥ 0`. -/
theorem main : ∀ n : ℕ, A379459 n 0 = (a (n + 2) : ℚ) := by
  sorry

end OMA.S_oeis_a379459
