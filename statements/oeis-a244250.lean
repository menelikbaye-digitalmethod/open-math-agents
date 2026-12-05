import Mathlib

/-!
# A244250: widths in the first octant of the symmetric representation of sigma(n)

Source: https://oeis.org/A244250
Credit: @kristianstoyl

Triangle read by rows in which row n lists the widths in the first octant of the symmetric
representation of sigma(n) (Omar E. Pol, Oct 26 2014). Offset 1; row n has n terms, T(n, k) with
1 <= k <= n. Data: 1; 1, 1; 1, 1, 0; 1, 1, 1, 1; 1, 1, 1, 0, 0; 1, 1, 1, 1, 1, 2; ...

The conjecture stated here, from the comments of the entry:

  "It appears that the leading diagonal is also A067742 (which was conjectured by Michel Marcus in
  the entry A237593 and checked with two Mathematica functions up to n = 100000 by
  Hartmut F. W. Hoft)."

That is, T(n, n) = A067742(n) for every n >= 1.

Definitions and interpretation choices.
* The entry defines its rows through other entries: "Row n lists the first n terms of the n-th row
  of A249351" (the widths of the symmetric representation of sigma(n)), and that diagram is built
  from the Dyck path whose legs have the lengths A237591(n, k), 1 <= k <= A003056(n). The definition
  used here is the description of the widths in the entry A249223 ("the rows in this triangle
  describe the widths between the legs"): along the k-th leg, which has length A237591(n, k), the
  width is A249223(n, k). So row n is the concatenation, for k = 1 .. A003056(n), of A237591(n, k)
  copies of A249223(n, k). The geometric description in A249351 (lengths of diagonal segments of
  the diagram) is not formalized; the leg-by-leg description is used instead.
* A003056(n) = floor((sqrt(8n+1) - 1)/2) is the largest k with k(k+1)/2 <= n (number of legs).
* A237048(n, k) = 1 if k(k+1)/2 <= n and k divides n - k(k+1)/2, and 0 otherwise.
* A235791(n, k) = ceiling((n+1)/k - (k+1)/2) (formula of that entry), and
  A237591(n, k) = A235791(n, k) - A235791(n, k+1) (formula of that entry), the length of leg k.
* A249223(n, k) = Sum_{j=1..k} (-1)^(j+1) * A237048(n, j) (formula of that entry), in the integers.
* `T n k` is the k-th entry (1-based) of row n, and 0 outside the row.
* A067742(n) is the number of middle divisors of n: divisors d with sqrt(n/2) <= d < sqrt(2n)
  (real square roots), as in that entry.

Data check: the rows n = 1 .. 13 of `row` reproduce all 91 terms of the DATA section of A244250,
and each of these rows has length n.
-/

namespace OMA.S_oeis_a244250

/-- A003056(n): the largest `k` with `k(k+1)/2 ≤ n`, the number of legs in the first octant. -/
def A003056 (n : ℕ) : ℕ := Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n

/-- A237048: `1` if `k(k+1)/2 ≤ n` and `k ∣ n - k(k+1)/2`, otherwise `0`. -/
def A237048 (n k : ℕ) : ℕ := if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 1 else 0

/-- A235791(n, k) = ceiling((n+1)/k - (k+1)/2). -/
def A235791 (n k : ℕ) : ℤ := ⌈((n : ℚ) + 1) / (k : ℚ) - ((k : ℚ) + 1) / 2⌉

/-- A237591(n, k) = A235791(n, k) - A235791(n, k+1): the length of the k-th leg. -/
def A237591 (n k : ℕ) : ℕ := (A235791 n k - A235791 n (k + 1)).toNat

/-- A249223(n, k) = Sum_{j=1..k} (-1)^(j+1) A237048(n, j): the width along the k-th leg. -/
def A249223 (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (j + 1) * (A237048 n j : ℤ)

/-- Row `n` of A244250: for each leg `k = 1 .. A003056(n)`, the width `A249223(n, k)` repeated
`A237591(n, k)` times. -/
def row (n : ℕ) : List ℤ :=
  (List.range (A003056 n)).flatMap
    (fun i => List.replicate (A237591 n (i + 1)) (A249223 n (i + 1)))

/-- `T(n, k)`: the `k`-th entry (1-based) of row `n`. -/
def T (n k : ℕ) : ℤ := (row n).getD (k - 1) 0

open Classical in
/-- A067742(n): the number of divisors of `n` in the half-open interval `[sqrt(n/2), sqrt(n*2))`. -/
noncomputable def A067742 (n : ℕ) : ℕ :=
  (n.divisors.filter
    (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt ((n : ℝ) * 2))).card

/-- The leading diagonal of A244250 is A067742. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n n = (A067742 n : ℤ) := by
  sorry

end OMA.S_oeis_a244250
