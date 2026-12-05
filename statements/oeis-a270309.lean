import Mathlib

/-!
# OEIS A270309: the row sums of the triangle are A002492 (even rows) and twice A100157 (odd rows)

Source: https://oeis.org/A270309, https://oeis.org/A002492 and https://oeis.org/A100157
(OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @yhay81.

Entry A270309 (Kival Ngaokrajang), offset 1: Irregular triangle read by rows:
T(n,k) = ((n-k)+1)^2 if odd-n and odd-k; T(n,k) = k^2 if odd-n and even-k;
T(n,k) = (n/2-(k/2-1/2))^2 if even-n and odd-k; T(n,k) = (k/2+1)^2 if even-n and even-k;
where n >= 1, k = 1..2*n.
Example of the entry (rows 1 to 8):
  1, 1
  1, 1, 1, 1
  9, 4, 1, 1, 4, 9
  4, 1, 1, 4, 4, 1, 1, 4
  25, 4, 9, 16, 1, 1, 16, 9, 4, 25
  9, 1, 4, 4, 1, 9, 9, 1, 4, 4, 1, 9
  49, 4, 25, 16, 9, 36, 1, 1, 36, 9, 16, 25, 4, 49
  16, 1, 9, 4, 4, 9, 1, 16, 16, 1, 9, 4, 4, 9, 1, 16
Comment of the entry: Conjectures: (i) Even terms of row sum is A002492. (ii) Odd terms of row
sum/2 is A100157.
Entry A002492, offset 0: Sum of the first n even squares: a(n) = 2*n*(n+1)*(2*n+1)/3.
Entry A100157, offset 1: Structured rhombic dodecahedral numbers (vertex structure 9);
a(n) = n*(2*n-1)*(4*n-1)/3.

Formalization notes:
* The triangle is taken from the data, the example and the program of the entry, which agree
  with each other. They differ from the wording of the name in two places: for even n and even k
  the terms are (k/2)^2, not (k/2+1)^2 (row 2 is 1, 1, 1, 1 and row 4 starts 4, 1, 1, 4), and the
  four formulas are used for k = 1..n only, the second half of the row being the mirror image of
  the first half, T(n,k) = T(n,2n+1-k) for n < k <= 2n (the entry's program:
  t[n][k] = t[n][k-c] with c = 1, 3, 5, ...).
* `t n k` is the number that is squared, for 1 <= k <= n: n-k+1 (n odd, k odd), k (n odd, k even),
  n/2 - (k-1)/2 (n even, k odd; this is n/2-(k/2-1/2)) and k/2 (n even, k even).
* `rowSum n` is the sum of row n, over k = 1..2n. The row sums of the rows above are
  2, 4, 28, 20, 110, 56, 280, 120.
* (i) is read as: the sum of row 2m is A002492(m), for m >= 1 (4, 20, 56, 120 for m = 1..4).
  (ii) is read as: half the sum of row 2m-1 is A100157(m), for m >= 1 (1, 14, 55, 140 for
  m = 1..4). The two closed forms are the names of those entries; their divisions by 3 are exact.
* The remark of the entry about areas of triangles in the illustration is not part of this
  statement.
-/

namespace OMA.S_oeis_a270309

/-- The number whose square is T(n,k), for 1 <= k <= n. -/
def t (n k : ℕ) : ℕ :=
  if n % 2 = 0 then (if k % 2 = 0 then k / 2 else n / 2 - (k - 1) / 2)
  else (if k % 2 = 0 then k else n - k + 1)

/-- T(n,k) for 1 <= k <= 2n: the square of t(n,k) for k <= n, and the mirror image
T(n,k) = T(n,2n+1-k) for k > n. -/
def T (n k : ℕ) : ℕ := if k ≤ n then t n k ^ 2 else t n (2 * n + 1 - k) ^ 2

/-- The sum of row n. -/
def rowSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 (2 * n), T n k

/-- A002492(m) = 2*m*(m+1)*(2*m+1)/3, the sum of the first m even squares. -/
def A002492 (m : ℕ) : ℕ := 2 * m * (m + 1) * (2 * m + 1) / 3

/-- A100157(m) = m*(2*m-1)*(4*m-1)/3. -/
def A100157 (m : ℕ) : ℕ := m * (2 * m - 1) * (4 * m - 1) / 3

/-- The conjectures of A270309: (i) the sums of the even rows are A002492; (ii) half the sums of
the odd rows are A100157. -/
theorem main : (∀ m : ℕ, 1 ≤ m → rowSum (2 * m) = A002492 m) ∧
    (∀ m : ℕ, 1 ≤ m → rowSum (2 * m - 1) / 2 = A100157 m) := by
  sorry

end OMA.S_oeis_a270309
