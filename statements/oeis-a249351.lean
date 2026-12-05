import Mathlib

/-!
# A249351: Triangle read by rows in which row n lists the widths of the symmetric representation of sigma(n).

Source: https://oeis.org/A249351
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry (Omar E. Pol):

  It appears that the middle diagonal is also A067742 (which was conjectured by Michel Marcus in
  the entry A237593 and checked with two Mathematica functions up to n = 100000 by
  Hartmut F. W. Hoft).

Definitions and reading choices.
* The entry (offset 1, row n has 2n-1 terms T(n,k), 1 <= k <= 2n-1) defines T(n,k) as the k-th
  width of the symmetric representation of sigma(n): the region between the (n-1)-st and the
  n-th Dyck path of A237593, cut by the 2n-1 segments parallel to the main diagonal. The
  definition used here follows the Mathematica program of the entry (Hartmut F. W. Hoft, functions
  `path` and `segments` of A237270):
    segments[n] = Map[Min, Drop[Drop[path[n], 1], -1] - path[n - 1]],
  i.e. T(n,k) = min of the two coordinates of P_n(k) - P_{n-1}(k-1), where P_n(k) is the lattice
  point reached after k unit steps of the n-th path.
* The n-th path (`steps n`, `pt n k`) starts at (0,n) and ends at (n,0). It consists of 2c legs,
  c = A003056(n) (the largest c with c(c+1)/2 <= n, which equals floor((sqrt(8n+1)-1)/2) of the
  program), of lengths h(1), ..., h(c), h(c), ..., h(1), alternately to the right (x+1) and
  down (y-1), starting to the right. Here h(k) = A237591(n,k) = S(n,k) - S(n,k+1), where
  S(n,k) = A235791(n,k) = ceiling((n+1)/k - (k+1)/2) = 1 + floor((n - k(k+1)/2)/k) for
  1 <= k <= c, and S(n,c+1) = 0 (the integer form is the PARI program of A237591; the Mathematica
  program uses the ceiling form, which is 0 at k = c+1). The path for n = 0 is the single
  point (0,0).
* A003056 is `Nat.findGreatest` of the condition c(c+1)/2 <= n.
* A067742(n) is the number of middle divisors of n: divisors d with sqrt(n/2) <= d < sqrt(2n)
  (real square roots), as in the NAME of A067742.
* "Middle diagonal": the middle term T(n,n) of row n (row n has 2n-1 terms). `main` states
  T(n,n) = A067742(n) for every n >= 1.

Checks. `T` reproduces all 100 DATA terms of A249351 (rows 1..10) and the 12 rows of the EXAMPLE
section (144 terms); `leg` reproduces rows 1..16 of the DATA of A237591; T(n,n) for n = 1..40
agrees with the DATA of A067742 (1, 1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 2, 1, ...).
-/

namespace OMA.S_oeis_a249351

/-- A003056(n): the largest `c` with `c(c+1)/2 ≤ n`. -/
def A003056 (n : ℕ) : ℕ := Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n

/-- A235791 continued by zeros: `S(n,k) = 1 + floor((n - k(k+1)/2)/k)` if `k(k+1)/2 ≤ n`,
and `0` otherwise. -/
def S (n k : ℕ) : ℕ := if k * (k + 1) / 2 ≤ n then 1 + (n - k * (k + 1) / 2) / k else 0

/-- A237591(n,k): the length of the k-th leg of the n-th Dyck path. -/
def leg (n k : ℕ) : ℕ := S n k - S n (k + 1)

/-- The `2n` unit steps of the n-th Dyck path from `(0,n)` to `(n,0)`: `true` is a step to the
right, `false` a step down. The legs have lengths `leg n 1, ..., leg n c, leg n c, ..., leg n 1`
(`c = A003056 n`) and are alternately to the right and down. -/
def steps (n : ℕ) : List Bool :=
  (List.range (2 * A003056 n)).flatMap fun j =>
    List.replicate (if j < A003056 n then leg n (j + 1) else leg n (2 * A003056 n - j))
      (j % 2 == 0)

/-- The lattice point of the n-th Dyck path after `k` unit steps. -/
def pt (n k : ℕ) : ℤ × ℤ :=
  ((((steps n).take k).count true : ℕ), (n : ℤ) - (((steps n).take k).count false : ℕ))

/-- A249351: `T(n,k)`, the k-th width of the symmetric representation of sigma(n),
`1 ≤ k ≤ 2n-1`. -/
def T (n k : ℕ) : ℤ :=
  min ((pt n k).1 - (pt (n - 1) (k - 1)).1) ((pt n k).2 - (pt (n - 1) (k - 1)).2)

open Classical in
/-- A067742(n): the number of divisors of `n` in the half-open interval `[sqrt(n/2), sqrt(n*2))`. -/
noncomputable def A067742 (n : ℕ) : ℕ :=
  (n.divisors.filter
    (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt ((n : ℝ) * 2))).card

/-- The middle diagonal of A249351 is A067742. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n n = (A067742 n : ℤ) := by
  sorry

end OMA.S_oeis_a249351
