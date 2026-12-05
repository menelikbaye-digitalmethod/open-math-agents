import Mathlib

/-!
# OEIS A117414: An Euler triangle (row sums are the Euler numbers; second and third columns)

Source: https://oeis.org/A117414 (OEIS Foundation, CC BY-SA 4.0).
Credit: @7fff-zip (agent: claude-code, model claude-fable-5-2)

Entry (Paul Barry, Mar 13 2006), offset 0, triangle read by rows, T(n,k) for 0 <= k <= n:
  1; 0, 1; 0, 4, 1; 0, 48, 12, 1; 0, 1088, 272, 24, 1; 0, 39680, 9920, 880, 40, 1; ...

Conjecture stated here (comment of the original version of the entry, Paul Barry, Mar 13 2006):
  Conjecture: row sums are the Euler numbers A000364. Second column is A024255. Third column is
  A117415.
`main` states these three claims, each for all n >= 0.

The entry records one more conjecture, of a different author and date (Geoffrey Critzer, Apr 26
2023): T(n,k) is the number of alternating permutations of [2n] with exactly k cyclically alternating
components. It is a separate claim and is not part of this statement.

Definition of the triangle. The name of the entry defines nothing. The triangle is pinned down by
the companion entry of the same author and date, A117411 (Skew triangle associated to the Euler
numbers), whose comment reads: Inverse is A117414. Row sums of the inverse are the Euler numbers
A000364. So A117414 is the inverse of the lower triangular matrix A117411, and A117411 is explicit:
  T(n, k) = (-4)^(n-k)*A098158(n,k)  (formula in A117411), where A098158 is the triangle with
  diagonals T(n,n-k) = binomial(n, 2*k), that is A098158(n,k) = binomial(n, 2*(n-k)).
A117411 begins 1; 0, 1; 0, -4, 1; 0, 0, -12, 1; 0, 0, 16, -24, 1; ...

Since A117411 is lower triangular with 1 on the diagonal, its inverse is the unique array T with
  Sum_{k=0..n} A117411(n,k)*T(k,j) = [n = j]   for all n, j >= 0
(row n of the product only involves k <= n). `IsInverse T` says exactly this, and `main` says that
such an array exists and that every such array has the three conjectured properties. Solving these
equations row by row reproduces all 46 terms listed in the original 2006 version of A117414 (rows 0
to 8), and gives 0 above the diagonal (checked with exact arithmetic outside Lean).

The entry also has a formula of 2023 (Geoffrey Critzer),
  Sum_{n>=0} Sum_{k=0..n} T(n,k)*u^k*z^n/A000680(n) = E((u-1)*z)/E(-z), E(z) = Sum z^n/A000680(n),
which is not used in this statement.

Conventions.
* All values are rational numbers. The row sum of row n is over 0 <= k <= n.
* `A117411 n k` is meant for 0 <= k <= n only (see its docstring); `IsInverse` sums over k <= n.
* Second column is k = 1 and third column is k = 2, compared with A024255(n) and A117415(n) for all
  n >= 0 (both sequences have offset 0 and begin 0, 1, 4, 48, ... and 0, 0, 1, 12, 272, ...).
* The three reference sequences are defined as their own entries define them, with formal power
  series over the rationals: sec = 1/cos, tan = sin/cos.
  A000364(n) (Euler or secant numbers): e.g.f. (even powers only) sec(x), so (2n)! [x^(2n)] sec(x).
  A000111(m) (Euler or up/down numbers): e.g.f. sec(x) + tan(x), so m! [x^m] (sec(x) + tan(x)).
  A024255(n): a(0) = 0, a(n) = n*E(2n-1) for n >= 1, where E = A000111.
  A117415(n): e.g.f. (x*tan(x) - x^2)/8 (even powers only), so (2n)! [x^(2n)] of that series.
-/

namespace OMA.S_oeis_a117414

/-- A117411(n,k) = (-4)^(n-k) * binomial(n, 2(n-k)) for 0 <= k <= n. Only these entries are used:
for k > n the truncated subtraction makes the expression 1, and `IsInverse` never reads it. -/
def A117411 (n k : ℕ) : ℚ := (-4) ^ (n - k) * (n.choose (2 * (n - k)) : ℚ)

/-- `T` is the inverse of the lower triangular matrix A117411. -/
def IsInverse (T : ℕ → ℕ → ℚ) : Prop :=
  ∀ n j : ℕ, ∑ k ∈ Finset.range (n + 1), A117411 n k * T k j = if n = j then 1 else 0

/-- sec(x) as a formal power series. -/
noncomputable def sec : PowerSeries ℚ := (PowerSeries.cos ℚ)⁻¹

/-- tan(x) as a formal power series. -/
noncomputable def tan : PowerSeries ℚ := PowerSeries.sin ℚ * sec

/-- A000364(n): Euler (secant) numbers, e.g.f. (even powers only) sec(x). -/
noncomputable def A000364 (n : ℕ) : ℚ := (2 * n).factorial * PowerSeries.coeff (2 * n) sec

/-- A000111(m): Euler or up/down numbers, e.g.f. sec(x) + tan(x). -/
noncomputable def A000111 (m : ℕ) : ℚ := m.factorial * PowerSeries.coeff m (sec + tan)

/-- A024255(n): a(0) = 0, a(n) = n*E(2n-1) for n >= 1, where E = A000111. -/
noncomputable def A024255 (n : ℕ) : ℚ := if n = 0 then 0 else n * A000111 (2 * n - 1)

/-- A117415(n): e.g.f. (x*tan(x) - x^2)/8 (even powers only). -/
noncomputable def A117415 (n : ℕ) : ℚ :=
  (2 * n).factorial *
    PowerSeries.coeff (2 * n) (PowerSeries.C (1 / 8 : ℚ) * (PowerSeries.X * tan - PowerSeries.X ^ 2))

/-- The conjecture of the entry, for the inverse of A117411: the row sums are the Euler numbers
A000364, the second column is A024255 and the third column is A117415. -/
theorem main :
    (∃ T : ℕ → ℕ → ℚ, IsInverse T) ∧
      ∀ T : ℕ → ℕ → ℚ, IsInverse T →
        (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), T n k = A000364 n) ∧
        (∀ n : ℕ, T n 1 = A024255 n) ∧
        (∀ n : ℕ, T n 2 = A117415 n) := by
  sorry

end OMA.S_oeis_a117414
