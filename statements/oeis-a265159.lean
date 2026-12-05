import Mathlib

/-!
# A265159: Conjecture 2 and the conjectured row g.f., both false as stated

Source: https://oeis.org/A265159
Credit: @ivillar

Status: false as stated (counterexamples: A(1,1) = 5 while Conjecture 2 gives (A055246(1)*3 + 1)/2 = 2;
row n = 2 of the array begins 32 while the conjectured row g.f. begins 14*x, as A265100(2) = 14), kept as
the target of a disproof.

A265159 (offset 1,1): rectangular array A read by upward antidiagonals in which the entry in row n and
column k is defined by A(n,k) = 5 + 9*A005836(2^(k - 1)*(2 n - 1)), n,k >= 1;
data (antidiagonals) 5, 32, 14, 86, 95, 41, 113, 257, 284, 122, ... (so row 1 is 5, 14, 41, 122, ...
and row 2 is 32, 95, 284, ...).

Conjectures recorded in the entry (by the author of the entry, L. Edson Jeffery, Dec 03 2015):
* Conjecture 2: A(n,k) = (A055246(n)*3^k + 1)/2.
* G.f. for row n (conjectured): f(n,x) = x*(A265100(n)-(A265100(n)+1)*x)/((1-x)*(1-3*x)).
(Conjecture 1, that the array contains without duplication all block numbers of A265100, is not
treated here.)

Formalization notes:
* A005836 is the sequence of numbers whose base-3 representation contains no digit 2, in increasing
  order, with offset 1 (A005836(1) = 0): `A005836 n = Nat.nth P (n - 1)` for the predicate
  `P m := 2 ∉ Nat.digits 3 m`.
* A265100(n) = 9*A005836(n) + 5 is the definition of A265100.
* A055246(n) is taken as 1 + 6*A005836(n), the formula recorded in A055246 (the left ends, times 3^k,
  of the open intervals erased at step k of the Cantor middle-third construction).
* Conjecture 2 is stated without division, as 2*A(n,k) = A055246(n)*3^k + 1, for all n, k >= 1.
* The g.f. of row n is the series with coefficients A(n,k) for k >= 1 and 0 at k = 0; the conjectured
  identity is stated after clearing the denominator (1-x)*(1-3*x), over ℤ, for all n >= 1.
* `main` asserts that both conjectures fail as stated.
-/

namespace OMA.S_oeis_a265159

open PowerSeries

/-- A005836 (offset 1): the `n`-th number whose base-3 representation contains no digit 2. -/
noncomputable def A005836 (n : ℕ) : ℕ := Nat.nth (fun m => 2 ∉ Nat.digits 3 m) (n - 1)

/-- A265100(n) = 9*A005836(n) + 5. -/
noncomputable def A265100 (n : ℕ) : ℕ := 9 * A005836 n + 5

/-- A055246(n) = 1 + 6*A005836(n). -/
noncomputable def A055246 (n : ℕ) : ℕ := 1 + 6 * A005836 n

/-- The array A265159: A(n,k) = 5 + 9*A005836(2^(k-1)*(2n-1)) for n, k >= 1. -/
noncomputable def A (n k : ℕ) : ℕ := 5 + 9 * A005836 (2 ^ (k - 1) * (2 * n - 1))

/-- Both Conjecture 2 and the conjectured row generating function are false as stated. -/
theorem main :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * A n k = A055246 n * 3 ^ k + 1) ∧
    ¬ (∀ n : ℕ, 1 ≤ n →
      (1 - X) * (1 - 3 * X) * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A n k : ℤ)) =
        X * (((A265100 n : ℤ) : ℤ⟦X⟧) - (((A265100 n : ℤ) : ℤ⟦X⟧) + 1) * X)) := by
  sorry

end OMA.S_oeis_a265159
