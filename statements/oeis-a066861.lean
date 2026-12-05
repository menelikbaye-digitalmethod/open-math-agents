import Mathlib

/-!
# A066861: For x > 0 let f(x) = x/2 if x is even, f(x) = (3*x+1)/2 if x is odd (3x+1 or Collatz problem). Sequence gives numbers such that k-1 applications of f lead to k for some k > 0.

Source: https://oeis.org/A066861
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A066861 (Benoit Cloitre, Jan 22 2002; edited by Klaus
Brockhaus, May 26 2003): `Conjecture: a(n) = n*log(n) asymptotically.`

Conventions:
* The sequence has offset 1 (data 1, 3, 4, 10, 11, 12, 18, 19, 24, 26, 32, 34, 35, 43, 49, ...).
* The compressed Collatz map is `f x := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2` on `ℕ`.
* Membership `T x` is `0 < x ∧ ∃ k : ℕ, 0 < k ∧ f^[k - 1] x = k`, matching `f^(k-1)(x) = k` for
  some `k > 0`. The set `{x : ℕ | T x}` is infinite because `x = 2 ^ (k - 1) * k` satisfies
  `f^[k - 1] x = k` for every `k ≥ 1`.
* Since `Nat.nth T` is 0-indexed (`Nat.nth T 0 = 1`), the 1-indexed sequence is
  `a n := Nat.nth T (n - 1)` for `n ≥ 1`.
* `log` is the natural logarithm `Real.log`, and `a(n) = n*log(n) asymptotically` is formalized
  as `Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) * Real.log n)`.
-/

namespace OMA.S_oeis_a066861

/-- The compressed Collatz map `f(x) = x/2` if `x` is even and `(3*x + 1)/2` if `x` is odd. -/
def f (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `x` is a term of A066861: `x > 0` and `f^[k - 1] x = k` for some `k > 0`. -/
def T (x : ℕ) : Prop :=
  0 < x ∧ ∃ k : ℕ, 0 < k ∧ f^[k - 1] x = k

/-- The `n`-th term `a(n)` of A066861 (1-indexed, for `n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth T (n - 1)

/-- The conjecture recorded in A066861: `a(n) ~ n * log(n)` as `n → ∞`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n) := by
  sorry

end OMA.S_oeis_a066861
