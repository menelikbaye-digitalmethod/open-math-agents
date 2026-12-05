import Mathlib

/-!
# OEIS A223578: positive k with f(-k-1) < f(-k) < f(-k+1), f(m) = floor(cot(Pi/(2m)))

Source: https://oeis.org/A223578
Credit: Sudharsan Rajendiran

Let `f(m) = floor(cot(Pi/(2m)))`. A223577 (offset 1) lists the positive integers `k` for which
there is exactly one negative integer `m` such that `-k = f(m)`. A223578 (offset 1) lists the
positive integers `k` for which `f(-k-1) < f(-k) < f(-k+1)`.

Conjecture (stated on the A223578 page): `a(n) = 2*A223577(n) - n + 1`. (Sela Fried reports, Oct 11 2025, that the conjecture is true.)

Formalization conventions: `f : ℤ → ℤ` uses `Real.cot` and `Int.floor`. Since `f(0)` is undefined
on the OEIS side, the condition defining A223578 is only meaningful for `k ≥ 2`, and we require
`2 ≤ k` there (1 is not a term). The `n`-th term (offset 1) of each sequence is the `(n-1)`-th
element, in increasing order, of the corresponding set of natural numbers (`Nat.nth`).
-/

namespace OMA.S_oeis_a223578

/-- `f(m) = floor(cot(Pi/(2m)))`. -/
noncomputable def f (m : ℤ) : ℤ := ⌊Real.cot (Real.pi / (2 * m))⌋

/-- Membership in A223577: `k > 0` and exactly one negative integer `m` has `f(m) = -k`. -/
def InA223577 (k : ℕ) : Prop := 0 < k ∧ ∃! m : ℤ, m < 0 ∧ f m = -(k : ℤ)

/-- Membership in A223578: `f(-k-1) < f(-k) < f(-k+1)` (with `k ≥ 2`, so that `f(-k+1)` is defined). -/
def InA223578 (k : ℕ) : Prop :=
  2 ≤ k ∧ f (-(k : ℤ) - 1) < f (-(k : ℤ)) ∧ f (-(k : ℤ)) < f (-(k : ℤ) + 1)

/-- A223577(n), `n ≥ 1`. -/
noncomputable def A223577 (n : ℕ) : ℕ := Nat.nth InA223577 (n - 1)

/-- A223578(n), `n ≥ 1`. -/
noncomputable def A223578 (n : ℕ) : ℕ := Nat.nth InA223578 (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → (A223578 n : ℤ) = 2 * (A223577 n : ℤ) - n + 1 := by
  sorry

end OMA.S_oeis_a223578
