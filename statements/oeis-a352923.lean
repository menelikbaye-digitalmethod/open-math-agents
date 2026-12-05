import Mathlib

/-!
# OEIS A352923: conjecture r(n) >= n

Source: https://oeis.org/A352923
Credit: @max-otc

Let c = A109812 (offset 1): c(1)=1, and c(k+1) is the least positive integer not among c(1..k)
sharing no 1-bits with c(k). For n >= 1 and the index s with c(s) = 2^n - 1,
m(n) = c(s-1)/2^n, p(n) = c(s+1)/2^n, r(n) = max(m(n), p(n)). Conjecture: r(n) >= n for n >= 1.
Conventions: c(0) is set to 0, which covers s = 1 (n = 1) where there is no predecessor.
The claim is stated for every index s with c(s) = 2^n - 1 (such s is unique since c is injective).
-/

namespace OMA.S_oeis_a352923

/-- The list of the first k+1 terms of A109812. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => build k ++ [sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧ m &&& (build k).getLastD 0 = 0}]

/-- A109812 with offset 1, and c 0 = 0 as a placeholder. -/
noncomputable def c (s : ℕ) : ℕ :=
  if s = 0 then 0 else (build (s - 1)).getLastD 0

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ, 1 ≤ s → c s = 2 ^ n - 1 →
    n ≤ max (c (s - 1) / 2 ^ n) (c (s + 1) / 2 ^ n) := by
  sorry

end OMA.S_oeis_a352923
