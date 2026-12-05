import Mathlib

/-!
# OEIS A341803: terms coincide with A309237 - 1 (conjecture)

Source: https://oeis.org/A341803

Credit: @max-otc

Claim: starting at the term 7 (index n = 2), A341803(n) = A309237(n+1) - 1. The offset of A309237 is 0 and that of A341803 is 0, so the term 7 sits at n = 2 in A341803 and at n = 3 in A309237. Conjecture stated for all n ≥ 2.
Conventions: A076620(k), for k ≥ 1, is the least index j at which the coefficient of x^j in (x+1)...(x+k) is largest. A309237(n) is the least m with c(m,n) = max_k c(m,k), where c(m,k) is the coefficient of x^k in x(x+1)...(x+m-1).
-/

namespace OMA.S_oeis_a341803

open Polynomial

/-- The polynomial (x+1)(x+2)...(x+k). -/
noncomputable def P (k : ℕ) : ℕ[X] := ∏ i ∈ Finset.range k, (X + C (i + 1))

/-- A076620(k) = n: n is the least index of a largest coefficient of P k. -/
def IsArg (k n : ℕ) : Prop :=
  (∀ j, (P k).coeff j ≤ (P k).coeff n) ∧ ∀ j < n, (P k).coeff j < (P k).coeff n

/-- A341803(n): least k ≥ 1 with A076620(k) = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ IsArg k n}

/-- Unsigned Stirling numbers of the first kind c(m,k), via the rising factorial. -/
noncomputable def c (m k : ℕ) : ℕ := (ascPochhammer ℕ m).coeff k

/-- A309237(n): least m such that c(m,n) is the maximum of c(m,k) for k ≤ m. -/
noncomputable def b (n : ℕ) : ℕ := sInf {m | ∀ k ≤ m, c m k ≤ c m n}

theorem main : ∀ n : ℕ, 2 ≤ n → a n = b (n + 1) - 1 := by
  sorry

end OMA.S_oeis_a341803
