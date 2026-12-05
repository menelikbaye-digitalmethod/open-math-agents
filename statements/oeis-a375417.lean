import Mathlib

/-!
# OEIS A375417: permutation conjecture

Source: https://oeis.org/A375417

Credit: @max-otc

Claim: a(1)=1; for n ≥ 1, a(n+1) is the smallest integer (0 allowed) not yet used such that the concatenation a(n)||a(n+1) is abundant when n is odd and deficient when n is even. The conjecture is that a is a permutation of the nonnegative integers.
Conventions: offset 1; concatenation p||m is p*10^(number of digits of m) + m, where 0 has one digit, so 0||4 = 4. Abundant means 2m < sigma(m), deficient means sigma(m) < 2m (perfect numbers are neither).
The statement says that n ↦ a(n+1) is a bijection ℕ → ℕ.
-/

namespace OMA.S_oeis_a375417

/-- Decimal concatenation of p and m, where 0 counts as one digit. -/
def cat (p m : ℕ) : ℕ := p * 10 ^ (Nat.log 10 m + 1) + m

/-- Condition on the step from index n (term p) to the next term m. -/
def Cond (n p m : ℕ) : Prop :=
  if n % 2 = 1 then 2 * cat p m < ArithmeticFunction.sigma 1 (cat p m)
  else ArithmeticFunction.sigma 1 (cat p m) < 2 * cat p m

/-- build k is the list [a(1), ..., a(k+1)]. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    build k ++ [sInf {m : ℕ | m ∉ build k ∧ Cond (k + 1) ((build k).getD k 0) m}]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).getD (n - 1) 0

theorem main : Function.Bijective (fun n : ℕ => a (n + 1)) := by
  sorry

end OMA.S_oeis_a375417
