import Mathlib

/-!
# A function with a fixed point property connecting Moebius mu and Fibonacci numbers

Source: https://mathoverflow.net/questions/210286
Credit: @zarnab222-dev

The source defines f(n) = mu(n/2) + mu(n/4) for n = 0, 4, 8 mod 12, f(n) = 0 for n = 2, 10 mod 12,
f(n) = mu(n) + mu(n/3) for n = 3, 9 mod 12, f(n) = mu(n/3) for n = 6 mod 12 and f(n) = mu(n) for
n = 1, 5, 7, 11 mod 12, and states that it satisfies the fixed point equation
sum over d with alpha(d) = n of f(d) = f(n), where alpha(d) is the first index n such that d divides
the Fibonacci number F_n (the rank of apparition).
This states that equation for the cases 1 <= n <= 20 only. Conventions: mu is Mathlib's Moebius
function, F_n is Nat.fib n (F_1 = F_2 = 1); alpha(d) = n means 0 < n, d divides F_n and d divides no
F_m with 0 < m < n. Every d with alpha(d) = n divides F_n, so the sum runs over the divisors of F_n
of rank n. In each case of f the divisions by 2, 3, 4 are exact.
-/

namespace OMA.S_mo_210286

/-- The function f of the source. -/
def f (n : ℕ) : ℤ :=
  if n % 4 = 0 then ArithmeticFunction.moebius (n / 2) + ArithmeticFunction.moebius (n / 4)
  else if n % 12 = 2 ∨ n % 12 = 10 then 0
  else if n % 12 = 3 ∨ n % 12 = 9 then ArithmeticFunction.moebius n + ArithmeticFunction.moebius (n / 3)
  else if n % 12 = 6 then ArithmeticFunction.moebius (n / 3)
  else ArithmeticFunction.moebius n

/-- `d` has rank of apparition `n`: `n` is the first positive index with `d` dividing `F_n`. -/
def HasRank (d n : ℕ) : Prop := 0 < n ∧ d ∣ Nat.fib n ∧ ∀ m < n, 0 < m → ¬ d ∣ Nat.fib m

instance (d n : ℕ) : Decidable (HasRank d n) := by
  unfold HasRank
  infer_instance

theorem main : ∀ n ∈ Finset.Icc 1 20,
    ∑ d ∈ (Nat.fib n).divisors.filter (fun d => HasRank d n), f d = f n := by
  sorry

end OMA.S_mo_210286
