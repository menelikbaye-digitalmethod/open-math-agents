import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Basic

/-!
# The recursive Fibonacci permutation and a second admissible input

Source: https://mathoverflow.net/questions/444762/uniqueness-of-the-permutation

For positive n, idx is the source's A072649 index: k occurs fib(k) times,
or equivalently fib(k+1)<=n<fib(k+2). Every recursively evaluated argument
is smaller than n. The two definitions below reproduce the source's a(n)
and b(n), with n=0 handled separately and Iverson brackets as if expressions.

transform c is exactly the source's modification replacing u(n)=b(s(n))
by u(n)=c(s(n)), with integer arithmetic for v(n)=c(s(n))-auxiliary(s(n)).
A resulting permutation of the nonnegative integers is expressed by a
bijective natural-valued function whose cast equals this integer formula.
The proof establishes nonnegative subtraction bounds for the original recursion.
Both source questions are asserted: b is a permutation, and a distinct
permutation c still produces a permutation after the prescribed replacement.
-/

namespace OMA.S_mo_444762

def idx (n : ℕ) : ℕ := Nat.findGreatest (fun k => Nat.fib (k + 1) ≤ n) n

def auxiliary (n : ℕ) : ℕ :=
  if _hn : n = 0 then 0 else
  let k := idx n
  let h := Nat.fib k
  let p := n - h
  let q := Nat.fib (k - 1)
  if p < 2 * q then
    if p < h then q else h - auxiliary (p - q)
  else 0
termination_by n
decreasing_by
  have hi : 0 < idx n := by
    have h : 1 ≤ idx n := Nat.le_findGreatest (m := 1) (by omega)
      (by simpa using (show 1 ≤ n by omega))
    omega
  have hp : 0 < Nat.fib (idx n) := Nat.fib_pos.mpr hi
  omega

def permutation (n : ℕ) : ℕ :=
  if _hn : n = 0 then 0 else
  let k := idx n
  let r := Nat.fib (k + 1)
  let s := n - r
  let t := idx s
  let u := permutation s
  let v := u - auxiliary s
  r + if s = 0 then 0 else
    (if k = t + 2 then v else 0) +
    (if k = t + 3 then Nat.fib (t + 1) + v else 0) +
    (if t + 3 < k then u else 0)
termination_by n
decreasing_by
  have hp : 0 < Nat.fib (idx n + 1) := Nat.fib_pos.mpr (by omega)
  omega

def transform (c : ℕ → ℕ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
  let k := idx n
  let r := Nat.fib (k + 1)
  let s := n - r
  let t := idx s
  let u : ℤ := c s
  let v := u - (auxiliary s : ℤ)
  (r : ℤ) + if s = 0 then 0 else
    (if k = t + 2 then v else 0) +
    (if k = t + 3 then (Nat.fib (t + 1) : ℤ) + v else 0) +
    (if t + 3 < k then u else 0)


theorem main : Function.Bijective permutation ∧
    ∃ c : ℕ → ℕ, Function.Bijective c ∧ c ≠ permutation ∧
      ∃ d : ℕ → ℕ, Function.Bijective d ∧ ∀ n : ℕ, (d n : ℤ) = transform c n := by
  sorry

end OMA.S_mo_444762
