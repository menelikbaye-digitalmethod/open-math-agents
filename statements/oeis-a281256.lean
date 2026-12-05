import Mathlib

/-!
# OEIS A281256: existence of all runs T(n,m) in A270877

Source: https://oeis.org/A281256
Credit: @max-otc

The author conjectures that T(n,m) exists for all n ≥ 1, m ≥ 1, where T(n,m) is the least integer in the
n-th occurrence of a maximal run of exactly m consecutive integers in A270877.
Conventions: A270877 is the set of survivors of the sieve in which each survivor k eliminates every
number k + (k-1) + ... + (k-j+1) with 2 ≤ j ≤ k. This was checked against the listed terms of A270877
(1,2,4,5,6,8,13,16,...,39), but the sieve rule is reconstructed from them, not taken from the OEIS text.
A run start a is a number with a-1 not a survivor, a..a+m-1 survivors, and a+m not a survivor.
The n-th occurrence means exactly n-1 run starts of length m below a.
-/

namespace OMA.S_oeis_a281256

/-- `S n` is the set of survivors of the trapezoidal sieve among `1..n`. A number `n+1` is eliminated
if it is a sum of `j ≥ 2` consecutive integers with largest term a survivor `m`, i.e. `j*m - j*(j-1)/2`. -/
def S : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    if ∃ m ∈ S n, ∃ j ∈ Finset.Icc 2 m, n + 1 + j * (j - 1) / 2 = j * m
    then S n else insert (n + 1) (S n)

/-- `surv k` : `k` belongs to A270877. -/
abbrev surv (k : ℕ) : Prop := k ∈ S k

/-- `isRunStart m a` : `a` starts a maximal run of exactly `m` consecutive survivors. -/
abbrev isRunStart (m a : ℕ) : Prop :=
  1 ≤ a ∧ ¬ surv (a - 1) ∧ (∀ i ∈ Finset.range m, surv (a + i)) ∧ ¬ surv (a + m)

theorem main : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ∃ a, isRunStart m a ∧ ((Finset.range a).filter (fun b => isRunStart m b)).card = n - 1 := by
  sorry

end OMA.S_oeis_a281256
