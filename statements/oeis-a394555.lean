import Mathlib

/-!
# OEIS A394555: powerful k whose same-radical partial sum has the same radical

Source: https://oeis.org/A394555
Credit: Sudharsan Rajendiran

A394555 lists the powerful numbers `k` such that
`rad(Sum {m ≤ k : rad(m) = rad(k)}) = rad(k)`, where `rad = A007947` is the squarefree kernel
(`36, 484, 1800, 7396, ...`). The entry reports no intersection with A383394 (perfect powers of
Achilles numbers) below `2^46`, and conjectures that this sequence intersects A383394.

Conventions: `rad n` is the product of the distinct prime factors of `n`. A number `k ≥ 1` is
powerful if `p^2 ∣ k` for every prime `p ∣ k`. An Achilles number is a powerful number that is not
a perfect power `b^j` with `j ≥ 2` (A052486). A383394 consists of the numbers `A^e` with `A` an
Achilles number and `e ≥ 2`. The sum ranges over `1 ≤ m ≤ k`. The conjecture is the existence of a
term of A394555 that lies in A383394. The defining property reproduces the terms below 50000
(checked numerically).
-/

namespace OMA.S_oeis_a394555

/-- The squarefree kernel `rad(n)` (A007947). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `k` is powerful: `k ≥ 1` and `p^2 ∣ k` for every prime `p ∣ k` (A001694). -/
def Powerful (k : ℕ) : Prop := 0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

/-- `A` is an Achilles number: powerful but not a perfect power (A052486). -/
def Achilles (A : ℕ) : Prop := Powerful A ∧ ¬ ∃ b j : ℕ, 2 ≤ j ∧ A = b ^ j

/-- The defining property of A394555. -/
def InSeq (k : ℕ) : Prop :=
  Powerful k ∧ rad (∑ m ∈ (Finset.Icc 1 k).filter (fun m => rad m = rad k), m) = rad k

theorem main : ∃ k : ℕ, InSeq k ∧ ∃ A e : ℕ, Achilles A ∧ 2 ≤ e ∧ k = A ^ e := by
  sorry

end OMA.S_oeis_a394555
