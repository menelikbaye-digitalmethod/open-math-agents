import Mathlib

/-!
# Finiteness of the points on the 3 critical lines of the EKG sequence (A152519)

Source: https://oeis.org/A152519

Credit: @max-otc

Conjecture (Artur Jasinski, 2008): the set of indices k lying on the three critical lines of the
EKG sequence A064413, i.e. a(k) = k, or 2*a(k) = 3*k, or 2*a(k) = k, is finite.
Conventions: the EKG sequence has offset 1 (a(1)=1, a(2)=2), and k ranges over k ≥ 1.
Not stated here: the question '(and complete?)', i.e. whether the known points are all of them.
-/

namespace OMA.S_oeis_a152519

/-- Reversed list of the first n+2 terms of the EKG sequence: `ekgList n` has the terms
a(1), ..., a(n+2) in reverse order (latest term first). Each new term is the least number
not yet used that shares a factor with the latest term. -/
noncomputable def ekgList : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => (sInf {m : ℕ | m ∉ ekgList n ∧ 1 < Nat.gcd m (ekgList n).head!}) :: ekgList n

/-- The EKG sequence A064413 with offset 1: a(1) = 1, a(2) = 2, and a(n) for n ≥ 2 is the
head of `ekgList (n-2)`. -/
noncomputable def ekg (n : ℕ) : ℕ :=
  if n = 1 then 1 else (ekgList (n - 2)).head!

/-- Conjecture: only finitely many k ≥ 1 lie on the critical lines
a(k) = k, 2 a(k) = 3 k, or 2 a(k) = k. -/
theorem main : {k : ℕ | 1 ≤ k ∧ (ekg k = k ∨ 2 * ekg k = 3 * k ∨ 2 * ekg k = k)}.Finite := by
  sorry

end OMA.S_oeis_a152519
