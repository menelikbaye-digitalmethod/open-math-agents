import Mathlib

/-!
# OEIS A166040: zeros of partial sums of Jacobi symbols modulo 2n+1

Source: https://oeis.org/A166040
Credit: Sudharsan Rajendiran

A166040(n), for `n ≥ 0`, is the number of times the partial sum `Sum_{i=1..u} J(i, 2n+1)` of
Jacobi symbols takes the value zero as `u` ranges over `1, ..., 2n`. Antti Karttunen made four
conjectures (Oct 08 2009): 1) all odd natural numbers occur; 2) each of them occurs infinitely many
times; 3) all even natural numbers occur; 4) each even number `> 0` occurs only finitely many times.
We state conjectures 1, 2 and 3 as a conjunction. Conjecture 4 is not stated, since the entry
itself says that it can be disputed.

Conventions: the name says `u` ranges from 1 to `2n+1`, but the listed data (checked numerically
for all listed terms) count only `u ≤ 2n`: for `u = 2n+1` the full sum is zero whenever `2n+1` is not
a square, and that final zero is not counted. We follow the data. `J(i, k)` is `jacobiSym i k`.
-/

namespace OMA.S_oeis_a166040

/-- A166040(n): the number of `u ∈ [1, 2n]` with `Sum_{i=1..u} J(i, 2n+1) = 0`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 * n)).filter fun u : ℕ =>
    ∑ i ∈ Finset.Icc (1 : ℕ) u, jacobiSym (i : ℤ) (2 * n + 1) = 0).card

theorem main :
    (∀ m : ℕ, Odd m → ∃ n, a n = m) ∧
    (∀ m : ℕ, Odd m → {n : ℕ | a n = m}.Infinite) ∧
    (∀ m : ℕ, Even m → ∃ n, a n = m) := by
  sorry

end OMA.S_oeis_a166040
