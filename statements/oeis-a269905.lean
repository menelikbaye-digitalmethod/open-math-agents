import Mathlib

/-!
# A269905: Smallest of n^2 primes in an arithmetic progression that form an n X n magic square with the least magic sum, or 0 if no such magic square exists.

Source: https://oeis.org/A269905
Credit: @sobrien032

"a(n) > 0 for every n >= 3 under Dickson's conjecture."

The offset is 1,1. The orders begin at 1, and the first term, 2, is already
greater than 1 in absolute value. The listed terms are 2, 0, 199, 53297929.
The function is defined on naturals, with 0 assigned outside the sequence at order 0.

The n² entries are distinct positive primes. They are the terms of an increasing
arithmetic progression with positive common difference, indexed from 0 to n² − 1.
A one-term progression can be represented with any positive common difference.
A bijection places the progression indices in the square. Each row, each column,
and the two corner-to-corner diagonals have the same sum.

The magic sum is minimized over all such squares of the given order, as in A269904.
The output is the first (smallest) prime of a progression at that least sum.
If several progressions tie for least sum, we take the smallest first prime.
If there is no such square, the output is zero.

Dickson's conjecture is stated for finite families of integer affine forms with
positive slopes. Admissibility requires that for each positive prime there be an
integer input at which that prime does not divide the product. The conjecture
supplies infinitely many positive natural inputs at which all values are positive
primes. Taking integer values to naturals sends nonpositive values to zero, which
is not prime.
-/

namespace OMA.S_oeis_a269905

/-- Each row, column and main diagonal of the square sums to s. -/
def HasMagicSum {n : ℕ} (square : Fin n → Fin n → ℕ) (s : ℕ) : Prop :=
  (∀ i, ∑ j, square i j = s) ∧
  (∀ j, ∑ i, square i j = s) ∧
  (∑ i, square i i) = s ∧
  (∑ i, square i i.rev) = s

/-- A prime progression starting at x can fill an order-n square of magic sum s. -/
def Attainable (n s x : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧
    (∀ k : Fin (n * n), (x + k.val * d).Prime) ∧
    ∃ e : Fin n × Fin n ≃ Fin (n * n),
      HasMagicSum (fun i j => x + (e (i, j)).val * d) s

open Classical in
/-- The first prime at the least magic sum, with the least first prime breaking ties. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if hs : ∃ s, ∃ x, Attainable n s x then
    Nat.find (Nat.find_spec hs)
  else 0

/-- Dickson's conjecture for finite families of positive-slope integer linear forms. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ¬ ((p : ℤ) ∣ ∏ i, (a i * t + b i))) →
    {t : ℕ | 0 < t ∧ ∀ i, (a i * (t : ℤ) + b i).toNat.Prime}.Infinite

/-- The Dickson-conditional positivity assertion in the entry. -/
theorem main : DicksonConjecture → ∀ n : ℕ, 3 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a269905
