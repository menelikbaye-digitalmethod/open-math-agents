import Mathlib

/-!
# A124116: a(n) is the smallest positive integer such that a(n)+10^k is prime for 1 <= k <= n.

Source: https://oeis.org/A124116
Credit: @sobrien032

Definition (Anton Vrba, 2006, revision 23, offset 1): for each natural index `n ≥ 1`,
`a(n)` is the least positive natural number `x` such that `x + 10^k` is prime for every
natural exponent `k` with `1 ≤ k ≤ n`. The starting value `x` need not be prime.
The graph predicate `IsTerm n x` expresses that `x` is this least value. It has no witness
if the set of candidates is empty or the index is zero. Values may repeat at different indices.
In the OEIS offset `1,3`, the second number records that the third listed term is the first
one with absolute value greater than 1.

The entry's conjecture (Charles R. Greathouse IV, 2012): "Infinite under Dickson's conjecture."
Here infinite means that `a(n)` exists for every index `n ≥ 1`.

Dickson's conjecture says that any finite family of forms `aᵢ x + bᵢ` with integer
coefficients and positive slopes simultaneously takes positive prime values at infinitely
many positive integer inputs, provided that for each prime `p` some integer input avoids
divisibility by `p` in every form. Infinitely many positive inputs means that such an input
exists above every natural bound.
-/

namespace OMA.S_oeis_a124116

/-- Dickson's conjecture for finite families of integer linear forms. -/
def DicksonConjecture : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℤ),
    (∀ i, 1 ≤ a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ (p : ℤ) ∣ a i * x + b i) →
    ∀ bound : ℕ, ∃ x : ℕ, bound < x ∧
      ∀ i, ∃ q : ℕ, q.Prime ∧ a i * (x : ℤ) + b i = (q : ℤ)

/-- The condition that `x` is the value of A124116 at index `n`. -/
def IsTerm (n x : ℕ) : Prop :=
  1 ≤ n ∧ IsLeast {y : ℕ | 0 < y ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (y + 10 ^ k).Prime} x

/-- Every index of A124116 has a value under Dickson's conjecture. -/
theorem main : DicksonConjecture → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, IsTerm n x := by
  sorry

end OMA.S_oeis_a124116
