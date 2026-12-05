import Mathlib

/-!
# A285385: the gaps between the 1s of the limiting 1-word of 0 -> 11, 1 -> 01

Source: https://oeis.org/A285385
Credit: @ivillar

Status: open conjecture (Velin Yanev, Mar 23 2019).

A285384 (offset 1) is the limiting 1-word of the morphism phi: 0 -> 11, 1 -> 01, as in its
example 0 -> 11 -> 0101 -> 11011101 -> 0101110101011101 -> ...; data 1, 1, 0, 1, 1, 1, 0, 1, 0,
1, 0, 1, 1, 1, 0, 1, ... The iterates phi^(2k+1)(0) = phi^(2k)(1) phi^(2k)(1) all begin with
phi^(2k)(1), and each phi^(2k)(1) is a prefix of the next, so the limiting word is the infinite
word W = W(1) W(2) W(3) ... with W(1) = 1 and W = phi(phi(W)); that is, for every i >= 1 the
block W(4i-3) W(4i-2) W(4i-1) W(4i) is phi(phi(W(i))). These equations determine W.

A285385 (offset 1): positions of 1 in A285384; data 1, 2, 4, 5, 6, 8, 10, 12, 13, 14, ...
So A285385(n) = `Nat.nth (fun m => 1 ≤ m ∧ W m = 1) (n - 1)` (the n-th smallest position).

A096268 (offset 0): the period-doubling word, the fixed point of psi: 0 -> 01, 1 -> 00; it is
the infinite word D = D(0) D(1) ... with D(0) = 0 and D = psi(D), i.e. D(2i) D(2i+1) = psi(D(i));
data 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, ...

Conjecture (Velin Yanev, Mar 23 2019): a(n + 1) = a(n) + A096268(a(n) - 1) + 1 for all n > 0,
where a = A285385.
-/

namespace OMA.S_oeis_a285385

/-- The morphism 0 -> 11, 1 -> 01 on finite words. -/
def phi (L : List ℕ) : List ℕ := L.flatMap (fun x => if x = 0 then [1, 1] else [0, 1])

/-- The morphism 0 -> 01, 1 -> 00 on finite words. -/
def psi (L : List ℕ) : List ℕ := L.flatMap (fun x => if x = 0 then [0, 1] else [0, 0])

/-- Yanev's conjecture: A285385(n+1) = A285385(n) + A096268(A285385(n) - 1) + 1, n ≥ 1. -/
theorem main : ∀ W D : ℕ → ℕ,
    W 1 = 1 →
    (∀ i : ℕ, 1 ≤ i →
      [W (4 * i - 3), W (4 * i - 2), W (4 * i - 1), W (4 * i)] = phi (phi [W i])) →
    D 0 = 0 →
    (∀ i : ℕ, [D (2 * i), D (2 * i + 1)] = psi [D i]) →
    ∀ n : ℕ, 1 ≤ n →
      Nat.nth (fun m => 1 ≤ m ∧ W m = 1) n =
        Nat.nth (fun m => 1 ≤ m ∧ W m = 1) (n - 1) +
          D (Nat.nth (fun m => 1 ≤ m ∧ W m = 1) (n - 1) - 1) + 1 := by
  sorry

end OMA.S_oeis_a285385
