import Mathlib

/-!
# Inverting the lexicographically earliest AND-constrained permutation

Sources: https://oeis.org/A316385, https://oeis.org/A316472,
https://oeis.org/A153142, https://oeis.org/A053645.
The first two sequences use positive indices. Position zero is padded by zero.
-/
namespace OMA.S_oeis_a316472

/-- At each step choose the least unused positive value containing every
one-bit of the parent value if the current index is even. An odd index
has no parent constraint. -/
def Greedy (f : ℕ → ℕ) : Prop := f 0 = 0 ∧ ∀ n, 0 < n →
    IsLeast {x : ℕ | 0 < x ∧ (∀ j, 0 < j → j < n → f j ≠ x) ∧
      (n%2 = 0 → f (n/2) &&& x = f (n/2))} (f n)

/-- A053645 after A153142 on a k-bit tail following the leading one.
Complement the initial run of ones and the first zero, if any. -/
def changed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => if i < 2^k then 2^k+i else changed k (i-2^k)

/-- The exponent in the source is L(n)-L(b)-1, with L(0)=-1;
using the binary length of b gives the same expression including b=0. -/
def position (k i : ℕ) : ℕ :=
  let b := changed k i
  (2*b+1)*2^(k - (if b=0 then 0 else b.log2+1))

/-- Writing n = 2^k+i with i < 2^k represents every positive n exactly
once. The unique values of the greedy sequence at the proposed inverse
indices recover n. -/
theorem main : ∃ f : ℕ → ℕ, Greedy f ∧ (∀ g, Greedy g → g=f) ∧ ∀ k i : ℕ, i < 2^k →
    f (position k i) = 2^k+i := by
  sorry

end OMA.S_oeis_a316472
