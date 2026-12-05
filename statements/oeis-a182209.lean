import Mathlib

/-!
# A182209: least m >= n such that the Hamming distance D(n,m) = 3

Source: https://oeis.org/A182209
Conjecture: https://oeis.org/A209554 (Vladimir Shevelev, Seqfan list, Apr 05 2012)

A182209 says (formula section, Vladimir Shevelev, Apr 25 2012): "Using this formula, we can
prove conjecture formulated in comment in A209554 in case k=3."

The conjecture of A209554 reads: "Let n>=3 be odd and k>=2. We say that n possesses a
property S_k, if for every integer m from interval [0,n) with the Hamming distance D(m,n) in
[2,k], there exists an integer h from (m,n) with D(m,h)=D(m,n). Conjecture: Odd n>3
possesses the property S_k iff n has the form n=2^(2*k-1)*t+1."

This file states the case k = 3 named in A182209 (the case k = 2 belongs to A182187).

Formalization notes.
* `D m n` is the Hamming distance: the number of 1 bits of `m XOR n`, computed as the sum of
  the binary digits of `m ^^^ n`.
* `S k n` is the property S_k: every `m` with `0 ≤ m < n` and `2 ≤ D m n ≤ k` has some `h`
  with `m < h < n` and `D m h = D m n`.
* The form `2^(2k-1)*t+1` is taken with `t` a natural number; for `k = 3` it is `32t+1`.
-/

namespace OMA.S_oeis_a182209

/-- Hamming distance between the binary expansions of `m` and `n`. -/
def D (m n : ℕ) : ℕ := (Nat.digits 2 (m ^^^ n)).sum

/-- Shevelev's property S_k of A209554. -/
def S (k n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → 2 ≤ D m n → D m n ≤ k → ∃ h : ℕ, m < h ∧ h < n ∧ D m h = D m n

theorem main : ∀ n : ℕ, Odd n → 3 < n → (S 3 n ↔ ∃ t : ℕ, n = 2 ^ (2 * 3 - 1) * t + 1) := by
  sorry

end OMA.S_oeis_a182209
