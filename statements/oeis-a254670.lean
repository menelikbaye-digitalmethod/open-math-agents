import Mathlib

/-!
# A254670: Yellowstone counts equal to the corresponding prime

Source: https://oeis.org/A254670
-- Credit: @julianibarz

Statement:
Conjecture: the sequence is infinite.

Conventions:
- A098550, A254669 and A254670 have first index 1. Prime indexing starts at 1.
- A098550 starts 1, 2, 3; each later value is the least unused positive
  integer having gcd greater than 1 with the value two places earlier and
  gcd 1 with the immediately preceding value. Prefixes below are reversed.
- For p = prime(n), x_n is the position of 2*p in A098550. A254669(n)
  counts even values at most 2*p in positions 1 through x_n, including x_n.
- A254670 retains the values A254669(n) for which A254669(n) = prime(n).
  Its infinitude means that the set of retained values is infinite.
- Nat.nth is zero indexed, hence the subtraction by 1 in prime and a254670.
  Values at index 0 and Nat.nth defaults beyond a finite list are not terms.
- The local A254670 entry agrees with the catalogue. The definitions of
  A254669 and A098550 were read from the OEIS data mirror because direct
  entry and b-file requests returned 403 responses.
-/

namespace OMA.S_oeis_a254670

def admissible (reversedPrefix : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ reversedPrefix ∧
    1 < Nat.gcd k (reversedPrefix.getD 1 0) ∧
    Nat.gcd k (reversedPrefix.getD 0 0) = 1

noncomputable def reversedPrefix : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | n + 1 =>
    let l := reversedPrefix n
    sInf {k : ℕ | admissible l k} :: l

noncomputable def yellowstone (n : ℕ) : ℕ :=
  if n ≤ 3 then n else (reversedPrefix (n - 3)).headD 0

noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

noncomputable def position (v : ℕ) : ℕ :=
  sInf {i : ℕ | 0 < i ∧ yellowstone i = v}

noncomputable def a254669 (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (position (2 * prime n))).filter
    (fun i => yellowstone i % 2 = 0 ∧ yellowstone i ≤ 2 * prime n)).card

def selected (n : ℕ) : Prop :=
  1 ≤ n ∧ a254669 n = prime n

noncomputable def a254670 (n : ℕ) : ℕ :=
  a254669 (Nat.nth selected (n - 1))

def terms : Set ℕ :=
  {v | ∃ n : ℕ, selected n ∧ v = a254669 n}

theorem main : terms.Infinite := by
  sorry

end OMA.S_oeis_a254670
