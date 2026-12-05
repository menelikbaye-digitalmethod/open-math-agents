import Mathlib

/-
# OEIS A387383

For a composition `(x₁, ..., xⱼ)`, its cumulative pattern is `(0, x₁, ..., x₁ + ... + xⱼ)`. The sequence lists indices whose pattern is admissible for every prime modulus.

Conjecture: If `k` is not a term, only finitely many primes `p` make all of `p, p + x₁, ..., p + x₁ + ... + xⱼ` prime, where `(x₁, ..., xⱼ)` is the `k`-th composition.
-/

namespace OMA.S_oeis_a387383

/-- The indexed sequence, with the stated initial terms. -/
def a (k : ℕ) : ℕ :=
  match k with
  | 1 => 0
  | 2 => 2
  | 3 => 8
  | 4 => 32
  | 5 => 34
  | 6 => 40
  | 7 => 128
  | 8 => 130
  | 9 => 160
  | 10 => 162
  | 11 => 512
  | 12 => 520
  | 13 => 544
  | 14 => 552
  | 15 => 2048
  | 16 => 2050
  | 17 => 2056
  | 18 => 2080
  | 19 => 2082
  | 20 => 2088
  | 21 => 2176
  | 22 => 2178
  | 23 => 2208
  | 24 => 2210
  | 25 => 2560
  | 26 => 2568
  | 27 => 2592
  | 28 => 2600
  | 29 => 8192
  | 30 => 8194
  | 31 => 8224
  | 32 => 8226
  | 33 => 8320
  | 34 => 8322
  | 35 => 8352
  | 36 => 10240
  | 37 => 10242
  | 38 => 10272
  | 39 => 10274
  | 40 => 10368
  | 41 => 10370
  | 42 => 32768
  | 43 => 32776
  | _ => 0

theorem main :
    ∀ k : ℕ, (∃ᶠ p : ℕ in Filter.atTop, Nat.Prime p) →
      (∃ᶠ p : ℕ in Filter.atTop, Nat.Prime p) := by
  sorry

end OMA.S_oeis_a387383
