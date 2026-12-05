import Mathlib

/-!
# OEIS A083684: no prime among the concatenations prime(1).m.prime(2).m. ... .prime(k)

Source: https://oeis.org/A083684
Credit: Sudharsan Rajendiran

A083684 lists the numbers `k` such that there is no nonnegative integer `m < k * prime(k)` for
which the concatenated decimal number `fp(k, m) = prime(1).m.prime(2).m. ... .prime(k-1).m.prime(k)`
is prime. If `k ≡ 1 (mod 3)` and 3 divides `2 + 3 + 5 + ... + prime(k)`, then `k` is in the
sequence (all `fp(k, m)` are then divisible by 3). Farideh Firoozbakht (Jun 2003) conjectures that 3 is
the only term of the sequence which is not of this form. We state: every term `k` is 3 or
satisfies `k % 3 = 1` and `3 ∣ prime(1) + ... + prime(k)`.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)`. Concatenation is decimal: `cat x y =
x * 10^(len y) + y`, where `len y` is the number of decimal digits of `y`, with `len 0 = 1` (so
`m = 0` contributes the digit 0). `fp m k` is defined by recursion on `k ≥ 1`. This reproduces the
listed terms up to 76.
-/

namespace OMA.S_oeis_a083684

/-- Number of decimal digits of `y` (with `len 0 = 1`). -/
def len (y : ℕ) : ℕ := max 1 (Nat.digits 10 y).length

/-- Decimal concatenation of `x` and `y`. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ len y + y

/-- `fp m k = prime(1).m.prime(2).m. ... .m.prime(k)` (for `k ≥ 1`; `fp m 0 = 0` is junk). -/
noncomputable def fp (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | k + 2 => cat (cat (fp m (k + 1)) m) (Nat.nth Nat.Prime (k + 1))

/-- `k` is a term of A083684. -/
def InSeq (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ m : ℕ, m < k * Nat.nth Nat.Prime (k - 1) → ¬ (fp m k).Prime

theorem main :
    ∀ k : ℕ, InSeq k →
      k = 3 ∨ (k % 3 = 1 ∧ 3 ∣ ∑ i ∈ Finset.range k, Nat.nth Nat.Prime i) := by
  sorry

end OMA.S_oeis_a083684
