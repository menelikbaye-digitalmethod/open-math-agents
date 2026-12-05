import Mathlib

/-!
# Wieferich primes and identities for the Euler quotients of 2^n+1 and (2^n+1)/3

Source: https://mathoverflow.net/questions/483951
Credit: @JeremyDevs

Question (MathOverflow 483951, 2024), Q1. Let `n > 1` be an odd integer. Define the Euler
quotient `a(n) = ((2^{φ(n)} - 1) mod n^2) / n`, and let `W(n) = (2^n + 1)/3` and
`V(n) = 2^n + 1`. Experimentally for `n` up to `200` we have the identities
`n (-V(n) + a(V(n))) + φ(V(n)) = 0` (1) and `n (-W(n) + a(W(n))) + 3 φ(W(n)) = 0` (2).
Q1: Are the identities true?

The answer is yes (the answer at the source proves (1) via Zsigmondy's theorem and says (2) is
similar), and `main` states both identities for every odd `n > 1`.

Conventions:
* `a m = (2 ^ φ(m) - 1) % m ^ 2 / m` in `ℕ` (the residue is taken in `[0, m^2)` as in the
  code of the source, and the division by `m` is exact); `φ` is `Nat.totient`.
* `W n = (2 ^ n + 1) / 3` is an exact division for odd `n`.
* The identities involve negative terms and are stated in `ℤ`.
-/

namespace OMA.S_mo_483951

/-- The Euler quotient `a(m) = ((2^{φ(m)} - 1) mod m^2) / m`. -/
def a (m : ℕ) : ℕ := (2 ^ Nat.totient m - 1) % m ^ 2 / m

/-- `V(n) = 2^n + 1`. -/
def V (n : ℕ) : ℕ := 2 ^ n + 1

/-- `W(n) = (2^n + 1)/3`. -/
def W (n : ℕ) : ℕ := (2 ^ n + 1) / 3

/-- For odd `n > 1`: `n (-V(n) + a(V(n))) + φ(V(n)) = 0` and
`n (-W(n) + a(W(n))) + 3 φ(W(n)) = 0`. -/
theorem main : ∀ n : ℕ, 1 < n → Odd n →
    (n : ℤ) * (-(V n : ℤ) + (a (V n) : ℤ)) + (Nat.totient (V n) : ℤ) = 0 ∧
    (n : ℤ) * (-(W n : ℤ) + (a (W n) : ℤ)) + 3 * (Nat.totient (W n) : ℤ) = 0 := by
  sorry

end OMA.S_mo_483951
