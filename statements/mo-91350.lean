import Mathlib

/-!
# Primality criteria for specific class of Wagstaff numbers ?

Source: https://mathoverflow.net/questions/91350
Credit: @JeremyDevs

Question (MathOverflow 91350, 2012). Let `W_p = (2^p + 1)/3` be a Wagstaff number with
`p ≡ 1 (mod 4)`, and define the sequence `S_i = 8 S_{i-1}^4 - 8 S_{i-1}^2 + 1` with `S_0 = 3/2`.
Conjecture: `W_p` is a prime iff `S_{(p-1)/2} ≡ 3/2 (mod W_p)`.

`main` states the conjecture.

Conventions:
* `p` is a prime (as for Wagstaff numbers) with `p % 4 = 1`.
* The sequence is computed in `ZMod W_p`, where `3/2` is `3 * 2⁻¹` (`W_p` is odd, so `2` is
  invertible).
-/

namespace OMA.S_mo_91350

/-- The sequence `S_0 = 3/2`, `S_i = 8 S_{i-1}^4 - 8 S_{i-1}^2 + 1` modulo `N`. -/
def S (N : ℕ) : ℕ → ZMod N
  | 0 => 3 * (2 : ZMod N)⁻¹
  | i + 1 => 8 * S N i ^ 4 - 8 * S N i ^ 2 + 1

/-- For a prime `p ≡ 1 (mod 4)`, the Wagstaff number `W_p = (2^p + 1)/3` is prime iff
`S_{(p-1)/2} ≡ 3/2 (mod W_p)`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (((2 ^ p + 1) / 3).Prime ↔
      S ((2 ^ p + 1) / 3) ((p - 1) / 2) = 3 * (2 : ZMod ((2 ^ p + 1) / 3))⁻¹) := by
  sorry

end OMA.S_mo_91350
