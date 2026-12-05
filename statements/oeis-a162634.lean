import Mathlib

/-!
# A162634: Thue-Morse approximations with denominators 2^(2^n)+1

Source: https://oeis.org/A162634
Entry: Numerators of fractions with denominators A000215(n) approximating the Thue-Morse
constant. Entry by Vladimir Shevelev.

Conjecture (from the entry, Comments): "Conjecture. For n>=1, the fraction a(n)/A000215(n)
is a convergent corresponding to the continued fraction for the Thue-Morse constant."

Formalization notes.
* `tm k` is A010060(k), the Thue-Morse sequence: the parity of the number of 1's in the
  binary expansion of k (the sum of the binary digits, mod 2).
* The Thue-Morse constant .4124540336401... is the binary fraction 0.0110100110010110...,
  that is `Sum_{k>=0} A010060(k) / 2^(k+1)`.
* Offset 0. `a` follows the entry's Formula and PARI program: a(0) = 1,
  a(n) = 1 + (2^(2^(n-1)) - 1) * a(n-1) (this gives a(1) = 2 as in the entry);
  the subtraction is safe in the naturals since 2^(2^(n-1)) >= 1.
* A000215(n) = 2^(2^n) + 1 (Fermat numbers).
* "is a convergent of the continued fraction" uses Mathlib's simple continued fraction
  `GenContFract.of` of a real number and its sequence of convergents `convs`.
-/

namespace OMA.S_oeis_a162634

/-- A010060: the Thue-Morse sequence. -/
def tm (k : ℕ) : ℕ := (Nat.digits 2 k).sum % 2

/-- The Thue-Morse constant `Sum_{k>=0} A010060(k) / 2^(k+1)`. -/
noncomputable def tmConst : ℝ := ∑' k : ℕ, (tm k : ℝ) / 2 ^ (k + 1)

/-- A162634. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (2 ^ (2 ^ n) - 1) * a n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, (GenContFract.of tmConst).convs k = (a n : ℝ) / ((2 : ℝ) ^ (2 ^ n) + 1) := by
  sorry

end OMA.S_oeis_a162634
