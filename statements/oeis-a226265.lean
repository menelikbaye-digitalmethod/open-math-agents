import Mathlib

/-!
# A226265: Enumeration of additive codes of type (n, 1, 1, 1)

Source: https://oeis.org/A226265
Credit: Lars Blomberg (sequence), Colin Barker (conjecture)
Text credit: OEIS Foundation, CC BY-SA 4.0.

Use the enumeration in Lemma 8 of Siap and Aydogdu (arXiv:1303.6985).
The binary length is n + 1 and the length over the integers modulo eight
is three. The power-of-two factor is 2³. The Gaussian multinomial for flags
of dimensions one and two in a three-dimensional binary space is 7 * 3.
The remaining Gaussian binomial is left in its product form.
-/

namespace OMA.S_oeis_a226265

def factor (n i : ℕ) : ℚ := ((2 : ℚ)^(n + 1) - 2^i) / (2^n - 2^i)

def gaussian (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, factor n i

def count (n : ℕ) : ℚ := 2^3 * (7 * 3) * gaussian n

theorem main : ∀ n : ℕ, 0 < n → count n = 168 * (2^(n + 1) - 1) := by sorry

end OMA.S_oeis_a226265
