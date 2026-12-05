import Mathlib

/-!
# A262148: Reduced denominators of the flowsnake spiral parameters

Source: https://oeis.org/A262148
Source: https://oeis.org/A262147
Credit: Bradley Klee (sequence), Colin Barker (conjecture)
Text credit: OEIS Foundation, CC BY-SA 4.0.

Use the construction in A262147. At level L the raw denominator is 8 * 7^L.
The first numerator starts at three and then grows by the alternating
offsets of the published algorithm. Its distance below 3 * 7^L alternates
between 18 and 32. Keeping fractions below 3/8 gives two entries at an odd
level and four at the following even level. Their positive distances below
3/8 decrease within each level and across the two boundaries. The third
entry of an even level cancels a factor of seven. All raw numerators are odd,
and the other five residues are nonzero modulo seven. Index the resulting
six-term blocks starting at zero.
-/

namespace OMA.S_oeis_a262148

def block (k : ℕ) (p : Fin 6) : ℤ :=
  8 * (7 : ℤ)^(2 * k + if p = 0 ∨ p = 1 ∨ p = 4 then 1 else 2)

def phase (n : ℕ) : Fin 6 := ⟨n % 6, by omega⟩

def terms (n : ℕ) : ℤ := block (n / 6) (phase n)

theorem main : ∀ n : ℕ, terms (n + 6) = 49 * terms n := by sorry

end OMA.S_oeis_a262148
