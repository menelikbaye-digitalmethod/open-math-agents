import Mathlib

/-!
# A262147: Reduced numerators of the flowsnake spiral parameters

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

namespace OMA.S_oeis_a262147

def base : ℕ → ℤ
  | 0 => 3
  | n + 1 => 7 * (base n + if n % 2 = 0 then 10 else 26) + 24

def block (k : ℕ) (p : Fin 6) : ℤ :=
  (![base (2 * k), base (2 * k) + 10, base (2 * k + 1), base (2 * k + 1) + 10,
    (base (2 * k + 1) + 18) / 7, base (2 * k + 1) + 26] : Fin 6 → ℤ) p

def phase (n : ℕ) : Fin 6 := ⟨n % 6, by omega⟩

def terms (n : ℕ) : ℤ := block (n / 6) (phase n)

theorem main : ∀ n : ℕ, terms (n + 12) = 50 * terms (n + 6) - 49 * terms n := by sorry

end OMA.S_oeis_a262147
