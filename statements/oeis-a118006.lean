import Mathlib

/-!
# A118006: A generating function for the limiting reversal word

Source: https://oeis.org/A118006
Credit: Eric W. Weisstein (sequence), Michel Dekking (morphism),
W. Hebisch and M. Rubey (conjecture), Michael Somos (corrected equation)
Text credit: OEIS Foundation, CC BY-SA 4.0.

The word starts at 01. Each step appends a second copy of the word and then
its reversal. Use Dekking's uniform four-symbol morphism and coding from the
OEIS entry, with symbols relabelled 0 through 3. The series starts with the
first bit at degree zero. Compare coefficients in the conjectured equation.
The right-hand series simplifies to
(x + x² + 2x³ + 2x⁴ + x⁵ + x⁶) / (1 - x⁶).
-/

namespace OMA.S_oeis_a118006

def image (a : Fin 4) (j : Fin 3) : Fin 4 :=
  (![![0, 1, 0], ![1, 2, 3], ![0, 1, 2], ![3, 2, 3]] : Fin 4 → Fin 3 → Fin 4) a j

def symbol : ℕ → Fin 4
  | 0 => 0
  | n + 1 => image (symbol ((n + 1) / 3)) ⟨(n + 1) % 3, by omega⟩
termination_by n => n
decreasing_by omega

def bit (a : Fin 4) : ℤ := (![0, 1, 1, 0] : Fin 4 → ℤ) a

def coefficient (n : ℕ) : ℤ := bit (symbol n)

def previous (n shift : ℕ) : ℤ := if shift ≤ n then coefficient (n - shift) else 0

def composed (n : ℕ) : ℤ :=
  if 2 ≤ n ∧ (n - 2) % 3 = 0 then coefficient ((n - 2) / 3) else 0

def periodic (n : ℕ) : ℤ := if n = 0 then 0 else if n % 6 = 3 ∨ n % 6 = 4 then 2 else 1

def leftCoefficient (n : ℕ) : ℤ := coefficient n + previous n 1 + previous n 2 - composed n

theorem main : ∀ n : ℕ, leftCoefficient n = periodic n := by sorry

end OMA.S_oeis_a118006
