import Mathlib

/-!
# OEIS A282799: Barker's closed forms, recurrence and g.f. for Rule 505 (x-axis, origin to right edge)

Source: https://oeis.org/A282799 (OEIS Foundation, CC BY-SA 4.0).
Credit: @trnorga

Entry A282799 (Robert Price, Feb 21 2017), offset 0: Decimal representation of the x-axis, from the
origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton
defined by Rule 505, based on the 5-celled von Neumann neighborhood. Initialized with a single black
(ON) cell at stage zero. Data: 1, 0, 7, 2, 31, 10, 127, 42, 511, 170, 2047, 682, ...

Conjectures from Colin Barker, Feb 21 2017:
a(n) = 2^(n+1) - 1 for n even.
a(n) = (2^n - 2) / 3 for n odd.
a(n) = 5*a(n-2) - 4*a(n-4) for n>3.
G.f.: (1 + 2*x^2 + 2*x^3) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)).

Formalization notes:
* Rule numbering: Wolfram's outer totalistic code on the 5-celled von Neumann neighborhood, as the
  entry's program (CAStep with kernel {{0,2,0},{2,1,2},{0,2,0}}) applies it: the new state of a cell
  is bit 2*s + c of the rule number, where c is its old state and s the number of its four neighbors
  (x +- 1, y) and (x, y +- 1) that are ON. So 505 = 111111001_2 turns an OFF cell with no ON
  neighbor ON, which is why the background of the plane is not fixed.
* Initial condition: stage 0 has the origin ON and every other cell of Z x Z OFF; every stage applies
  the rule to the whole plane. The entry's program does the same on a finite zero-padded grid, and
  its trimmed window at stage n (radius n) is far from the boundary, so both agree on a(n) there.
* Reading convention: a(n) reads the cells (0,0), ..., (n,0) of stage n as a binary number, the
  origin most significant, as the entry's program does (Part[ca[[i]][[i]], Range[i, 2*i-1]]).
* The statement is the conjunction of the three conjectures of the site's problem, in the entry's
  order (the two closed forms, which cover n = 0 and n = 1 too, are kept without an n-range, as the
  entry states them). The recurrence is stated in the integers; the odd closed form is stated in the
  rationals, where the division by 3 is exact.
* The generating function is A(x) = Sum_{n >= 0} a(n) x^n over the rationals, and the identity is
  stated as A = N * D⁻¹, where D = (1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x) has constant term 1.
* The definition gives a(0..12) = 1, 0, 7, 2, 31, 10, 127, 42, 511, 170, 2047, 682, 8191, the
  entry's terms.
-/

namespace OMA.S_oeis_a282799

open PowerSeries

/-- Rule 505: the new state of a cell from its own state `c` and its number `s` of ON von Neumann
neighbors (Wolfram's outer totalistic code: bit `2*s + c` of the rule number). -/
def rule (c : Bool) (s : ℕ) : Bool := (505 : ℕ).testBit (2 * s + cond c 1 0)

/-- The four von Neumann neighbors of a cell. -/
def nbrs (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

/-- The automaton on `ℤ × ℤ`, started from the single ON cell at the origin. -/
def state : ℕ → ℤ × ℤ → Bool
  | 0, p => decide (p = (0, 0))
  | t + 1, p => rule (state t p) ((nbrs p).countP (fun q => state t q))

/-- A282799(n): the cells `(0,0), ..., (n,0)` of stage `n`, origin first, read as a binary
number. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if state n ((k : ℤ), 0) then 2 ^ (n - k) else 0

/-- The generating function `Sum_{n >= 0} a(n) x^n`. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

/-- Barker's conjectures for A282799. -/
theorem main :
    (∀ n : ℕ, Even n → (a n : ℤ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, Odd n → (a n : ℚ) = (2 ^ n - 2) / 3) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) ∧
    A = (1 + 2 * X ^ 2 + 2 * X ^ 3) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X))⁻¹ := by
  sorry

end OMA.S_oeis_a282799
