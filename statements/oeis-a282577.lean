import Mathlib

/-!
# OEIS A282577: Barker's closed forms, recurrence and g.f. for Rule 553 (x-axis, left edge to origin)

Source: https://oeis.org/A282577 (OEIS Foundation, CC BY-SA 4.0).
Credit: @trnorga

Entry A282577 (Robert Price, Feb 27 2017), offset 0: Decimal representation of the x-axis, from the
left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton
defined by Rule 553, based on the 5-celled von Neumann neighborhood. Initialized with a single black
(ON) cell at stage zero. Data: 1, 0, 1, 0, 5, 0, 21, 0, 85, 0, 341, 0, ...

Conjectures from Colin Barker, Feb 27 2017:
a(n) = (2^n - 1) / 3 for n>1 and even.
a(n) = 0 for n>1 and odd.
a(n) = 5*a(n-2) - 4*a(n-4) for n>4.
G.f.: (1 - 2*x^2)^2 / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)).

Formalization notes:
* Rule numbering: Wolfram's outer totalistic code on the 5-celled von Neumann neighborhood, as the
  entry's program (CAStep with kernel {{0,2,0},{2,1,2},{0,2,0}}) applies it: the new state of a cell
  is bit 2*s + c of the rule number, where c is its old state and s the number of its four neighbors
  (x +- 1, y) and (x, y +- 1) that are ON. So 553 = 1000101001_2 turns an OFF cell with no ON
  neighbor ON, which is why the background of the plane is not fixed.
* Initial condition: stage 0 has the origin ON and every other cell of Z x Z OFF; every stage applies
  the rule to the whole plane. The entry's program does the same on a finite zero-padded grid, and
  its trimmed window at stage n (radius n) is far from the boundary, so both agree on a(n) there.
* Reading convention: a(n) reads the cells (-n,0), ..., (0,0) of stage n as a binary number, the
  left edge most significant, as the entry's program does (Part[ca[[i]][[i]], Range[1,i]]).
* The statement is the conjunction of the four conjectures of the site's problem, in the entry's
  order. The recurrence is stated in the integers; the closed form is stated in the rationals, where
  the division by 3 is exact.
* The generating function is A(x) = Sum_{n >= 0} a(n) x^n over the rationals, and the identity is
  stated as A = N * D⁻¹, where D = (1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x) has constant term 1.
* The definition gives a(0..12) = 1, 0, 1, 0, 5, 0, 21, 0, 85, 0, 341, 0, 1365, the entry's terms.
-/

namespace OMA.S_oeis_a282577

open PowerSeries

/-- Rule 553: the new state of a cell from its own state `c` and its number `s` of ON von Neumann
neighbors (Wolfram's outer totalistic code: bit `2*s + c` of the rule number). -/
def rule (c : Bool) (s : ℕ) : Bool := (553 : ℕ).testBit (2 * s + cond c 1 0)

/-- The four von Neumann neighbors of a cell. -/
def nbrs (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

/-- The automaton on `ℤ × ℤ`, started from the single ON cell at the origin. -/
def state : ℕ → ℤ × ℤ → Bool
  | 0, p => decide (p = (0, 0))
  | t + 1, p => rule (state t p) ((nbrs p).countP (fun q => state t q))

/-- A282577(n): the cells `(-n,0), ..., (0,0)` of stage `n`, left edge first, read as a binary
number. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if state n ((k : ℤ) - n, 0) then 2 ^ (n - k) else 0

/-- The generating function `Sum_{n >= 0} a(n) x^n`. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

/-- Barker's conjectures for A282577. -/
theorem main :
    (∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = (2 ^ n - 1) / 3) ∧
    (∀ n : ℕ, 1 < n → Odd n → a n = 0) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) ∧
    A = (1 - 2 * X ^ 2) ^ 2 *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X))⁻¹ := by
  sorry

end OMA.S_oeis_a282577
