import Mathlib

/-!
# OEIS A265104, Conjectures 1-3: gap numbers of the Catalan numbers modulo 3

Source: https://oeis.org/A265104, https://oeis.org/A265100 and https://oeis.org/A005836
(OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @yhay81.

Entry A265104 (L. Edson Jeffery), offset 1: a(n) = A265100(n+1) - 6, n >= 1.
Data: 8, 26, 35, 80, 89, 107, 116, 242, 251, 269, 278, ...
Comments of the entry: In the following, let "gap" and "gap number" be as defined in A265100,
and let C(m) denote the m-th Catalan number (A000108).
Conjecture 1: The sequence contains all possible gap numbers.
Conjecture 2: For any gap G, the order |G| of G is the constant |G| = 6.
Conjecture 3: If g is a gap number, then 3*g + 2 is a gap number.

Entry A265100 (L. Edson Jeffery), offset 1: a(n) = 9*A005836(n) + 5, n >= 1. Its comments define: if m is an integer
such that the congruences C(m) =!= 0 (mod 3) and C(m-1) == 0 (mod 3) hold simultaneously, then
m is a "gap number"; a sequence {m, m+1, ..., m+j-1} of consecutive numbers is a "gap" (of order j)
if C(m+i) =!= 0 (mod 3) for all 0 <= i < j, m is a gap number and C(m+j) == 0 (mod 3).
Entry A005836, offset 1: Numbers whose base-3 representation contains no 2: 0, 1, 3, 4, 9, 10, 12, ...

Formalization notes:
* `catalan` is Mathlib's Catalan number C(m). A gap number needs C(m-1), so m >= 1.
* `A005836 n` is the (n-1)-th natural number (counting from 0) whose base-3 digits contain no 2,
  so A005836(1) = 0, A005836(2) = 1, A005836(3) = 3, as in the data. Then
  `A265100 n = 9 * A005836 n + 5` and `a n = A265100 (n + 1) - 6` (the subtraction is exact).
* Conjecture 1 is read as: every gap number is a term a(n) with n >= 1.
* Conjecture 2 is read as: for every gap number m, C(m+i) is not divisible by 3 for 0 <= i < 6 and
  C(m+6) is divisible by 3, i.e. the gap starting at m has order exactly 6.
* Conjecture 3 is stated as written.
* The entry's Conjecture 4 and its conjectured formula with A085296 are not part of this
  statement (the problem lists Conjectures 1-3).
-/

namespace OMA.S_oeis_a265104

/-- A005836(n): the n-th number (offset 1, starting with 0) with no digit 2 in base 3. -/
noncomputable def A005836 (n : ℕ) : ℕ := Nat.nth (fun x => 2 ∉ Nat.digits 3 x) (n - 1)

/-- A265100(n) = 9*A005836(n) + 5. -/
noncomputable def A265100 (n : ℕ) : ℕ := 9 * A005836 n + 5

/-- A265104(n) = A265100(n+1) - 6. -/
noncomputable def a (n : ℕ) : ℕ := A265100 (n + 1) - 6

/-- m is a gap number: C(m) is not divisible by 3 and C(m-1) is (m >= 1). -/
def IsGapNumber (m : ℕ) : Prop := 1 ≤ m ∧ ¬ 3 ∣ catalan m ∧ 3 ∣ catalan (m - 1)

/-- Conjectures 1, 2 and 3 of A265104. -/
theorem main :
    (∀ m : ℕ, IsGapNumber m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    (∀ m : ℕ, IsGapNumber m → (∀ i < 6, ¬ 3 ∣ catalan (m + i)) ∧ 3 ∣ catalan (m + 6)) ∧
    (∀ g : ℕ, IsGapNumber g → IsGapNumber (3 * g + 2)) := by
  sorry

end OMA.S_oeis_a265104
