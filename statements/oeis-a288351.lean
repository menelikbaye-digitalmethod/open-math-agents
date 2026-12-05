import Mathlib

/-!
# OEIS A288351

OEIS name: Number of strings of n digits from 1...9 such that no formula using the single digits in
the given order exists that evaluates to 0.

Conjecture (catalogue text): It is conjectured that a(n)=0 for n>=8. The conjecture is true, as
shown in the corresponding comment in A288350.

The rules for the formulas are those of A288350: The formula may use any combination of the four
binary operators +, -, *, /, the unary minus and parentheses. All digits have to be used exactly
once and in the given order. Concatenation of the digits is not allowed. 0/0 in the evaluation of
expressions makes the result invalid.

Reading. A formula is a tree (`Formula`) whose leaves are single digits and whose inner nodes are
the unary minus or one of the four binary operations; the tree shape plays the role of the
parentheses. `Formula.digits` lists the digits of the leaves from left to right, so a formula uses
the digit string `s` exactly once each and in the given order when `f.digits = s`; there is no
concatenation. `Formula.eval` evaluates in the rationals and returns `none` as soon as a division
by zero occurs anywhere in the formula (so 0/0, and any other division by zero, makes the result
invalid). A digit string is counted in `a n` when no formula on it has value 0. Strings of length
`n` with digits 1, ..., 9 are encoded as maps `Fin n → Fin 9` (digit = value + 1).

The statement `main` is the conjecture: `a n = 0` for every `n ≥ 8`.

Note on the data: with this reading the first values are 9, 72, 455, 1500, 1014, 89, 1 (computed by
exhaustive search), and the only 7-digit string with no formula of value 0 is 8985898, as in
A288350. The entry lists 181 for the sixth term; the other listed terms agree.
-/

namespace OMA.S_oeis_a288351

/-- Formulas built from single digits with the unary minus and the binary operations
`+`, `-`, `*`, `/`; the tree structure gives the parenthesization. -/
inductive Formula : Type
  | digit (d : ℕ)
  | neg (f : Formula)
  | add (f g : Formula)
  | sub (f g : Formula)
  | mul (f g : Formula)
  | div (f g : Formula)

/-- The digits used by a formula, read from left to right. -/
def Formula.digits : Formula → List ℕ
  | .digit d => [d]
  | .neg f => f.digits
  | .add f g => f.digits ++ g.digits
  | .sub f g => f.digits ++ g.digits
  | .mul f g => f.digits ++ g.digits
  | .div f g => f.digits ++ g.digits

/-- The value of a formula in `ℚ`, or `none` if a division by zero occurs anywhere in it. -/
def Formula.eval : Formula → Option ℚ
  | .digit d => some (d : ℚ)
  | .neg f =>
    match f.eval with
    | some x => some (-x)
    | none => none
  | .add f g =>
    match f.eval, g.eval with
    | some x, some y => some (x + y)
    | _, _ => none
  | .sub f g =>
    match f.eval, g.eval with
    | some x, some y => some (x - y)
    | _, _ => none
  | .mul f g =>
    match f.eval, g.eval with
    | some x, some y => some (x * y)
    | _, _ => none
  | .div f g =>
    match f.eval, g.eval with
    | some x, some y => if y = 0 then none else some (x / y)
    | _, _ => none

/-- The digit string `s` admits a formula, using its digits once each in the given order,
that evaluates to `0`. -/
def RepresentsZero (s : List ℕ) : Prop :=
  ∃ f : Formula, f.digits = s ∧ f.eval = some 0

/-- `a n`: the number of strings of `n` digits from 1 to 9 (a map `s : Fin n → Fin 9` stands for
the string with digits `s i + 1`) for which no formula evaluates to `0`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun s : Fin n → Fin 9 => ¬ RepresentsZero (List.ofFn (fun i => (s i : ℕ) + 1)))).card

/-- The conjecture of OEIS A288351: `a n = 0` for all `n ≥ 8`. -/
theorem main : ∀ n ≥ 8, a n = 0 := by sorry

end OMA.S_oeis_a288351
