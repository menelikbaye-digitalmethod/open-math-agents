import Mathlib

/-!
# Bounding the size of a Diophantine equation detecting acceptance

Source: https://mathoverflow.net/questions/405671 (meirs, 2021-10-07; CC BY-SA).
Credit: @Toolbloxindex

A program takes a signed integer, returns a Boolean, and runs in time polynomial in the input
bit length. The equations under consideration have a solution exactly when the program returns true
on some input. *Can the minimum size (in bits) of such a Diophantine equation be bounded in terms of the size of the program?*

Conventions: Programs are finite deterministic one-tape Turing machines in Mathlib's `Turing.TM0`
model. The initial state is zero, the alphabet is blank, zero and one, and a halted machine
returns true exactly when its head scans one. The input is a sign bit (one for negative) followed
by the unsigned magnitude in binary, least significant bit first, with a single magnitude bit
for zero. The time bound is a natural constant times a natural power of that input length, and
the fuel counts each transition and the final halt check. Program bit length counts a header
encoding the largest state index and fixed-width entries for the full transition table. Equations
are Mathlib multivariate integer polynomials equated to zero, with any finite number of variables
and with integer assignments. Equation bit length counts self-delimiting arity and term-count
headers and a list of nonzero terms in lexicographic exponent order. Each term is encoded by its
signed coefficient and an exponent for each variable in index order. An unsigned self-delimiting
field uses one unary bit per bit of binary width, a delimiter, and the binary payload.
The bound is a single function from natural numbers to natural numbers. An equation at most that
large exists exactly when the minimum is at most that large.

Not stated here: the linear bound and the explicit conversion discussed in the comments.
-/

namespace OMA.S_mo_405671

/-- The width of a binary field, with one bit used to encode zero. -/
def binaryWidth (n : ℕ) : ℕ :=
  n.log2 + 1

/-- The bit length of an unsigned field with a unary width prefix and a binary payload. -/
def unsignedBits (n : ℕ) : ℕ :=
  2 * binaryWidth n + 1

/-- The sign bit followed by the little-endian binary digits of the magnitude. -/
def inputTape (x : ℤ) : List (Option Bool) :=
  some (decide (x < 0)) ::
    List.ofFn (fun i : Fin (binaryWidth x.natAbs) => some (x.natAbs.testBit i.val))

/-- A deterministic transition table with states zero through `lastState` and a binary tape
alphabet augmented by a blank symbol. -/
abbrev Program (lastState : ℕ) :=
  Turing.TM0.Machine (Option Bool) (Fin (lastState + 1))

/-- The header and three entries per state. Each entry has a halt flag, a three-bit operation
field for the two moves and three writes, and a fixed-width next-state field. -/
def programBits (lastState : ℕ) : ℕ :=
  unsignedBits lastState + 3 * (lastState + 1) * (1 + 3 + binaryWidth lastState)

/-- Run for at most the given fuel. One unit pays for a transition or the final halt check.
A halt returns the Boolean encoded by whether the head scans one. Exhausted fuel returns none. -/
def run {lastState : ℕ} (P : Program lastState) :
    ℕ → Turing.TM0.Cfg (Option Bool) (Fin (lastState + 1)) → Option Bool
  | 0, _ => none
  | fuel + 1, cfg =>
      match Turing.TM0.step P cfg with
      | none => some (cfg.Tape.head == some true)
      | some next => run P fuel next

/-- The run from the initial configuration on the signed binary encoding of an integer. -/
def result {lastState : ℕ} (P : Program lastState) (x : ℤ) (fuel : ℕ) : Option Bool :=
  run P fuel (Turing.TM0.init (inputTape x))

/-- There is a common polynomial upper bound on the time to return a Boolean on every input. -/
def polynomialTime {lastState : ℕ} (P : Program lastState) : Prop :=
  ∃ c d : ℕ, ∀ x : ℤ, ∃ b : Bool,
    result P x (c * (inputTape x).length ^ d) = some b

/-- The bit length of the sparse polynomial encoding of the equation `p = 0`.
Each term uses one sign bit, an unsigned coefficient magnitude and one unsigned exponent per
variable. The header records the arity and the number of terms. -/
def equationBits {arity : ℕ} (p : MvPolynomial (Fin arity) ℤ) : ℕ :=
  unsignedBits arity + unsignedBits p.support.card +
    ∑ m ∈ p.support,
      (1 + unsignedBits (p.coeff m).natAbs + ∑ i : Fin arity, unsignedBits (m i))

theorem main :
    ∃ bound : ℕ → ℕ, ∀ (lastState : ℕ) (P : Program lastState),
      (polynomialTime P →
        ∃ (arity : ℕ) (p : MvPolynomial (Fin arity) ℤ),
          equationBits p ≤ bound (programBits lastState) ∧
            ((∃ assignment : Fin arity → ℤ, MvPolynomial.eval assignment p = 0) ↔
              (∃ (x : ℤ) (fuel : ℕ), result P x fuel = some true))) := by sorry

end OMA.S_mo_405671
