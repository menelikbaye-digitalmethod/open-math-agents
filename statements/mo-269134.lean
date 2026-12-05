import Mathlib

/-!
# MathOverflow 269134: an irreducible easily computable sequence of composite numbers

Source: https://mathoverflow.net/questions/269134
-- Credit: @max-otc

A sequence `(a_n)` of positive integers is *easily computable* if there is a constant `C` and an
algorithm which computes `a_n` from `n`, `a_1, ..., a_{n-1}` and a finite number of integer
constants in at most `C` steps, i.e. additions, subtractions, multiplications, divisions /
computations of remainders and making choices among finitely many cases.

An easily computable sequence `(a_n)` is *reducible* if there is an easily computable sequence
`(b_n)` such that `b_n ∣ a_n` for all `n`, and at most finitely many `b_n` are equal to `1` or
to `a_n`. It is *irreducible* otherwise.

Claim (first question; the asker guesses that the answer is yes): there exists an irreducible
easily computable sequence which contains only composite numbers.

The source also asks, if the answer is yes, whether such a sequence can grow at most
exponentially, and then at most polynomially. These conditional follow-up questions are not part
of `main`.

Conventions:
* Sequences are indexed by `n ≥ 1`. They are functions `ℕ → ℕ`, and the value at `0` is never
  used.
* An algorithm with a uniform bound `C` on its number of steps is modelled as a finite tree
  `Prog`. The depth of the tree bounds the number of steps, and the tree contains only finitely
  many integer constants. The same tree is used for every `n`.
* The registers hold integers. Initially the only register holds `n`. Each non-branching
  instruction appends one new register. Reading a register that does not exist gives `0`.
* An earlier term `a_i` may be read at any computed index `i` with `1 ≤ i < n`. Any other index
  gives `0`.
* Division and remainder are Lean's integer `/` and `%`, so `x / 0 = 0` and `x % 0 = x`.
* A choice among finitely many cases is built from binary branches on whether a register is
  positive.
* As in the definition in the source, the algorithm for `(b_n)` has access only to `n`, its own
  earlier terms `b_1, ..., b_{n-1}`, and its constants.
-/

namespace OMA.S_mo_269134

/-- The arithmetic operations available to an algorithm. -/
inductive Op
  | add
  | sub
  | mul
  | div
  | mod

/-- The result of applying an arithmetic operation to two integers. -/
def Op.apply : Op → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y

/-- A bounded-step algorithm, given as a finite tree of instructions. -/
inductive Prog
  /-- Output the content of register `i`. -/
  | ret (i : ℕ)
  /-- Append the integer constant `c` as a new register. -/
  | const (c : ℤ) (next : Prog)
  /-- Append the result of an operation on registers `i` and `j`. -/
  | op (o : Op) (i j : ℕ) (next : Prog)
  /-- Append the earlier term of the sequence whose index is in register `i`. -/
  | term (i : ℕ) (next : Prog)
  /-- Branch according to whether register `i` is positive. -/
  | ifPos (i : ℕ) (yes no : Prog)

/-- Run an algorithm, where `prev k` is the answer to a request for the term of index `k`,
and `r` is the list of registers. -/
def Prog.eval (prev : ℤ → ℤ) : Prog → List ℤ → ℤ
  | .ret i, r => r.getD i 0
  | .const c next, r => next.eval prev (r ++ [c])
  | .op o i j next, r => next.eval prev (r ++ [o.apply (r.getD i 0) (r.getD j 0)])
  | .term i next, r => next.eval prev (r ++ [prev (r.getD i 0)])
  | .ifPos i yes no, r => if 0 < r.getD i 0 then yes.eval prev r else no.eval prev r

/-- The terms available when computing the `n`-th term: those of index `k` with `1 ≤ k < n`. -/
def history (a : ℕ → ℕ) (n : ℕ) (k : ℤ) : ℤ :=
  if 1 ≤ k ∧ k < (n : ℤ) then (a k.toNat : ℤ) else 0

/-- A sequence `a_1, a_2, ...` of positive integers is easily computable if a single
bounded-step algorithm computes each `a_n` from `n` and the earlier terms. -/
def EasilyComputable (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n) ∧
    ∃ P : Prog, ∀ n, 1 ≤ n → P.eval (history a n) [(n : ℤ)] = (a n : ℤ)

/-- `a` is reducible if some easily computable `b` satisfies `b n ∣ a n` for all `n ≥ 1`,
with `b n = 1` or `b n = a n` for at most finitely many `n`. -/
def Reducible (a : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ, EasilyComputable b ∧ (∀ n, 1 ≤ n → b n ∣ a n) ∧
    {n : ℕ | 1 ≤ n ∧ (b n = 1 ∨ b n = a n)}.Finite

/-- There is an irreducible easily computable sequence containing only composite numbers. -/
theorem main :
    ∃ a : ℕ → ℕ, EasilyComputable a ∧ ¬ Reducible a ∧
      ∀ n, 1 ≤ n → 1 < a n ∧ ¬ (a n).Prime := by
  sorry

end OMA.S_mo_269134
