import Mathlib

namespace OMA.S_opg_exponential_algorithms_for_knapsack

open scoped BigOperators

inductive WordOp where
  | add | sub | mul | div | rem | band | bor | bxor | shl | shr

def WordOp.eval (op : WordOp) (width x y : ℕ) : ℕ :=
  let modulus := 2 ^ width
  let z := match op with
    | .add => x + y
    | .sub => x + modulus - y
    | .mul => x * y
    | .div => x / y
    | .rem => x % y
    | .band => Nat.land x y
    | .bor => Nat.lor x y
    | .bxor => Nat.xor x y
    | .shl => if y < width then x <<< y else 0
    | .shr => if y < width then x >>> y else 0
  z % modulus

/-- A finite program with word operations and indirect memory accesses. -/
inductive Instruction where
  | literal (dst value : ℕ)
  | operate (op : WordOp) (dst lhs rhs : ℕ)
  | read (dst address : ℕ)
  | write (address src : ℕ)
  | jump (target : ℕ)
  | branchLt (lhs rhs target : ℕ)
  | halt (answer : Bool)

structure State where
  pc : ℕ
  registers : ℕ → ℕ
  memory : ℕ → ℕ
  answer : Option Bool

def step (program : List Instruction) (width : ℕ) (s : State) : State :=
  if s.answer.isSome then s
  else
    let next := { s with pc := s.pc + 1 }
    match program[s.pc]? with
    | none => { s with answer := some false }
    | some (.literal dst value) =>
        { next with registers := Function.update s.registers dst (value % (2 ^ width)) }
    | some (.operate op dst lhs rhs) =>
        let value := op.eval width (s.registers lhs) (s.registers rhs)
        { next with registers := Function.update s.registers dst value }
    | some (.read dst address) =>
        { next with registers := Function.update s.registers dst (s.memory (s.registers address)) }
    | some (.write address src) =>
        { next with memory := Function.update s.memory (s.registers address) (s.registers src) }
    | some (.jump target) => { s with pc := target }
    | some (.branchLt lhs rhs target) =>
        if s.registers lhs < s.registers rhs then { s with pc := target } else next
    | some (.halt answer) => { s with answer := some answer }

def integerWords (z : ℤ) : List ℕ :=
  [if z < 0 then 1 else 0, z.natAbs]

def initial (items : List ℤ) (target : ℤ) : State :=
  let words := [items.length] ++ integerWords target ++ items.flatMap integerWords
  ⟨0, fun _ => 0, fun address => words[address]?.getD 0, none⟩

def integerBits (z : ℤ) : ℕ := z.natAbs.log2 + 2

def inputBits (items : List ℤ) (target : ℤ) : ℕ :=
  1 + integerBits target + (items.map integerBits).sum

def wordWidth (items : List ℤ) (target : ℤ) : ℕ :=
  items.length + 4 + (items.map integerBits).foldl max (integerBits target)

theorem main :
    ∃ (program : List Instruction) (C K exponent : ℕ), 0 < C ∧ 0 < K ∧
      ∀ (items : List ℤ) (target : ℤ),
        ∃ (t : ℕ) (answer : Bool),
          t ≤ C * (inputBits items target) ^ exponent * 2 ^ ((items.length + 2) / 3) ∧
          ((step program (K * wordWidth items target))^[t] (initial items target)).answer =
            some answer ∧
          (answer = true ↔
            ∃ selected : Finset (Fin items.length), ∑ i ∈ selected, items.get i = target) := by
  sorry

end OMA.S_opg_exponential_algorithms_for_knapsack
