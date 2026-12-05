import Mathlib

/-!
# Deterministic short-interval prime parity

Source: https://mathoverflow.net/questions/289113
Credit: @romechenko

The explicit bound is Theorem 2 of Andrew Lelechenko's paper
(https://arxiv.org/abs/1305.1639), improving the interval theorem of
Tao, Croot and Helfgott (https://arxiv.org/abs/1009.3956).
For example, any `c < 1/30` allows a symmetric saving in the two
exponents. This is the short-interval part of the question. The
prefix-parity question about a subpolynomial running time is separate.

The model below is a deterministic arithmetic word RAM with O(log X)
bits per word. It has direct register operands and indirect memory reads
and writes. One instruction takes one step.
-/

namespace OMA.S_mo_289113

inductive Op
  | add | sub | mul | div | rem
  deriving Inhabited

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .rem => (· % ·)

inductive Instr
  | const (dst value : ℕ)
  | calc (op : Op) (dst lhs rhs : ℕ)
  | read (dst addressReg : ℕ)
  | write (addressReg src : ℕ)
  | jump (target : ℕ)
  | jumpZero (src target : ℕ)
  | halt

structure MachineState where
  pc : ℕ
  mem : ℕ → ℕ
  halted : Bool

def step (code : Array Instr) (modulus : ℕ) (s : MachineState) : MachineState :=
  let put := fun dst value =>
    { s with pc := s.pc + 1, mem := Function.update s.mem dst (value % modulus) }
  if s.halted then s else
    match code[s.pc]? with
    | some (.const dst value) => put dst value
    | some (.calc op dst lhs rhs) => put dst (op.eval (s.mem lhs) (s.mem rhs))
    | some (.read dst addressReg) => put dst (s.mem (s.mem addressReg))
    | some (.write addressReg src) => put (s.mem addressReg) (s.mem src)
    | some (.jump target) => { s with pc := target }
    | some (.jumpZero src target) =>
        { s with pc := if s.mem src = 0 then target else s.pc + 1 }
    | some .halt => { s with halted := true }
    | none => s

def input (X a b : ℕ) : MachineState where
  pc := 0
  mem := fun i => if i = 0 then X else if i = 1 then a else if i = 2 then b else 0
  halted := false

def primeParity (a b : ℕ) : ℕ :=
  ((Finset.Icc a b).filter Nat.Prime).card % 2

theorem main :
    ∀ c ε : ℝ, 0 < c → c ≤ 1 / 2 → 0 < ε →
      ∃ (code : Array Instr) (wordFactor : ℕ) (C : ℝ),
        0 < wordFactor ∧ 0 < C ∧
        ∀ X a b : ℕ, 2 ≤ X → X ≤ a → a ≤ b → b ≤ 2 * X →
          ((b - a : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 + c) →
          let modulus := 2 ^ (wordFactor * (Nat.log2 (2 * X + 1) + 1))
          let time := ⌈C * (X : ℝ) ^ (max c (7 / 15) + ε)⌉₊
          let output := (step code modulus)^[time] (input X a b)
          output.halted = true ∧ output.mem 0 = primeParity a b := by
  sorry

end OMA.S_mo_289113
