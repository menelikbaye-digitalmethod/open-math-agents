import Mathlib

/-!
# 3SUM Conjecture

Source: https://en.wikipedia.org/wiki/3SUM
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

No algorithm decides, for a given set of $n$ integers, whether three distinct elements
sum to zero in time $O(n^{2 - \varepsilon})$ for any fixed $\varepsilon > 0$ in the
word-RAM model with $O(\log n)$-bit words.

Conventions:
- We formalize a standard unit-cost word-RAM machine with word size `w` bits (values in
  `{0, ..., 2^w - 1}`), unbounded register file and random-access memory, supporting
  constant loading, indirect load/store, arithmetic (`+`, `-`, `*`, `/`, `%`), bitwise
  operations (`&&&`, `|||`, `^^^`, shifts), conditional/unconditional jumps, and `halt`.
- Signed integers `x : ℤ` with `|x| < 2^(w - 2)` are encoded in two's-complement style
  as `(x % (2^w : ℤ)).toNat`.
- On input `(n, arr)` where `arr : Fin n → ℤ` is injective and word-bounded, memory starts
  with `mem 0 = n` and `mem (i + 1) = encodeInt w (arr i)` (and `0` elsewhere).
- The machine accepts iff it halts with register `0` nonzero.
- The conjecture states that for every `ε > 0` no single word-RAM program decides 3SUM on
  all inputs of `O(log n)`-bit integers (every word-size factor `cWord ≥ 2`, with the
  constant `C` allowed to depend on `cWord`) in at most `C * n^(2 - ε)` steps. Fixing one
  `cWord` in the algorithm's favour would claim hardness already for integers of size about
  `n^2`, which is stronger than the conjecture.
-/

namespace OMA.S_wpc_3sum_conjecture

/-- Instructions of a unit-cost word-RAM machine. -/
inductive Instr where
  | loadConst (dst val : ℕ)
  | move (dst src : ℕ)
  | loadMem (dst addrReg : ℕ)
  | storeMem (addrReg valReg : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | mul (dst a b : ℕ)
  | div (dst a b : ℕ)
  | mod (dst a b : ℕ)
  | bitAnd (dst a b : ℕ)
  | bitOr (dst a b : ℕ)
  | bitXor (dst a b : ℕ)
  | shl (dst a b : ℕ)
  | shr (dst a b : ℕ)
  | jz (reg target : ℕ)
  | jlt (a b target : ℕ)
  | jmp (target : ℕ)
  | halt

/-- Configuration of a word-RAM machine. -/
structure State where
  pc : ℕ
  regs : ℕ → ℕ
  mem : ℕ → ℕ
  halted : Bool

/-- Truncate a natural number to a `w`-bit word. -/
def mask (w x : ℕ) : ℕ := x % (2 ^ w)

/-- Update a register with a `w`-bit word. -/
def setReg (w : ℕ) (regs : ℕ → ℕ) (r v : ℕ) : ℕ → ℕ :=
  Function.update regs r (mask w v)

/-- Update a memory cell with a `w`-bit word. -/
def setMem (w : ℕ) (mem : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  Function.update mem a (mask w v)

/-- Single execution step of a word-RAM program `prog` with word size `w`. -/
def step (w : ℕ) (prog : List Instr) (st : State) : State :=
  if st.halted then st
  else
    match prog[st.pc]? with
    | none => { st with halted := true }
    | some .halt => { st with halted := true }
    | some (.loadConst d v) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d v }
    | some (.move d s) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs s) }
    | some (.loadMem d a) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.mem (st.regs a)) }
    | some (.storeMem a v) =>
        { st with pc := st.pc + 1, mem := setMem w st.mem (st.regs a) (st.regs v) }
    | some (.add d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a + st.regs b) }
    | some (.sub d a b) =>
        { st with pc := st.pc + 1,
                  regs := setReg w st.regs d (st.regs a + 2 ^ w - st.regs b) }
    | some (.mul d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a * st.regs b) }
    | some (.div d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a / st.regs b) }
    | some (.mod d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a % st.regs b) }
    | some (.bitAnd d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a &&& st.regs b) }
    | some (.bitOr d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a ||| st.regs b) }
    | some (.bitXor d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a ^^^ st.regs b) }
    | some (.shl d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a <<< (st.regs b % w)) }
    | some (.shr d a b) =>
        { st with pc := st.pc + 1, regs := setReg w st.regs d (st.regs a >>> (st.regs b % w)) }
    | some (.jz r t) =>
        { st with pc := if st.regs r = 0 then t else st.pc + 1 }
    | some (.jlt a b t) =>
        { st with pc := if st.regs a < st.regs b then t else st.pc + 1 }
    | some (.jmp t) =>
        { st with pc := t }

/-- Encode a signed integer into a `w`-bit word. -/
def encodeInt (w : ℕ) (x : ℤ) : ℕ :=
  (x % ((2 ^ w : ℕ) : ℤ)).toNat

/-- Initial machine state for a 3SUM input array `arr : Fin n → ℤ`. -/
def initState (w n : ℕ) (arr : Fin n → ℤ) : State where
  pc := 0
  regs := fun _ => 0
  mem := fun i =>
    if i = 0 then mask w n
    else if h : i - 1 < n then encodeInt w (arr ⟨i - 1, h⟩)
    else 0
  halted := false

/-- The 3SUM predicate on an array of `n` integers: three distinct indices sum to zero. -/
def HasThreeSum (n : ℕ) (arr : Fin n → ℤ) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ arr i + arr j + arr k = 0

theorem main :
    ¬ ∃ (ε : ℝ) (prog : List Instr), 0 < ε ∧
        ∀ cWord : ℕ, 2 ≤ cWord → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (arr : Fin n → ℤ),
          3 ≤ n →
          Function.Injective arr →
          let w := cWord * (Nat.log2 n + 2)
          (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
          ∃ t : ℕ,
            (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
            let final := (step w prog)^[t] (initState w n arr)
            final.halted = true ∧
            ((final.regs 0 ≠ 0) ↔ HasThreeSum n arr) := by
  sorry

end OMA.S_wpc_3sum_conjecture
