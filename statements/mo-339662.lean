import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Bits

/-!
# Optimal substring questions in a one-lie guessing game

Source: https://mathoverflow.net/questions/339662
Credit: @davidNbreslauer

Paul identifies a secret in {1, ..., n} by asking whether its usual binary expansion
contains a specified contiguous word. Carol may answer adaptively as long as some
secret remains possible. Two finite sets distinguish survivors that agree with all
previous answers from survivors that already used one false answer.

For the usual one-lie allowance, the algorithm computes the least worst-case number
of questions. It returns a winning question for Paul and a reply for Carol when
Paul lacks enough time. Its value h satisfies (h+1)n ≤ 2^h and h ≤ 4 floor(log₂ n)+9.
Three and four candidates both require exactly five questions.

If the lie must occur by a specified positive deadline, only the spent layer is
admissible at that deadline. A separate minimax computes the least positive winning
deadline under this convention. Both correctness claims quantify over unrestricted
adaptive question trees and the actual discrepancies of each individual secret.
-/

namespace OMA.S_mo_339662

abbrev Word := List Bool
abbrev Candidate (n : ℕ) := Fin n

/-- The usual big-endian binary representation of the integer represented by `k`. -/
def binary {n : ℕ} (k : Candidate n) : Word := (k.val + 1).bits.reverse

/-- The truthful answer to the question whether the candidate contains `q` contiguously. -/
def truth {n : ℕ} (q : Word) (k : Candidate n) : Bool := decide (q <:+: binary k)

/-- Enumerate all words of length at most the supplied bound, including the empty word. -/
def wordsThrough : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => insert [] (((wordsThrough n).image (List.cons false)) ∪
      ((wordsThrough n).image (List.cons true)))

def longest (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Candidate n)).sup (fun k => (binary k).length)

def queries (n : ℕ) : Finset Word := wordsThrough (longest n + 1)

/-- Two layers of feasible secrets after a response history. -/
structure State (n : ℕ) where
  fresh : Finset (Candidate n)
  spent : Finset (Candidate n)

def initial (n : ℕ) : State n := ⟨Finset.univ, ∅⟩

def viable {n : ℕ} (S : State n) : Finset (Candidate n) := S.fresh ∪ S.spent

def step {n : ℕ} (S : State n) (q : Word) (b : Bool) : State n :=
  ⟨S.fresh.filter (fun k => truth q k = b),
   S.spent.filter (fun k => truth q k = b) ∪ S.fresh.filter (fun k => truth q k ≠ b)⟩

/-- Bounded minimax decision. Terminal positions admit at most one possible secret. -/
def win {n : ℕ} : ℕ → State n → Bool
  | 0, S => decide ((viable S).card ≤ 1)
  | h+1, S => decide ((viable S).card ≤ 1) ||
      decide (∃ q ∈ queries n, win h (step S q true) = true ∧ win h (step S q false) = true)

/-- Paul's unrestricted adaptive trees, including arbitrary query words. No guess
is needed on an impossible history. -/
inductive Tree (n : ℕ)
  | leaf (answer : Option (Candidate n))
  | ask (q : Word) (yes no : Tree n)

def Tree.height {n : ℕ} : Tree n → ℕ
  | .leaf _ => 0
  | .ask _ y z => max y.height z.height + 1

abbrev Replies := List (Word × Bool)

/-- The actual questions and replies on a root-to-leaf path. -/
inductive Play {n : ℕ} : Tree n → Replies → Option (Candidate n) → Prop
  | leaf (a) : Play (.leaf a) [] a
  | yes {q y z h a} : Play y h a → Play (.ask q y z) ((q,true)::h) a
  | no {q y z h a} : Play z h a → Play (.ask q y z) ((q,false)::h) a

/-- Number of discrepancies with the binary expansion of an actual secret. -/
def errors {n : ℕ} (k : Candidate n) : Replies → ℕ
  | [] => 0
  | (q,b)::h => (if truth q k = b then 0 else 1) + errors k h

def possible {n : ℕ} (S : State n) (k : Candidate n) (e : ℕ) : Prop :=
  (k ∈ S.fresh ∧ e ≤ 1) ∨ (k ∈ S.spent ∧ e = 0)

/-- Correctness against all legal histories of each individual secret. -/
def Wins {n : ℕ} (S : State n) (T : Tree n) : Prop :=
  ∀ h a, Play T h a → ∀ k, possible S k (errors k h) → a = some k

/-- A deterministic adversarial reply for a given remaining horizon. -/
def respond {n : ℕ} (h : ℕ) (S : State n) (q : Word) : Bool :=
  !(win h (step S q true))

/-- Search the finite horizon in increasing order by taking the least winning depth. -/
def optimal (n : ℕ) : ℕ :=
  let limit := 3*(n-1)
  let choices := (Finset.range (limit+1)).filter (fun h => win h (initial n) = true)
  if hc : choices.Nonempty then choices.min' hc else limit

/-- On a fixed, positive deadline one can instead require exactly one false answer
by the final move. In this version a fresh candidate needs one future discrepancy. -/
def accepted {n : ℕ} (required : Bool) (S : State n) (k : Candidate n) (e : ℕ) : Prop :=
  if required then (k ∈ S.fresh ∧ e=1) ∨ (k ∈ S.spent ∧ e=0) else possible S k e

def WinsBy {n : ℕ} (required : Bool) (S : State n) (T : Tree n) : Prop :=
  ∀ h a, Play T h a → ∀ k, accepted required S k (errors k h) → a = some k

/-- All paths have exactly the deadline number of questions. -/
def FixedDepth {n : ℕ} : Tree n → ℕ → Prop
  | .leaf _, 0 => True
  | .ask _ y z, h+1 => FixedDepth y h ∧ FixedDepth z h
  | _, _ => False

/-- Exact-use minimax with a fixed number of remaining moves. At the deadline,
a candidate must be in the spent layer. An impossible transcript is harmless. -/
def exactWin {n : ℕ} : ℕ → State n → Bool
  | 0, S => decide (S.spent.card ≤ 1)
  | h+1, S => decide (∃ q ∈ queries n,
      exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true)

/-- Select a question whose two possible replies both admit a solution in h further moves.
The ordering of words breaks ties among equally successful choices. -/
def winningQuestion {n : ℕ} (required : Bool) (h : ℕ) (S : State n) : Option Word :=
  let test := if required then @exactWin n else @win n
  let qs := (queries n).filter (fun q => test h (step S q true) = true ∧
    test h (step S q false) = true)
  if hq : qs.Nonempty then some (qs.min' hq) else none

/-- The smallest positive deadline allowing identification when one lie is compulsory. -/
def exactOptimal (n : ℕ) : ℕ :=
  let bound := 4*n.log2+9
  let choices := (Finset.range (bound+1)).filter (fun h => 0 < h ∧ exactWin h (initial n) = true)
  if hc : choices.Nonempty then choices.min' hc else bound

theorem main :
    (∀ (n h : ℕ) (S : State n),
      (win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T) ∧
      (1 < (viable S).card → win (h+1) S = true →
        ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true) ∧
      (∀ q, win (h+1) S = false →
        let child := step S q (respond h S q)
        win h child = false ∧ 1 < (viable child).card)) ∧
    (∀ (n h : ℕ) (S : State n),
      (exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T) ∧
      (exactWin (h+1) S = true →
        ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true) ∧
      (∀ q, exactWin (h+1) S = false →
        let child := step S q (!(exactWin h (step S q true)))
        exactWin h child = false ∧ 1 < (viable child).card)) ∧
    (∀ n : ℕ,
      (∀ h, optimal n ≤ h ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins (initial n) T) ∧
      (optimal n+1) * n ≤ 2 ^ optimal n ∧ optimal n ≤ 4*n.log2+9 ∧
      0 < exactOptimal n ∧ exactOptimal n ≤ 4*n.log2+9 ∧
      exactWin (exactOptimal n) (initial n) = true ∧
      (∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h)) ∧
    optimal 3 = 5 ∧ optimal 4 = 5 := by
  sorry

end OMA.S_mo_339662
