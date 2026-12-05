import OMAStatements.S_oeis_a289115
import Mathlib

-- Problem: A289115: a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - 2*a(n-4) + a(n-5) for n >= 10, a(0..9) given.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The conjecture of A289115 is the length conjecture stated in A289112 (same mapping, same
starting word, same recurrence). Everything below is reused, unchanged up to renaming, from the
merged proof proofs/oeis-a289112.lean on main. -/

/-!
One pass of the mapping is a transducer with one pending letter (`tick`). The table `info` is a
finite automaton whose states record the pending letters of four successive passes and the
accumulated balance |out4| - 2 |out3| + |out2| - |out1| + |input|. Its edge identities, terminal
values and closure under one pass (through `partners`) are finite claims checked in the kernel.
Induction on a word then gives L4 - 2 L3 + L2 - L1 + L0 = 1 for the lengths of four successive
passes over every word accepted by the table, in particular over each iterate from `word 5` on.
Two consecutive instances give the order-5 recurrence of a.
-/

namespace OeisA289115Proof

open OMA.S_oeis_a289115

abbrev Buffer := Option Bool

def tick : Buffer → Bool → Buffer × List Bool
  | none, b => (some b, [])
  | some false, false => (none, [false, false, true, false])
  | some false, true => (none, [false, true, true])
  | some true, false => (none, [false, false, true])
  | some true, true => (some true, [true])

def advance (p : Buffer) : List Bool → Buffer
  | [] => p
  | b :: w => advance (tick p b).1 w

def emit (p : Buffer) : List Bool → List Bool
  | [] => []
  | b :: w => (tick p b).2 ++ emit (tick p b).1 w

def pass (p : Buffer) : List Bool → List Bool
  | [] => p.toList
  | b :: w => (tick p b).2 ++ pass (tick p b).1 w

theorem pass_append (p : Buffer) (u v : List Bool) :
    pass p (u ++ v) = emit p u ++ pass (advance p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, pass, emit, advance, ih, List.append_assoc]

theorem pass_rule (w : List Bool) :
    pass none w = step w ∧ ∀ b, pass (some b) w = step (b :: w) := by
  induction w with
  | nil =>
    constructor
    · rfl
    · intro b; cases b <;> rfl
  | cons b w ih =>
    constructor
    · exact ih.2 b
    · intro c
      cases c <;> cases b <;> simp [pass, tick, step, ih.1, ih.2]

structure Vertex where
  b1 : Buffer
  b2 : Buffer
  b3 : Buffer
  b4 : Buffer
  bal : ℤ
  onZero : Option (Fin 47)
  onOne : Option (Fin 47)

abbrev State := Fin 47

def info : State → Vertex :=
  ![
    ⟨none, none, none, none, 0, some 1, none⟩,
    ⟨some false, none, none, none, 1, some 2, none⟩,
    ⟨none, none, some true, some false, 0, none, some 3⟩,
    ⟨some true, none, some true, some false, 1, some 4, none⟩,
    ⟨none, some true, some false, some true, 1, some 5, none⟩,
    ⟨some false, some true, some false, some true, 2, some 6, none⟩,
    ⟨none, some false, some true, some true, 0, none, some 7⟩,
    ⟨some true, some false, some true, some true, 1, some 8, none⟩,
    ⟨none, none, some true, none, 2, some 9, none⟩,
    ⟨some false, none, some true, none, 3, none, some 10⟩,
    ⟨none, some true, some true, some true, 1, some 11, none⟩,
    ⟨some false, some true, some true, some true, 2, some 12, none⟩,
    ⟨none, some false, some true, some true, 0, some 13, none⟩,
    ⟨some false, some false, some true, some true, 1, none, some 14⟩,
    ⟨none, some true, none, some true, -1, some 15, none⟩,
    ⟨some false, some true, none, some true, 0, none, some 16⟩,
    ⟨none, some true, some true, none, 1, none, some 17⟩,
    ⟨some true, some true, some true, none, 2, some 18, none⟩,
    ⟨none, none, some true, some true, 0, some 19, none⟩,
    ⟨some false, none, some true, some true, 1, none, some 20⟩,
    ⟨none, some true, some true, some true, 0, some 21, none⟩,
    ⟨some false, some true, some true, some true, 1, some 22, none⟩,
    ⟨none, some false, some true, some true, -1, none, some 23⟩,
    ⟨some true, some false, some true, some true, 0, none, some 24⟩,
    ⟨some true, none, some true, some true, 1, some 25, none⟩,
    ⟨none, some true, some false, some true, 0, none, some 26⟩,
    ⟨some true, some true, some false, some true, 1, none, some 27⟩,
    ⟨some true, some true, none, some true, 0, some 28, none⟩,
    ⟨none, none, some true, some true, 1, some 29, none⟩,
    ⟨some false, none, some true, some true, 2, none, some 30⟩,
    ⟨none, some true, some true, some true, 1, some 32, some 31⟩,
    ⟨some true, some true, some true, some true, 2, some 33, some 31⟩,
    ⟨some false, some true, some true, some true, 2, some 35, some 30⟩,
    ⟨none, none, some true, some true, 1, some 34, some 37⟩,
    ⟨some false, none, some true, some true, 2, none, some 30⟩,
    ⟨none, some false, some true, some true, 0, some 45, some 36⟩,
    ⟨some true, some false, some true, some true, 1, some 42, some 37⟩,
    ⟨some true, none, some true, some true, 2, some 38, some 31⟩,
    ⟨none, some true, some false, some true, 1, some 39, none⟩,
    ⟨some false, some true, some false, some true, 2, none, some 40⟩,
    ⟨none, some true, some true, some true, 1, some 41, none⟩,
    ⟨some false, some true, some true, some true, 2, none, some 30⟩,
    ⟨none, none, some true, none, 2, none, some 43⟩,
    ⟨some true, none, some true, none, 3, none, some 44⟩,
    ⟨some true, some true, some true, none, 3, some 33, none⟩,
    ⟨some false, some false, some true, some true, 1, none, some 46⟩,
    ⟨none, some true, none, some true, -1, none, some 27⟩]

def partners : State → List State :=
  ![[0], [0], [4], [4], [7], [7], [11], [11], [14], [14], [17], [17], [21], [21], [24], [24],
    [27], [27], [30], [30], [31], [31], [32], [32], [30], [36], [36], [37], [40], [40], [31],
    [31], [31], [30], [30], [32], [32], [30], [36], [36], [44], [44], [46], [46], [27], [32],
    [37]]

def terminalList : List State := [31]

def edge (q : State) (b : Bool) : Option State :=
  if b then (info q).onOne else (info q).onZero

def walk (s : Option State) (w : List Bool) : Option State :=
  w.foldl (fun t b => t.bind (fun q => edge q b)) s

theorem gone (w : List Bool) : walk none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem walk_append (s : Option State) (u v : List Bool) :
    walk s (u ++ v) = walk (walk s u) v := by simp only [walk, List.foldl_append]

def terminal (q : State) : Bool := decide (q ∈ terminalList)

def accepting : Option State → Bool
  | none => false
  | some q => terminal q

def o1 (q : State) (b : Bool) : List Bool := (tick (info q).b1 b).2
def o2 (q : State) (b : Bool) : List Bool := emit (info q).b2 (o1 q b)
def o3 (q : State) (b : Bool) : List Bool := emit (info q).b3 (o2 q b)
def o4 (q : State) (b : Bool) : List Bool := emit (info q).b4 (o3 q b)

theorem edgeCheck : ∀ (q : State) (b : Bool) (t : State), edge q b = some t →
    (tick (info q).b1 b).1 = (info t).b1 ∧
    advance (info q).b2 (o1 q b) = (info t).b2 ∧
    advance (info q).b3 (o2 q b) = (info t).b3 ∧
    advance (info q).b4 (o3 q b) = (info t).b4 ∧
    (info t).bal = (info q).bal + (o4 q b).length - 2 * (o3 q b).length + (o2 q b).length -
      (o1 q b).length + 1 := by
  decide +kernel

theorem pairCheck : ∀ (q r : State) (b : Bool), r ∈ partners q → ∀ t : State, edge q b = some t →
    ∃ u : State, walk (some r) (o1 q b) = some u ∧ u ∈ partners t := by
  decide +kernel

theorem finalPair : ∀ (q r : State), r ∈ partners q → terminal q = true →
    accepting (walk (some r) (info q).b1.toList) = true := by
  decide +kernel

theorem finalCount : ∀ (q : State), terminal q = true →
    ((pass (info q).b4 (pass (info q).b3 (pass (info q).b2 (pass (info q).b1 [])))).length : ℤ)
      - 2 * (pass (info q).b3 (pass (info q).b2 (pass (info q).b1 []))).length
      + (pass (info q).b2 (pass (info q).b1 [])).length
      - (pass (info q).b1 []).length + (([] : List Bool).length : ℤ) + (info q).bal = 1 := by
  decide +kernel

theorem preserved (w : List Bool) (q r : State) (hr : r ∈ partners q)
    (old : accepting (walk (some q) w) = true) :
    accepting (walk (some r) (pass (info q).b1 w)) = true := by
  induction w generalizing q r with
  | nil => exact finalPair q r hr old
  | cons b w ih =>
    change accepting (walk (edge q b) w) = true at old
    cases h : edge q b with
    | none => simp [h, gone, accepting] at old
    | some t =>
      rw [h] at old
      obtain ⟨u, hu, hut⟩ := pairCheck q r b hr t h
      have e1 := (edgeCheck q b t h).1
      have hp : pass (info q).b1 (b :: w) = o1 q b ++ pass (info t).b1 w := by
        show (tick (info q).b1 b).2 ++ pass (tick (info q).b1 b).1 w = _
        rw [e1]
        rfl
      rw [hp, walk_append, hu]
      exact ih t u hut old

theorem lengthBalance (w : List Bool) (q : State)
    (hw : accepting (walk (some q) w) = true) :
    ((pass (info q).b4 (pass (info q).b3 (pass (info q).b2 (pass (info q).b1 w)))).length : ℤ)
      - 2 * (pass (info q).b3 (pass (info q).b2 (pass (info q).b1 w))).length
      + (pass (info q).b2 (pass (info q).b1 w)).length
      - (pass (info q).b1 w).length + (w.length : ℤ) + (info q).bal = 1 := by
  induction w generalizing q with
  | nil => exact finalCount q hw
  | cons b w ih =>
    change accepting (walk (edge q b) w) = true at hw
    cases h : edge q b with
    | none => simp [h, gone, accepting] at hw
    | some t =>
      rw [h] at hw
      obtain ⟨e1, e2, e3, e4, e5⟩ := edgeCheck q b t h
      have hi := ih t hw
      have p1 : pass (info q).b1 (b :: w) = o1 q b ++ pass (info t).b1 w := by
        show (tick (info q).b1 b).2 ++ pass (tick (info q).b1 b).1 w = _
        rw [e1]
        rfl
      have p2 : pass (info q).b2 (pass (info q).b1 (b :: w)) =
          o2 q b ++ pass (info t).b2 (pass (info t).b1 w) := by
        rw [p1, pass_append, e2]
        rfl
      have p3 : pass (info q).b3 (pass (info q).b2 (pass (info q).b1 (b :: w))) =
          o3 q b ++ pass (info t).b3 (pass (info t).b2 (pass (info t).b1 w)) := by
        rw [p2, pass_append, e3]
        rfl
      have p4 :
          pass (info q).b4 (pass (info q).b3 (pass (info q).b2 (pass (info q).b1 (b :: w)))) =
          o4 q b ++
            pass (info t).b4 (pass (info t).b3 (pass (info t).b2 (pass (info t).b1 w))) := by
        rw [p3, pass_append, e4]
        rfl
      rw [p4, p3, p2, p1]
      simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

def good (w : List Bool) : Prop := accepting (walk (some 0) w) = true

theorem iterates (k : ℕ) : good (word (k + 5)) := by
  induction k with
  | zero => unfold good; decide +kernel
  | succ k ih =>
    change good (step (word (k + 5)))
    have h := preserved (word (k + 5)) 0 0 (by decide) ih
    have i1 : (info 0).b1 = none := rfl
    rw [i1, (pass_rule _).1] at h
    exact h

theorem rel (k : ℕ) :
    ((word (k + 9)).length : ℤ) - 2 * (word (k + 8)).length + (word (k + 7)).length
      - (word (k + 6)).length + (word (k + 5)).length = 1 := by
  have h := lengthBalance (word (k + 5)) 0 (iterates k)
  have i1 : (info 0).b1 = none := rfl
  have i2 : (info 0).b2 = none := rfl
  have i3 : (info 0).b3 = none := rfl
  have i4 : (info 0).b4 = none := rfl
  have i5 : (info 0).bal = 0 := rfl
  have h5 : pass none (word (k + 5)) = word (k + 6) := (pass_rule _).1
  have h6 : pass none (word (k + 6)) = word (k + 7) := (pass_rule _).1
  have h7 : pass none (word (k + 7)) = word (k + 8) := (pass_rule _).1
  have h8 : pass none (word (k + 8)) = word (k + 9) := (pass_rule _).1
  rw [i1, i2, i3, i4, i5, h5, h6, h7, h8] at h
  omega

theorem lengths (n : ℕ) : ((word n).length : ℤ) = a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel
    | 2, _ => decide +kernel
    | 3, _ => decide +kernel
    | 4, _ => decide +kernel
    | 5, _ => decide +kernel
    | 6, _ => decide +kernel
    | 7, _ => decide +kernel
    | 8, _ => decide +kernel
    | 9, _ => decide +kernel
    | m + 10, ih =>
      have r1 := rel m
      have r2 := rel (m + 1)
      rw [show m + 1 + 9 = m + 10 by omega, show m + 1 + 8 = m + 9 by omega,
        show m + 1 + 7 = m + 8 by omega, show m + 1 + 6 = m + 7 by omega,
        show m + 1 + 5 = m + 6 by omega] at r2
      have hrec : a (m + 10) = 3 * a (m + 9) - 3 * a (m + 8) +
          2 * a (m + 7) - 2 * a (m + 6) + a (m + 5) := rfl
      rw [hrec, ← ih (m + 9) (by omega), ← ih (m + 8) (by omega), ← ih (m + 7) (by omega),
        ← ih (m + 6) (by omega), ← ih (m + 5) (by omega)]
      omega

end OeisA289115Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289115.main := OeisA289115Proof.lengths
