import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
Combined proof for hypothesis H2 of reduction
BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.

Assembles sub-reduction R1 with proved hypotheses H1, H2, H3, and H4.
-/


/-
Split the 53 base-17 residual tables of write-0 H4 into four batches so each
batch can be proved nonhalting independently (FAR / bounded simulation).

Parent classification: @marcusbuffett `…H4.R1`.
-/
-- Credit: @pageman
namespace OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

open Turing Turing.BusyBeaver

def H1 : Prop :=
  let entry (z : ℕ) (r : Fin 4) (s : Fin 2) : Option (Option (Fin 4) × Stmt (Fin 2)) :=
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ z ∈ ([192926630, 394870650, 515740378, 1336417724, 1408830431, 1627390098,
       1689441169, 2446657396, 2452336858, 2460855813, 2460855983, 2930234279,
       3133858477] : List ℕ), ¬ Machine.IsHalting (entry z)

def H2 : Prop :=
  let entry (z : ℕ) (r : Fin 4) (s : Fin 2) : Option (Option (Fin 4) × Stmt (Fin 2)) :=
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ z ∈ ([3267241361, 3267325035, 3267408318, 3267408386, 3268076724, 3268179812,
       3268243766, 3325136085, 3330584823, 3330638645, 3475567181, 3475567351,
       3672067699] : List ℕ), ¬ Machine.IsHalting (entry z)

def H3 : Prop :=
  let entry (z : ℕ) (r : Fin 4) (s : Fin 2) : Option (Option (Fin 4) × Stmt (Fin 2)) :=
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ z ∈ ([3673413691, 3673413861, 4079576433, 4093775003, 4100731862, 4498257380,
       4684022874, 4953712200, 4972106404, 4972170205, 5435078199, 5439716071,
       5439804454] : List ℕ), ¬ Machine.IsHalting (entry z)

def H4 : Prop :=
  let entry (z : ℕ) (r : Fin 4) (s : Fin 2) : Option (Option (Fin 4) × Stmt (Fin 2)) :=
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ z ∈ ([5440806757, 5453953928, 5537278425, 5792616725, 6328050068, 6695802976,
       6734875946, 6734876082, 6734876116, 6745900956, 6746235074, 6775658997,
       6778655859, 6852444036] : List ℕ), ¬ Machine.IsHalting (entry z)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 z hz
  let L1 : List ℕ := [192926630, 394870650, 515740378, 1336417724, 1408830431, 1627390098,
    1689441169, 2446657396, 2452336858, 2460855813, 2460855983, 2930234279, 3133858477]
  let L2 : List ℕ := [3267241361, 3267325035, 3267408318, 3267408386, 3268076724, 3268179812,
    3268243766, 3325136085, 3330584823, 3330638645, 3475567181, 3475567351, 3672067699]
  let L3 : List ℕ := [3673413691, 3673413861, 4079576433, 4093775003, 4100731862, 4498257380,
    4684022874, 4953712200, 4972106404, 4972170205, 5435078199, 5439716071, 5439804454]
  let L4 : List ℕ := [5440806757, 5453953928, 5537278425, 5792616725, 6328050068, 6695802976,
    6734875946, 6734876082, 6734876116, 6745900956, 6746235074, 6775658997, 6778655859,
    6852444036]
  have hEq :
      ([192926630, 394870650, 515740378, 1336417724, 1408830431, 1627390098,
         1689441169, 2446657396, 2452336858, 2460855813, 2460855983, 2930234279,
         3133858477, 3267241361, 3267325035, 3267408318, 3267408386, 3268076724,
         3268179812, 3268243766, 3325136085, 3330584823, 3330638645, 3475567181,
         3475567351, 3672067699, 3673413691, 3673413861, 4079576433, 4093775003,
         4100731862, 4498257380, 4684022874, 4953712200, 4972106404, 4972170205,
         5435078199, 5439716071, 5439804454, 5440806757, 5453953928, 5537278425,
         5792616725, 6328050068, 6695802976, 6734875946, 6734876082, 6734876116,
         6745900956, 6746235074, 6775658997, 6778655859, 6852444036] : List ℕ) =
        L1 ++ L2 ++ L3 ++ L4 := rfl
  have hz' : z ∈ L1 ++ L2 ++ L3 ++ L4 := by
    rwa [← hEq]
  -- Association: `((L1 ++ L2) ++ L3) ++ L4`.
  rcases (List.mem_append.mp hz') with h123 | h4mem
  · rcases (List.mem_append.mp h123) with h12 | h3mem
    · rcases (List.mem_append.mp h12) with h1mem | h2mem
      · exact h1 z h1mem
      · exact h2 z h2mem
    · exact h3 z h3mem
  · exact h4 z h4mem

end OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1


/-
Nonhalting of each listed table by a FAR (finite automata reduction) certificate:
a DFA reads one side of the tape, an NFA closure on the other side shows that no
halting configuration is reachable from the blank tape. The certificates were found by
an exhaustive search over small DFAs and are checked here by the kernel.

The checker (Table, Position, CanStop, TapeDFA, Certificate, checkCertificate,
certificate_sound and helpers) is copied from the merged proof
proofs/BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean of this project
(@pageman, adapting the FAR checker of @ubuwaits and @hyprspacecoyote).
-/
-- Credit: @pageman, @ubuwaits, @hyprspacecoyote (FAR checker)

namespace OMA.BB4FarCommon

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move


def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31


def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩



theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl



def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩


def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command


theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]


-- ============================================================
-- FAR (Finite Automata Reduction) certificate verifier
-- ============================================================

inductive CanStop (tb : Table) : Position → Prop
  | missing {c} : tb.get c.state c.head = none → CanStop tb c
  | move {c m} : tb.get c.state c.head = some m → CanStop tb (c.move m) → CanStop tb c

theorem canStop_flip {tb : Table} {c : Position} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [Position.flip, Table.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get c.state c.head = some m.flip
      simp [Table.get_flip, h]
    · rwa [← flip_move]

theorem cannot_stop_run {M : Machine4} {tb : Table}
    (hm : Matches M tb) (c : Position) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get c.state c.head with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [multi_succ_front, step_move hm c m h, Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : Symbol) (xs : List Symbol) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List Symbol) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate) := Option (State × Fin cert.dfa.size)

def nodeId (cert : Certificate) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edgeRow (cert : Certificate) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def Certificate.edge (cert : Certificate) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

theorem edge_none (cert : Certificate) (a : Symbol) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId, hne]

def Certificate.onBlank (cert : Certificate) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (val : ℕ) : Certificate :=
  let extra := val / 2 % 16
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 32 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 32 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

def checkBlank (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (nodeId cert q) || cert.onBlank q
      else true

def checkAt (tb : Table) (cert : Certificate) (q : State) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  let pRow := cert.edgeRow p a
  match tb.get q a with
  | none => pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow := cert.edgeRow (some (m.state, l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow := cert.edgeRow s m.write
              (nodes cert).all fun t => !swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state, cert.dfa.next m.write l)))

def checkMachine (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

inductive Reads (cert : Certificate) : Node cert → ListBlank Symbol → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : Certificate} {p q : Node cert} {a : Symbol} {xs : ListBlank Symbol}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : Certificate} {p : Node cert} {xs : ListBlank Symbol} {a : Symbol}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, by simp [edge_none], .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem no_read_blank {cert : Certificate} (hb : checkBlank cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : Node cert} {t : ListBlank Symbol} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := allNodes hclosure p
      simp only [hp, if_true] at ht
      have hn := allNodes ht q
      have he0 : (cert.edgeRow p 0).testBit (nodeId cert q) = true := he
      simp [he0] at hn
      exact ih rfl hn
  exact fun hr => each hr rfl hstart

theorem reads_of_canStop {tb : Table} {cert : Certificate} (hchk : checkMachine tb cert = true)
    {c : Position} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    exact Reads.push (show cert.edge (some (c.state, cert.dfa.read c.ls)) c.head none = true from h) (.done _)
  | @move c m hh _ ih =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd, Certificate.edge] using h
      refine Reads.push hstep ?_
      simpa [Position.move, hd, TapeDFA.read_push, symHead_eq_headI, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [Position.move, hd, mk_push, symHead_eq_headI] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := allFin (allFin h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq : Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val = true := by
        simp [TapeDFA.read_pop]
      simp only [hbeq, if_true] at h'
      have h'' := allNodes h' s
      have he' : (cert.edgeRow (some (m.state, cert.dfa.read c.ls.tail)) c.ls.headI).testBit (nodeId cert s) = true := he
      simp only [he', if_true] at h''
      have h''' := allNodes h'' t
      have hf' : (cert.edgeRow s m.write).testBit (nodeId cert t) = true := hf
      simp [hf'] at h'''
      exact Reads.push h''' ht

def checkCertificate (tb : Table) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

theorem certificate_sound {tb : Table} {val : ℕ}
    (h : checkCertificate tb val = true) : ¬ CanStop tb startPos := by
  intro hs
  unfold checkCertificate at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply no_read_blank hb
  have blank : (ListBlank.mk ([] : List Symbol)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [Position.flip, startPos, TapeDFA.read, List.foldr_nil, blank] using
      (reads_of_canStop hm (canStop_flip hs))
  · simpa only [startPos, TapeDFA.read, List.foldr_nil, blank] using (reads_of_canStop hm hs)


def mv (z r s : ℕ) : Option Move :=
  if z / 17 ^ (2 * r + s) % 17 = 16 then none
  else some ⟨Fin.ofNat 4 (z / 17 ^ (2 * r + s) % 17 / 4),
    Fin.ofNat 2 (z / 17 ^ (2 * r + s) % 17 / 2), decide (z / 17 ^ (2 * r + s) % 17 % 2 = 0)⟩

def tbOf (z : ℕ) : Table :=
  ⟨mv z 0 0, mv z 0 1, mv z 1 0, mv z 1 1, mv z 2 0, mv z 2 1, mv z 3 0, mv z 3 1⟩

def entryOf (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

theorem get_tbOf (z : ℕ) (q : State) (a : Symbol) : (tbOf z).get q a = mv z q.val a.val := by
  fin_cases q <;> fin_cases a <;> rfl

theorem matches_tbOf (z : ℕ) : Matches (entryOf z) (tbOf z) := by
  intro q a m h
  rw [get_tbOf] at h
  unfold mv at h
  unfold entryOf Move.command
  by_cases hk : z / 17 ^ (2 * q.val + a.val) % 17 = 16
  · simp [hk] at h
  · simp only [hk, if_false, Option.some.injEq] at h ⊢
    subst h
    simp
end OMA.BB4FarCommon

namespace OMA.BB4FarB1

open Turing Turing.BusyBeaver
open OMA.BB4FarCommon

theorem nonhalt_of_cert (z v : ℕ) (h : checkCertificate (tbOf z) v = true) :
    ¬ (entryOf z).IsHalting := by
  intro hh
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  exact cannot_stop_run (matches_tbOf z) startPos (certificate_sound h) (k + 1) hk

theorem cert0 : checkCertificate (tbOf 192926630) 22925253537946277599698546427630048251549844898 = true := by decide +kernel

theorem cert1 : checkCertificate (tbOf 394870650) 169241061330642844097831491589819926591938434911455703199782504276684730634331902834566379442526164164 = true := by decide +kernel

theorem cert2 : checkCertificate (tbOf 515740378) 274055744047704776410971997714469678247690206935746917202959971698474688800576362478529295353633777573 = true := by decide +kernel

theorem cert3 : checkCertificate (tbOf 1336417724) 265751026452044276166602415778491193089281909885187164068933757170738837318497420092549764309637605285 = true := by decide +kernel

theorem cert4 : checkCertificate (tbOf 1408830431) 241563079273537770287932958213530655028630354742917182953448563258685873933604237710258905173768425625088709446213866076548443345365114992217434444926813439562102869045030 = true := by decide +kernel

theorem cert5 : checkCertificate (tbOf 1627390098) 291962732323023105016161448155859307603112226308791559182205673817679543385067670516841524379085700 = true := by decide +kernel

theorem cert6 : checkCertificate (tbOf 1689441169) 266529538259592713261084123339689282262670312031212436093176308139508280139940854537552190859284420644 = true := by decide +kernel

theorem cert7 : checkCertificate (tbOf 2446657396) 2108619710240942702854620989769378371493332699280136643416557431851649308117252986145175367680339652 = true := by decide +kernel

theorem cert8 : checkCertificate (tbOf 2452336858) 2108619710240942702854620989772628414078086633454879002907031792481733166579700258732935756126432964 = true := by decide +kernel

theorem cert9 : checkCertificate (tbOf 2460855813) 25690556491317449418341342858051310647612278178 = true := by decide +kernel

theorem cert10 : checkCertificate (tbOf 2460855983) 2108619710240942702854832306403898621896351482245503451496233976121316639492875668088214478861184708 = true := by decide +kernel

theorem cert11 : checkCertificate (tbOf 2930234279) 3887181297622863362303984241384831197859476471368066140163586366524902017664164223400343048011083749639867543292348567406640941256640845152432416208779169913885693521674022 = true := by decide +kernel

theorem cert12 : checkCertificate (tbOf 3133858477) 465066216835937661938260974420118238929494864333171955331588820126930513860957300690797535541515270725 = true := by decide +kernel

end OMA.BB4FarB1


theorem h1_proved : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert0
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert1
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert2
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert3
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert4
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert5
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert6
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert7
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert8
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert9
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert10
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert11
  · exact OMA.BB4FarB1.nonhalt_of_cert _ _ OMA.BB4FarB1.cert12


/-
Nonhalting of each listed table by a FAR (finite automata reduction) certificate:
a DFA reads one side of the tape, an NFA closure on the other side shows that no
halting configuration is reachable from the blank tape. The certificates were found by
an exhaustive search over small DFAs and are checked here by the kernel.

The checker (Table, Position, CanStop, TapeDFA, Certificate, checkCertificate,
certificate_sound and helpers) is copied from the merged proof
proofs/BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean of this project
(@pageman, adapting the FAR checker of @ubuwaits and @hyprspacecoyote).
-/
-- Credit: @pageman, @ubuwaits, @hyprspacecoyote (FAR checker)

namespace OMA.BB4FarB2

open Turing Turing.BusyBeaver
open OMA.BB4FarCommon

theorem nonhalt_of_cert (z v : ℕ) (h : checkCertificate (tbOf z) v = true) :
    ¬ (entryOf z).IsHalting := by
  intro hh
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  exact cannot_stop_run (matches_tbOf z) startPos (certificate_sound h) (k + 1) hk

theorem cert0 : checkCertificate (tbOf 3267241361) 2108619733444055736040516974455955545361557547850711074147200127984256281026626218759683525346268356 = true := by decide +kernel

theorem cert1 : checkCertificate (tbOf 3267325035) 268897676423098020835752910709862756525011056959003128318165659576948934283754155627785639305082059333 = true := by decide +kernel

theorem cert2 : checkCertificate (tbOf 3267408318) 268897676423098020835752910817277330914779316246829700504291708656512897315263140810134224468999682629 = true := by decide +kernel

theorem cert3 : checkCertificate (tbOf 3267408386) 268897676423098020835752910830301249840124854773556135300744547796085902187742673734700779388487559749 = true := by decide +kernel

theorem cert4 : checkCertificate (tbOf 3268076724) 268897676423098020835752910830301249840124854727006583246943173723451120789069063540535865114826336837 = true := by decide +kernel

theorem cert5 : checkCertificate (tbOf 3268179812) 2108619733444055736040626940042907433620073815289424947370696049047182806073723338637167832349217988 = true := by decide +kernel

theorem cert6 : checkCertificate (tbOf 3268243766) 2108619733444055736040517028019115064901420614545944225989845504011443736604979863938638915494417604 = true := by decide +kernel

theorem cert7 : checkCertificate (tbOf 3325136085) 265750970984999482815610430483466287825253209414949977460405333147096644468692756544807131083335374884 = true := by decide +kernel

theorem cert8 : checkCertificate (tbOf 3330584823) 265750982861125756828414396982106008458777873180850958754718975889452488361516235511033550102486673444 = true := by decide +kernel

theorem cert9 : checkCertificate (tbOf 3330638645) 265750982861125756828414396982106008458777873183757464598898590493719165215735818536021787106150017060 = true := by decide +kernel

theorem cert10 : checkCertificate (tbOf 3475567181) 8305731417490991822198750988250692466801143723125570014684467186718712480143613388964821325217687653 = true := by decide +kernel

theorem cert11 : checkCertificate (tbOf 3475567351) 8305731417490991822198750988250692466801143723125570014684467186718713077082177825095652088836417637 = true := by decide +kernel

theorem cert12 : checkCertificate (tbOf 3672067699) 1464356230722953767981497128708739072386530805154 = true := by decide +kernel

end OMA.BB4FarB2


theorem h2_proved : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert0
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert1
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert2
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert3
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert4
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert5
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert6
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert7
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert8
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert9
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert10
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert11
  · exact OMA.BB4FarB2.nonhalt_of_cert _ _ OMA.BB4FarB2.cert12


/-
Nonhalting of each listed table by a FAR (finite automata reduction) certificate:
a DFA reads one side of the tape, an NFA closure on the other side shows that no
halting configuration is reachable from the blank tape. The certificates were found by
an exhaustive search over small DFAs and are checked here by the kernel.

The checker (Table, Position, CanStop, TapeDFA, Certificate, checkCertificate,
certificate_sound and helpers) is copied from the merged proof
proofs/BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean of this project
(@pageman, adapting the FAR checker of @ubuwaits and @hyprspacecoyote).
-/
-- Credit: @pageman, @ubuwaits, @hyprspacecoyote (FAR checker)

namespace OMA.BB4FarB3

open Turing Turing.BusyBeaver
open OMA.BB4FarCommon

theorem nonhalt_of_cert (z v : ℕ) (h : checkCertificate (tbOf z) v = true) :
    ¬ (entryOf z).IsHalting := by
  intro hh
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  exact cannot_stop_run (matches_tbOf z) startPos (certificate_sound h) (k + 1) hk

theorem cert0 : checkCertificate (tbOf 3673413691) 25696131656432430395413549300015874831639119138 = true := by decide +kernel

theorem cert1 : checkCertificate (tbOf 3673413861) 25696131656432430395413539855282838723604514082 = true := by decide +kernel

theorem cert2 : checkCertificate (tbOf 4079576433) 61847696221575429410295888569120643854407946574120795219496089964728619452921077268574564204384700432377775789552897002435665529646469769162777131212681466899557500409846822 = true := by decide +kernel

theorem cert3 : checkCertificate (tbOf 4093775003) 61847696221575429410295888569120643854407946574120795219496089964728619452921077268574564204384700432377775789552897002435665529646469769162777131212681466899557500409846822 = true := by decide +kernel

theorem cert4 : checkCertificate (tbOf 4100731862) 94198707067427454380637360583561794639385597858 = true := by decide +kernel

theorem cert5 : checkCertificate (tbOf 4498257380) 169241061330642844097831491589819926591938434911455703199782504276684730634331902834566379442526164164 = true := by decide +kernel

theorem cert6 : checkCertificate (tbOf 4684022874) 16609688693064942194413866485572845602054608574280450093608263118845854563723652457336820354294891844 = true := by decide +kernel

theorem cert7 : checkCertificate (tbOf 4953712200) 519052773592314808620073089333369249175410802349572862293192422692837790373524405521134468995323940 = true := by decide +kernel

theorem cert8 : checkCertificate (tbOf 4972106404) 519052773592314808620951953245298884096815844001878235966239972047389959731348967837099172441462820 = true := by decide +kernel

theorem cert9 : checkCertificate (tbOf 4972170205) 519052773592314808620951952878429528499687685824660793738222441783778821940779783000071940679505956 = true := by decide +kernel

theorem cert10 : checkCertificate (tbOf 5435078199) 989336701756513946551633305859901898115939610101432257544833080886329657572483162615939414065826290204338389686058779831571048314798289717672398024251824231730676669569019686 = true := by decide +kernel

theorem cert11 : checkCertificate (tbOf 5439716071) 989336701756513946551633305859901898115936771060957333712967801314443117209407033117605087431733340660226519630279920940350038322847302712359872640711260359131573531414867750 = true := by decide +kernel

theorem cert12 : checkCertificate (tbOf 5439804454) 8304780986568768591145375763158153178624701317834816914121106810927441374050098545772864071651239845 = true := by decide +kernel

end OMA.BB4FarB3


theorem h3_proved : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert0
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert1
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert2
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert3
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert4
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert5
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert6
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert7
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert8
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert9
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert10
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert11
  · exact OMA.BB4FarB3.nonhalt_of_cert _ _ OMA.BB4FarB3.cert12


/-
Nonhalting of each listed table by a FAR (finite automata reduction) certificate:
a DFA reads one side of the tape, an NFA closure on the other side shows that no
halting configuration is reachable from the blank tape. The certificates were found by
an exhaustive search over small DFAs and are checked here by the kernel.

The checker (Table, Position, CanStop, TapeDFA, Certificate, checkCertificate,
certificate_sound and helpers) is copied from the merged proof
proofs/BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean of this project
(@pageman, adapting the FAR checker of @ubuwaits and @hyprspacecoyote).
-/
-- Credit: @pageman, @ubuwaits, @hyprspacecoyote (FAR checker)

namespace OMA.BB4FarB4

open Turing Turing.BusyBeaver
open OMA.BB4FarCommon

theorem nonhalt_of_cert (z v : ℕ) (h : checkCertificate (tbOf z) v = true) :
    ¬ (entryOf z).IsHalting := by
  intro hh
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  exact cannot_stop_run (matches_tbOf z) startPos (certificate_sound h) (k + 1) hk

theorem cert0 : checkCertificate (tbOf 5440806757) 8304780986568768591145375763158153178624701317834816914121106810927450699452556803786760229645133733 = true := by decide +kernel

theorem cert1 : checkCertificate (tbOf 5453953928) 8304780963365655673211246048196591111122040374848601116406117348572512697936314897029611674013813861 = true := by decide +kernel

theorem cert2 : checkCertificate (tbOf 5537278425) 91522433200238746533710073470342660892449184035 = true := by decide +kernel

theorem cert3 : checkCertificate (tbOf 5792616725) 265750982861125756828414396982106008458777873180850958754718975889452488361516235511031413695559329828 = true := by decide +kernel

theorem cert4 : checkCertificate (tbOf 6328050068) 365422798761882351792454754708936659053612401954 = true := by decide +kernel

theorem cert5 : checkCertificate (tbOf 6695802976) 265811792590005360315000283544750211689065523584806084539262089115086989585203733232451731961627343429 = true := by decide +kernel

theorem cert6 : checkCertificate (tbOf 6734875946) 1461551814348214975630118361056176158382355940642 = true := by decide +kernel

theorem cert7 : checkCertificate (tbOf 6734876082) 1461551814348214975630118361056176158382355940642 = true := by decide +kernel

theorem cert8 : checkCertificate (tbOf 6734876116) 1461551814348215056759756775662862287402244277538 = true := by decide +kernel

theorem cert9 : checkCertificate (tbOf 6745900956) 480481077099545422682419265944113133141282504613097243343720657884441890750682224023574175446043707614527355213940466720739218457808234589192612970365518864775426831841803942599215845812486547254500257655332576193422060072385734248346733119530796474903314466107022760 = true := by decide +kernel

theorem cert10 : checkCertificate (tbOf 6746235074) 1461551814348214975630118361056180591621829068066 = true := by decide +kernel

theorem cert11 : checkCertificate (tbOf 6775658997) 265783407324242938773040517788746352726518614462695014733376617563951175498281100102989468976508135460 = true := by decide +kernel

theorem cert12 : checkCertificate (tbOf 6778655859) 265751980780613625436517173604054780705892322982543114378925411945865652551958083734664420928430172261 = true := by decide +kernel

theorem cert13 : checkCertificate (tbOf 6852444036) 1978643329836334255033792478930624166828642580121624955203296598685449033502152596269628231799593697231084375488892598070056567149897712844548243021114342535062640154720818982 = true := by decide +kernel

end OMA.BB4FarB4


theorem h4_proved : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert0
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert1
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert2
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert3
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert4
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert5
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert6
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert7
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert8
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert9
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert10
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert11
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert12
  · exact OMA.BB4FarB4.nonhalt_of_cert _ _ OMA.BB4FarB4.cert13

theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 :=
  OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.main h1_proved h2_proved h3_proved h4_proved
