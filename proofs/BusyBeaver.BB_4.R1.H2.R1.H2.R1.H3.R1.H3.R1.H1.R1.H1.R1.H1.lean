import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/- Inlined reduction BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1 -/

/- Split hole-0 single-hole FAR search by the free blank write bit `a`. -/
-- Credit: @pageman
namespace OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
open Turing Turing.BusyBeaver

private def cert (N : Machine (Fin 2) (Fin 4)) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, N q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

private def hole0 (a : Fin 2) : Prop :=
  ∀ (b c : Fin 2) (q : Fin 4) (u : Fin 4 → Fin 4 × Stmt (Fin 2)),
    let v : Fin 4 → Fin 4 × Stmt (Fin 2) :=
      ![(1, .write 1 .right), (2, .write a .right), (3, .write b .right), (q, .write c .left)]
    let N : Machine (Fin 2) (Fin 4) := fun r s =>
      if s = 0 then some (some (v r).1, (v r).2)
      else if r = 0 then none
      else some (some (u r).1, (u r).2)
    (∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩) → cert N

def H1 : Prop := hole0 0
def H2 : Prop := hole0 1

theorem main : H1 → H2 →
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h0 h1 a b c q u
  fin_cases a
  · exact h0 b c q u
  · exact h1 b c q u

end OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1


/- Inlined Child 1: hole0 0 -/

/-
FAR nonhalting certificates for hole0 0 (write-0 transition at state 1 blank).
Every machine in this branch either halts at the missing (0, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/

namespace OMA.BB4Hole00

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

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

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

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : startPos.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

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

def checkCertificate (tb : Table) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

def CertProp (N : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, N q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

section CertSound
open Classical in
private def stepSubset (cert : Certificate) (a : Symbol) (B : Node cert → Bool) : Node cert → Bool :=
  fun p => decide (p = none ∨ ∃ q : Node cert, B q = true ∧ cert.edge p a q = true)

private theorem stepSubset_mono {cert : Certificate} {a : Symbol} {B₁ B₂ : Node cert → Bool}
    (hle : ∀ p, B₁ p = true → B₂ p = true) :
    ∀ p, stepSubset cert a B₁ p = true → stepSubset cert a B₂ p = true := by
  intro p hp
  simp only [stepSubset, decide_eq_true_eq] at hp ⊢
  rcases hp with rfl | ⟨q, hq, he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q, hle q hq, he⟩

private theorem iter_fixpoint {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → (α → Bool))
    (hmono : ∀ B₁ B₂, (∀ p, B₁ p = true → B₂ p = true) → ∀ p, f B₁ p = true → f B₂ p = true) :
    let B := f^[Fintype.card α] (fun _ => false)
    f B = B := by
  have hle_step : ∀ k p, (f^[k] (fun _ => false)) p = true → (f^[k + 1] (fun _ => false)) p = true := by
    intro k
    induction k with
    | zero => intro p hp; simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp ⊢
      exact hmono _ _ ih p hp
  have hcard_le : ∀ k, (Finset.univ.filter fun p => (f^[k] (fun _ => false)) p = true).card ≤ Fintype.card α :=
    fun k => Finset.card_filter_le _ _ |>.trans (by simp)
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α,
      k ≤ (Finset.univ.filter fun p => (f^[k] (fun _ => false)) p = true).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le hk
      have ihk := ih hk'
      have hne_k : f^[k] (fun _ => false) ≠ f^[k + 1] (fun _ => false) := by
        intro heq
        apply hne
        have heq' : f (f^[k] (fun _ => false)) = f^[k] (fun _ => false) := by
          simpa [Function.iterate_succ_apply'] using heq.symm
        have hstay : ∀ m, f^[k + m] (fun _ => false) = f^[k] (fun _ => false) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
            exact heq'
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk'
        have h1 : f^[Fintype.card α] (fun _ => false) = f^[k] (fun _ => false) := by
          rw [hd]; exact hstay d
        have h2 : f^[Fintype.card α + 1] (fun _ => false) = f^[k] (fun _ => false) := by
          rw [hd, Nat.add_assoc]; exact hstay (d + 1)
        change f (f^[Fintype.card α] (fun _ => false)) = f^[Fintype.card α] (fun _ => false)
        rw [← Function.iterate_succ_apply' f (Fintype.card α), h1, h2]
      have hex : ∃ p, (f^[k] (fun _ => false)) p = false ∧ (f^[k + 1] (fun _ => false)) p = true := by
        by_contra hall
        push Not at hall
        apply hne_k
        funext p
        cases hpk : (f^[k] (fun _ => false)) p
        · cases hpk1 : (f^[k + 1] (fun _ => false)) p
          · rfl
          · exact absurd hpk1 (by simp [hall p hpk])
        · exact (hle_step k p hpk).symm
      obtain ⟨p, hp0, hp1⟩ := hex
      have hsub : (Finset.univ.filter fun q => (f^[k] (fun _ => false)) q = true) ⊂
          (Finset.univ.filter fun q => (f^[k + 1] (fun _ => false)) q = true) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp1,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp0]; exact Bool.false_ne_true⟩
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hle_step k q hq
      have hlt := Finset.card_lt_card hsub
      omega
  have hfull := hstrict (Fintype.card α) (le_refl _)
  have hle_full := hcard_le (Fintype.card α)
  have heq_card : (Finset.univ.filter fun p => (f^[Fintype.card α] (fun _ => false)) p = true).card = Fintype.card α :=
    le_antisymm hle_full hfull
  have hall_true : ∀ p, (f^[Fintype.card α] (fun _ => false)) p = true := by
    have hset := Finset.eq_univ_of_card _ (by simpa using heq_card)
    intro p
    have hp : p ∈ Finset.univ.filter fun q => (f^[Fintype.card α] (fun _ => false)) q = true := by
      rw [hset]; exact Finset.mem_univ p
    simpa using hp
  apply hne
  funext p
  change f (f^[Fintype.card α] (fun _ => false)) p = f^[Fintype.card α] (fun _ => false) p
  have hp' := hle_step (Fintype.card α) p (hall_true p)
  rw [Function.iterate_succ_apply'] at hp'
  rw [hall_true p, hp']

private theorem fixpoint_sub_onBlank {cert : Certificate} (hb : checkBlank cert = true) :
    let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
    ∀ p, B p = true → cert.onBlank p = false := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨_, hsink⟩, hclosure⟩ := hb
  intro B p hp
  have hstep : ∀ (C : Node cert → Bool), (∀ q, C q = true → cert.onBlank q = false) →
      ∀ q, stepSubset cert 0 C q = true → cert.onBlank q = false := by
    intro C hC q hq
    simp only [stepSubset, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨r, hr, he⟩
    · exact hsink
    · have hr0 := hC r hr
      cases hqb : cert.onBlank q
      · rfl
      · have ht := allNodes hclosure q
        simp only [hqb, if_true] at ht
        have hn := allNodes ht r
        have he0 : (cert.edgeRow q 0).testBit (nodeId cert r) = true := he
        simp [he0, hr0] at hn
  have hind : ∀ k q, ((stepSubset cert 0)^[k] (fun _ => false)) q = true → cert.onBlank q = false := by
    intro k
    induction k with
    | zero => intro q hq; simp at hq
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      exact hstep _ ih q hq
  exact hind _ p hp

private theorem cert_of_unflipped {N : Machine4} {tb : Table} {cert : Certificate}
    (hm : Matches N tb) (hb : checkBlank cert = true) (hc : checkMachine tb cert = true) :
    CertProp N := by
  classical
  have hstart_blank : cert.onBlank (some (0, 0)) = true := by
    simp only [checkBlank, Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
  have hBfix : stepSubset cert 0 B = B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h => stepSubset_mono h)
  have hBsub : ∀ p, B p = true → cert.onBlank p = false := fixpoint_sub_onBlank hb
  have hB00 : B (some (0, 0)) = false := by
    cases h : B (some (0, 0))
    · rfl
    · have := hBsub (some (0, 0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E := Fintype.equivFin (Node cert → Bool)
  let n := cert.dfa.size
  let m := Fintype.card (Node cert → Bool)
  let x : Fin n := ⟨0, Nat.succ_pos _⟩
  let y : Fin m := E B
  let L : Fin 2 → Fin n → Fin n := cert.dfa.next
  let R : Fin 2 → Fin m → Fin m := fun a j => E (stepSubset cert a (E.symm j))
  let S : Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j => decide (∀ u : Node cert, (E.symm j) u = true → cert.edge (some (q, i)) a u = false)
  refine ⟨n, m, x, y, L, R, S, ?_, ?_, ?_, ?_⟩
  · exact cert.dfa.blank
  · simp [R, y, Equiv.symm_apply_apply, hBfix]
  · simp only [S, y, Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1 : cert.edge (some ((0 : State), x)) 0 u = true := by
      cases h : cert.edge (some ((0 : State), x)) 0 u
      · exact absurd h he
      · rfl
    have h00 : stepSubset cert 0 B (some (0, 0)) = true := by
      simp only [stepSubset, decide_eq_true_eq]; exact Or.inr ⟨u, hu, he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S, R, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
    let l : Fin n := L s i
    let Bj : Node cert → Bool := stepSubset cert t (E.symm j)
    have hBnone : Bj none = true := by simp [Bj, stepSubset]
    have hchk := allFin (allFin (allFin hc q) a) l
    simp only [checkAt] at hchk
    cases hget : tb.get q a with
    | none =>
      simp only [hget] at hchk
      have he : cert.edge (some (q, l)) a none = true := hchk
      have hf := hS none hBnone; rw [he] at hf; exact Bool.noConfusion hf
    | some mv =>
      simp only [hget] at hchk
      refine ⟨mv.state, mv.write, if mv.left then .left else .right, ?_, ?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft : mv.left with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1 : cert.edge (some (mv.state, L mv.write l)) t u = true := by
            cases h : cert.edge (some (mv.state, L mv.write l)) t u
            · exact absurd h he_step
            · rfl
          have huBj : Bj (some (mv.state, L mv.write l)) = true := by
            simp only [Bj, stepSubset, decide_eq_true_eq]
            exact Or.inr ⟨u, hu, he_step1⟩
          simp only [hleft, Bool.false_eq_true, ↓reduceIte] at hchk
          have he_q : cert.edge (some (q, l)) a (some (mv.state, L mv.write l)) = true := hchk
          have hf := hS _ huBj; rw [he_q] at hf; exact Bool.noConfusion hf
        | true =>
          simp only [↓reduceIte, S, R, Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1 : cert.edge (some (mv.state, i)) s u' = true := by
            cases h : cert.edge (some (mv.state, i)) s u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset, decide_eq_true_eq] at hu'
          have hex : ∃ z : Node cert, Bj z = true ∧ cert.edge u' mv.write z = true := by
            rcases hu' with rfl | ⟨z, hz, hez⟩
            · exact ⟨none, hBnone, by simp [edge_none]⟩
            · exact ⟨z, by simp only [Bj, stepSubset, decide_eq_true_eq]; exact hz, hez⟩
          obtain ⟨z, hzBj, hez⟩ := hex
          simp only [hleft, ↓reduceIte] at hchk
          have h1 := allFin (allFin hchk i) s
          have hbeq : Nat.beq (cert.dfa.next s i).val l.val = true := by
            simp [l, L]
          simp only [hbeq, ↓reduceIte] at h1
          have h2 := allNodes h1 u'
          have he_u'' : (cert.edgeRow (some (mv.state, i)) s).testBit (nodeId cert u') = true := he_u'1
          simp only [he_u'', ↓reduceIte] at h2
          have h3 := allNodes h2 z
          have hez' : (cert.edgeRow u' mv.write).testBit (nodeId cert z) = true := hez
          simp only [hez', Bool.not_true, Bool.false_or] at h3
          have hf := hS z hzBj; change cert.edge (some (q, L s i)) a z = true at h3; rw [h3] at hf; exact Bool.noConfusion hf

private theorem cert_of_flipped {N : Machine4} {tb : Table} {cert : Certificate}
    (hm : Matches N tb) (hb : checkBlank cert = true) (hc : checkMachine tb.flip cert = true) :
    CertProp N := by
  classical
  have hstart_blank : cert.onBlank (some (0, 0)) = true := by
    simp only [checkBlank, Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
  have hBfix : stepSubset cert 0 B = B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h => stepSubset_mono h)
  have hBsub : ∀ p, B p = true → cert.onBlank p = false := fixpoint_sub_onBlank hb
  have hB00 : B (some (0, 0)) = false := by
    cases h : B (some (0, 0))
    · rfl
    · have := hBsub (some (0, 0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E := Fintype.equivFin (Node cert → Bool)
  let n := Fintype.card (Node cert → Bool)
  let m := cert.dfa.size
  let x : Fin n := E B
  let y : Fin m := ⟨0, Nat.succ_pos _⟩
  let L : Fin 2 → Fin n → Fin n := fun a i => E (stepSubset cert a (E.symm i))
  let R : Fin 2 → Fin m → Fin m := cert.dfa.next
  let S : Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j => decide (∀ u : Node cert, (E.symm i) u = true → cert.edge (some (q, j)) a u = false)
  refine ⟨n, m, x, y, L, R, S, ?_, ?_, ?_, ?_⟩
  · simp [L, x, Equiv.symm_apply_apply, hBfix]
  · exact cert.dfa.blank
  · simp only [S, x, Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1 : cert.edge (some ((0 : State), y)) 0 u = true := by
      cases h : cert.edge (some ((0 : State), y)) 0 u
      · exact absurd h he
      · rfl
    have h00 : stepSubset cert 0 B (some (0, 0)) = true := by
      simp only [stepSubset, decide_eq_true_eq]; exact Or.inr ⟨u, hu, he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S, L, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
    let Bi : Node cert → Bool := stepSubset cert s (E.symm i)
    let r' : Fin m := R t j
    have hBnone : Bi none = true := by simp [Bi, stepSubset]
    have hchk := allFin (allFin (allFin hc q) a) r'
    simp only [checkAt, Table.get_flip] at hchk
    cases hget : tb.get q a with
    | none =>
      simp only [hget, Option.map_none] at hchk
      have he : cert.edge (some (q, r')) a none = true := hchk
      have hf := hS none hBnone; rw [he] at hf; exact Bool.noConfusion hf
    | some mv =>
      simp only [hget, Option.map_some] at hchk
      refine ⟨mv.state, mv.write, if mv.left then .left else .right, ?_, ?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft : mv.left with
        | true =>
          simp only [↓reduceIte, S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1 : cert.edge (some (mv.state, R mv.write r')) s u = true := by
            cases h : cert.edge (some (mv.state, R mv.write r')) s u
            · exact absurd h he_step
            · rfl
          have huBi : Bi (some (mv.state, R mv.write r')) = true := by
            simp only [Bi, stepSubset, decide_eq_true_eq]
            exact Or.inr ⟨u, hu, he_step1⟩
          simp only [Move.flip, hleft, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have he_q : cert.edge (some (q, r')) a (some (mv.state, R mv.write r')) = true := hchk
          have hf := hS _ huBi; rw [he_q] at hf; exact Bool.noConfusion hf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, S, L, Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1 : cert.edge (some (mv.state, j)) t u' = true := by
            cases h : cert.edge (some (mv.state, j)) t u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset, decide_eq_true_eq] at hu'
          have hex : ∃ z : Node cert, Bi z = true ∧ cert.edge u' mv.write z = true := by
            rcases hu' with rfl | ⟨z, hz, hez⟩
            · exact ⟨none, hBnone, by simp [edge_none]⟩
            · exact ⟨z, by simp only [Bi, stepSubset, decide_eq_true_eq]; exact hz, hez⟩
          obtain ⟨z, hzBi, hez⟩ := hex
          simp only [Move.flip, hleft, Bool.not_false, ↓reduceIte] at hchk
          have h1 := allFin (allFin hchk j) t
          have hbeq : Nat.beq (cert.dfa.next t j).val r'.val = true := by
            simp [r', R]
          simp only [hbeq, ↓reduceIte] at h1
          have h2 := allNodes h1 u'
          have he_u'' : (cert.edgeRow (some (mv.state, j)) t).testBit (nodeId cert u') = true := he_u'1
          simp only [he_u'', ↓reduceIte] at h2
          have h3 := allNodes h2 z
          have hez' : (cert.edgeRow u' mv.write).testBit (nodeId cert z) = true := hez
          simp only [hez', Bool.not_true, Bool.false_or] at h3
          have hf := hS z hzBi; change cert.edge (some (q, R t j)) a z = true at h3; rw [h3] at hf; exact Bool.noConfusion hf

theorem cert_of_checkCertificate {N : Machine4} {tb : Table} {val : ℕ}
    (hm : Matches N tb) (h : checkCertificate tb val = true) : CertProp N := by
  unfold checkCertificate at h
  have ⟨hb, hcm⟩ := Bool.and_eq_true_iff.mp h
  split at hcm
  · exact cert_of_flipped hm hb hcm
  · exact cert_of_unflipped hm hb hcm
end CertSound

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepRes where
  | halted01
  | done
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : Position) (step : ℕ)

def stepLoop (tb : Table) : ℕ → Position → ℕ → StepRes
  | 0, _, _ => .done
  | rem + 1, cur, step =>
    match tb.get cur.state cur.head with
    | none =>
      if Nat.beq cur.state.val 0 && Nat.beq cur.head.val 1 then .halted01
      else .missing cur.state cur.head (rem + 1) cur step
    | some m => stepLoop tb rem (cur.move m) (step + 1)

def checkMoves (f : Move → List ℕ → Option (List ℕ)) : List Move → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

def checkTree : ℕ → Table → ℕ → Position → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | holesLeft + 1, tb, rem, cur, step, certs =>
    match stepLoop tb rem cur step with
    | .halted01 => some certs
    | .done =>
      match certs with
      | [] => none
      | v :: rest => if checkCertificate tb v then some rest else none
    | .missing q a rem' cur' step' =>
      if Nat.beq holesLeft 0 then none
      else checkMoves (fun m rest => checkTree holesLeft (tb.set q a m) rem' cur' step' rest) moves16 certs

theorem checkMoves_each {f : Move → List ℕ → Option (List ℕ)} {ms : List Move}
    {a b : List ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

theorem stepLoop_sound {N : Machine4} {tb : Table} (hm : Matches N tb)
    (h01 : N 0 1 = none)
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    {rem : ℕ} {cur : Position} {step : ℕ}
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    match stepLoop tb rem cur step with
    | .halted01 => False
    | .done => True
    | .missing q a rem' cur' step' =>
      tb.get q a = none ∧ cur'.state = q ∧ cur'.head = a ∧ ¬ (q = 0 ∧ a = 1) ∧
      step' + rem' = 107 ∧ N.multiStep (Machine.init []) step' = some cur'.view := by
  induction rem generalizing cur step with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.state cur.head with
    | none =>
      simp only []
      by_cases h0 : (Nat.beq cur.state.val 0 && Nat.beq cur.head.val 1) = true
      · rw [if_pos h0]
        simp only [Bool.and_eq_true] at h0
        have hs : cur.state = 0 := Fin.ext (Nat.beq_eq.mp h0.1)
        have ha : cur.head = 1 := Fin.ext (Nat.beq_eq.mp h0.2)
        have hnone : N.multiStep (Machine.init []) (step + 1) = none := by
          rw [Machine.multiStep_succ, hrun]
          simp [Machine.step, Position.view, hs, ha, h01]
        have hnone107 := Machine.multiStep_eq_none_mono hnone (by omega : step + 1 ≤ 107)
        obtain ⟨r0, T0, hr0⟩ := h107
        rw [hnone107] at hr0
        contradiction
      · rw [if_neg h0]
        have hne : ¬ (cur.state = 0 ∧ cur.head = 1) := by
          rintro ⟨hs, ha⟩
          apply h0
          simp [hs, ha]
        exact ⟨ht, rfl, rfl, hne, hsum, hrun⟩
    | some m =>
      simp only []
      have hnext : N.multiStep (Machine.init []) (step + 1) = some (cur.move m).view := by
        rw [Machine.multiStep_succ, hrun]
        exact step_move hm cur m ht
      exact ih (by omega) hnext

theorem checkTree_sound {holesLeft : ℕ} {tb : Table}
    {rem : ℕ} {cur : Position} {step : ℕ} {a b : List ℕ}
    (hCheck : checkTree holesLeft tb rem cur step a = some b)
    (N : Machine4)
    (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N tb)
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    CertProp N := by
  induction holesLeft generalizing tb rem cur step a b with
  | zero => simp [checkTree] at hCheck
  | succ holesLeft ih =>
    unfold checkTree at hCheck
    have hstep := stepLoop_sound hm h01 h107 hsum hrun
    cases hsl : stepLoop tb rem cur step with
    | halted01 => rw [hsl] at hstep; exact hstep.elim
    | done =>
      simp only [hsl] at hCheck
      cases a with
      | nil => simp at hCheck
      | cons v rest =>
        simp only [] at hCheck
        split at hCheck
        · rename_i hcert
          exact cert_of_checkCertificate hm hcert
        · simp at hCheck
    | missing q a rem' cur' step' =>
      simp only [hsl] at hCheck hstep
      obtain ⟨_, _, _, hne, hsum', hrun'⟩ := hstep
      by_cases hhl : Nat.beq holesLeft 0 = true
      · simp [hhl] at hCheck
      · simp only [hhl, Bool.false_eq_true, ↓reduceIte] at hCheck
        obtain ⟨q', w, d, hNqa⟩ := hAlive q a hne
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : N q a = m.command := by
          cases d <;> simpa [m, Move.command] using hNqa
        obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
        exact ih hxy (matches_set hm hm_cmd) hsum' hrun'

def baseTable (b c : Symbol) (q : State) : Table :=
  ⟨some ⟨1, 1, false⟩, none,
   some ⟨2, 0, false⟩, none,
   some ⟨3, b, false⟩, none,
   some ⟨q, c, true⟩, none⟩

theorem branch_one_sound {tb : Table} {q1 : State} {a1 : Symbol} {rem1 : ℕ} {cur1 : Position} {step1 : ℕ}
    (hsl : stepLoop tb 107 startPos 0 = .missing q1 a1 rem1 cur1 step1)
    (hbranches : ∀ m ∈ moves16, ∀ (N : Machine4),
      N 0 1 = none →
      (∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d)) →
      (∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩) →
      Matches N (tb.set q1 a1 m) →
      step1 + rem1 = 107 →
      N.multiStep (Machine.init []) step1 = some cur1.view →
      CertProp N)
    (N : Machine4)
    (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N tb) : CertProp N := by
  have hstep := stepLoop_sound hm h01 h107 (rem := 107) (cur := startPos) (step := 0) (Nat.zero_add 107) rfl
  rw [hsl] at hstep
  obtain ⟨_, _, _, hne, hsum1, hrun1⟩ := hstep
  obtain ⟨q', w, d, hNqa⟩ := hAlive q1 a1 hne
  let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
  have hm_cmd : N q1 a1 = m.command := by cases d <;> simpa [m, Move.command] using hNqa
  exact hbranches m (mem_moves16 m) N h01 hAlive h107 (matches_set hm hm_cmd) hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_0_0_0 : checkTree 4 (baseTable 0 0 0) 107 startPos 0 [1464361708604457318159301458966524673248591894946] = some [] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem tv_0_0_1 : checkTree 4 (baseTable 0 0 1) 107 startPos 0 [1464361710646151519684932239746772317839201163682] = some [] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem tv_0_0_2 : checkTree 4 (baseTable 0 0 2) 107 startPos 0 [1464361707923892584317424532039775458385055472034] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3 : checkTree 4 (baseTable 0 0 3) 107 startPos 0 [51136422218208, 12845253756014580679348398458832883851408310755, 51136422218208, 275742580527299594880895463177335482441862617321122554647059734070044067339242318715840127894583621, 267877834424728777550606397787958930280836336678054975308008101361268067839468090805426279168533516836, 398658890834808893782269112532125432001401740271565980644248130658663915183954310339008613717639877156, 12131651666570012483763281655103656328896449443, 6422660901228610327455508829472338303278927651, 6422660895911678061906241686186686114906263331, 6422660895911679963381990912803336531314233123, 6422660895911679329556681353955670043672203043, 6422660901228610327455508829472338303278927651, 12131651667733091416852316068886855501129993123, 12131651669062324483239500628518805792196135843, 6422660895911700245791745680201212307212357411, 6422660900896302060858670188284019302215208739, 6422660900896322343268273839954443249466494755, 282409062914737679354124477203977430472010270410344048456105595074363198162815930187960294112626397732, 275742580346025275209529090799372135091887623479270312745525659844591776369448817089662747267332229, 398658890834808893782269167488137353776458800701644535297793015090354061183084582970178143045473194532, 265783407324241935627377226042670592627422026887847208341317793067520492140078834609866402066613326372, 12131651671729877135526373818151430115947725731, 12131651666735517579964183069517634447146764195, 415284546425304637509015491266743011663566802824416617978812173469642049681395097089093099132170195492, 12131651667068474883668178003699102329753308067, 6422660900906037612531169979638829845324251939, 12131651667734389491076621219244393580906959779, 398658890834808893782268288191946605372519567748536917404660462780900618822862053620923766600563872292, 12131651669066218705893129861304576887753024419, 12131651671729877135526373818151430115947725731, 6422660900906037612531169979638829845324251939, 265783407324241935627376786394575218425501221154387766224371104011348633774019181851175366176530944548, 12131651677057193994792710616694145496002118563, 145981366161511564213268455539724288271881429846542257345921347165125922597158215216167798993088005, 6422660895578741669499737020668215455710987043, 6422660895911678079251909456697849955851462435, 6422660895578721387089982253270339679804457763, 6422660895911679349378229203037594434416176931, 6422660900906037612531170053425806140162458403, 12131651667734389491095964106145203942540465059, 12131651669066218705912472748205387249386529699, 6422660895578741669499737020668215455710987043, 6422660900906037612531170053425806140162458403, 6422660900906057974168936219360567680966116131, 398658890834808893782269112532125432001401740268656633640885544779124240749598645248232413665369444900, 265783407324241935627377226042670592627617269860224675659796141461739943396285282273611011396102443556, 265783407324241935627377226042670592627617269860224675659796141461739943396285282273611011396102443556, 84121771051488, 47099263715181964460818972740890008150495217123, 84121771051488, 266061430859474523585696293692852176158101581907293639967096377796995765407699722950918855787767298500, 282409062914737679354124532159989352247067330843150115967300782879916166577862828878990763139875394084, 3872085448091902035521382213226048046959657324396786882457633193082726142346884888099663026341105324767197964056563411072200104542699793624426927512284101577161757086967591, 120989300558304, 543202168277472, 120989300558304, 50620623489504, 543202168277472, 50620623489504, 50620757707232, 543202168277472, 50620757707232, 2092399581527482679457669467722148107008580298106980133936834838111037580251437006993077225286181413, 2092399581467057906232562305940393817152819106794186735352167771535374538301889644358568023399997893, 79210280921441, 79210012477793, 79210012477793, 79210012477793, 79210280921441, 265783407324241935627377226042670592627422026887847208341317793067520492140078834609866402066613326372, 1054309866722027980569944732688254368036664903925529856480654038995902273577787659499500531068589061, 79210280921441, 79210213812577, 79210012477793, 79210213812577, 267877834393662890902574256826906000056169375740195075443506923768977155333688181672444026952784181700, 46385726960117187922632912377470430283100604835, 267877834393662891017825365423305530987382444819041920914385015486212466998212745066267542033841682884, 46385726960439111595512520802941270723568601507, 46385726965101811921585350324300729209699977635, 46385726961114112722423399966836490068420479395, 282409062667177383456259804305160573558310008875690348699606260001169395104441423455094394772020165060, 46385726962432961195093495981673390294208350627, 46385726965101811921585350324300729209699977635, 46385726965101811921585350324300729209699977635, 398658888854809924785148197031100848465441315307720584974537413345552857176497276920577294205071030724, 46385726970418744187134617467586381398072641955, 150092468718048, 184115303551770369948286087058711806107543687651, 150092468718048, 184115652000903712395555452783325302867133243875, 282033864051168, 558887340512, 282033864051168, 558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_0 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 0, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361707966427880182233562712715619175492508066] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_1 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 0, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_2 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 1, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708008963176047352079576068745752065629090] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_3 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 1, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_4 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 0, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708094033767777589113302774998905211870626] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_5 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 0, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361707923892584317115046144510397778272213410] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_6 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 1, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708264174951238063180756187505211504351650] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_7 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 1, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708604457242099975301969248428021896993186, 1464361707923892503187476631242680796809914243490, 1464361708073098346981988873926087743413494504866, 1978643213742763555983185601363957702722776201882800570436150790737774918132755934102367742928740747292704012974262552363181897845853097508908507781602747883961321380962630951, 36354818312289, 1982507751266005760017608113074030216992459428305450490290723121820881475053676086405937511088838621904971671133151550585890938969270300909867025405260665390469061619970211111, 36354818312289, 1170446223457, 71539190401121, 71539190401121, 71539190401121, 1170446223457, 141907934578785, 71539190401121, 141907934578785, 71539190401121, 282646498773089, 282646498773089, 1464361707903289471788111635706024078516394416546, 1464361707902624855254917977276219883845428730274, 1464361708584518822163201563875691322117691824546, 1464361707902624855254917977276219883845428730274, 1464361709266412789071485150475162760389954927010, 36423539886177, 36423539886177, 71607911975009, 71607911975009, 71607911975009, 71607911975009, 71607911975009, 141976656152673, 212345400330337, 141976656152673, 71607911975009, 1978643213742763555983185601363957702722798915592936130263418037528815959459588763731680017216790440888521567732570163143574821504487520104700620348933334820968465652492795175, 36354818312289, 1982507751266005760017608113074030216992482142015586050117990368611922516380508916035249785376888315500789225891459161366283862627904723505659137972591252327476205891500375335, 36354818312289, 1170446223457, 71539190401121, 71539190401121, 71539190401121, 1170446223457, 141907934578785, 71539190401121, 141907934578785, 71539190401121, 282680858511457, 282680858511457, 1978643213742763555983185601363957702722798871230221021748130406187280427989445319651717334140159002014278085320541204108089824441936260279822750277530288425963031941509807399, 1982507751266005760017608113074030216992482142015586047535740490525013931199704726938280308313322079354219033313371127220808834204943961347014517459447581314927921444103912743, 559595260034724369045381705416062454647927085471940053823217882874708830164547208761542563454293412, 48526596127501115561852874647350190729308690850, 2857282989205985254438987472019897879758920098, 4192909424698580460411050536406131657304561282875621916457206846265121447158496693093300536902234532, 8345268222528830582595841504395374236508709808155498483470314110133047188197967325763214819972690340, 2854495396056168926546295507235816834570672546, 368231301247615742008998928628150807992474818978] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_8 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 0, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708604457318159011315663012517824089315746] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_9 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 0, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361708242990299242515319482158734773457017250, 265750998701117921836539516307040573723322589464009286307112863670835762805302116086125265035871665285, 1464361708243073376309164526781272573088900340130, 1464361708583521897363411076286325262332371949986, 1464361707902624875537327580927890307792680016290, 1464361708583854205630007905482780615594145241506, 1464361707902624855254917977276219883845428730274, 1464361710626213023688890373316641397793201609122, 1464361707902624855254917977276219883845428730274, 1464361710627542256755277690102462810840294775202, 282360433892438859628675657841622392862339951230628583777107375283638761565845689325104120605563698309, 36425756577953, 282360433892438859628675657841622392862339951230628583777107375283638761565845689325104120605563698309, 36425756577953, 141978872844449, 71610128666785, 141978872844449, 71610128666785, 141978872844449, 141978872844449, 141978872844449, 141978872844449, 141978872844449, 1464361707907941787520467244419505536033801394594] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_10 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 1, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361709285022052000907585476662543049259252130] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_11 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 1, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1978643213742763555983185601362787047016407663205669750366770880660035202439962339008425093865467340518626591817261701292285323606638431423287340470655399583366719442944785191, 8563507977185230991457912223950038116162623906, 36284018458657, 14272520568615849320871234621076020871432264610, 36284018458657, 1099646369825, 71468390547489, 1099646369825, 71468390547489, 1099646369825, 141837134725153, 1099646369825, 141837134725153, 1099646369825, 8563507977517557005163144615617012331780790690, 36354885421153, 14272520568948175334576467012742995087050431394, 36354885421153, 71539257509985, 71539257509985, 71539257509985, 71539257509985, 1170513332321, 141908001687649, 141908001687649, 141908001687649, 71539257509985, 365399103959902392855908768665907111637444208547, 730775907089203030570776322827369907074021468067, 1464361707903289471788111636849722211086386616738, 265750982861125933825305306526566344403230507920474919524452909458835999422518541084238751037116133701, 1464361708584518822163201564982495966540264921506, 1464361707902624855254917978456811504562840033698, 1464361709266412789071485151508180428517689817506, 36425756577953, 36425756577953, 141978872844449, 71610128666785, 141978872844449, 71610128666785, 141978872844449, 141978872844449, 141978872844449, 141978872844449, 141978872844449, 8563507982169854990410350170780337042761996706, 36284018458657, 14272520573600473319823672567906319798031637410, 36284018458657, 1099646369825, 71468390547489, 1099646369825, 71468390547489, 1099646369825, 141837134725153, 1099646369825, 141837134725153, 1099646369825, 8563507987486787255959617314065989231134661026, 14272520578917405585372939711191971986404301730, 25690545761778642244199584505443937496943582626, 2855889192631077090492641194479952177811970466, 48526596127501115561852874093947868518022142370, 2857282989205985254438987472019897879758920098, 94198696858946062197159453270955730560179263906, 185542898321835955467772611624971454644493515170, 2854495396056168926546294916940006475865020834, 368231301247615742008998928333002902813121993122] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_12 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 0, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1464361710646151519684700125103962593499599100322] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_13 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 0, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [8563508295867722842887770861594288508722239906, 259554108715552098212705728623475626724630521594603134533357242422868125915871867969826322575801477, 14272520844763045307182576395367144687418759586, 25690546282836057156720322554205310394492279202, 519060720658253167091715036827436429918439096505822265461197216345135704539925336824765031565503109, 48526596478417347013899544689296735109278357922, 50969930178927962024203641799229466582230935458945682420565987045328083178010088670865980955526246820, 45694401221514779139412934858162254402279178659, 2076211109836584743643453385868175345478104665934181969773637946154096805167203277429838328899845253, 45694401221599154280276794753721214414431996835, 45694401221599156181752695096065316659486804899, 71539391727713, 71539391727713, 71539391727713, 71470672250977, 45694401222762233213365696941314950830638517155, 45694401224090168205538361130691242181022187939, 71539391727713, 94198698911274128253946798179068731329845680546, 48528167200638402070376401678698182275314506146, 4152374885322109258062580100180822539604234733700997537702522669477687434271808003146548939441580677, 48528167200721479137025608977812020590757829026, 91366501612763032073801651777490706915171505059, 94199744237769888581306318289175506230073907618, 91366501612929186207100066375718383546058413475, 141979007062177, 91366501613261494473696857793241873850670516643, 141979007062177, 141979007062177, 141841568108705, 141979007062177, 141979007062177, 4152374885322109258062689797537648374383950987679078022736190188743574274492242353957959805436215109, 4152374885322109258062799709556578474620672274262135610687943449012415606974856461248151926886989637, 185542899693599287682663686719434430188989995426, 8304733559402423817928220410557931123334961368206360961785574567001546463502684904544808777231116933, 368231298535990671172512384545565727006598912418] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_14 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 1, false⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_15 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 1, true⟩) 102 ⟨1, [1, 0, 1], 1, []⟩ 5 [1978658307636336002868050864758374850535177631883901214068831768622633537495068014867582885643807225336196911236033527688925922937632910193487791105957686834612562456250099494, 5731313379247521885093877531856671395272458659, 1978658307636336002868050864758374850535223060690504536580072358327084688372309855743046341294899247314712604438298055046370323110506562192944096871479350524184700559095179046, 1978658307636336002868050864758374850535859063982951051737440614189400800653695627999534720410187555013932309270001438050591925530737690185332377588782642178194633998046537510, 5731313379496753085041499429198186341602427299, 5731313379247521568181227474799321021096657315, 5731313379829061351638328625653539603375718819, 5731313379164444818444670232742833079829135779, 5731313381822910951219303804385659174015467939, 5731313379164445135357320289800183454004937123, 519060720658253167091715037456358065769729361648138919397474527811293060142614503770350416109251205, 48526595797852613172003274654285780999593810338, 45694401221514779139490306405765495848813199779, 45694401221599154280354166301324455860974422947, 45694401221599156181830066643668558106029231011, 71539391727713, 71539391727713, 71539391727713, 71470672250977, 45694401222762233213443068488918192277180943267, 2076211086633117774303174599481588791034548470941636706690844424492820715034954271880815166091305029, 45694401224090168205615732678294483627556209059, 71539391727713, 94198696210365836755932374509181300549264365986, 1134140325921, 94198696252984209687700098667036579422853421986, 1134140325921, 1134140325921, 1168500064289, 1099780587553, 1168500064289, 1099780587553, 1237219541025, 1099780587553, 1237219541025, 1099780587553, 48526421552096097655962120132458005496222210466, 4152374885322109258062580105212195701387858245241319160220484219345737385274869049263848107908278917, 48526421552179174722611327431571843811665533346, 91366501612763032073879023325093948361705526179, 91366501612763036510656124123896853600168579491, 91366501612929186207177437923321624992592434595, 141979007062177, 91366501613261494473774229340845115297204537763, 141979007062177, 141979007062177, 141841568108705, 141979007062177, 141979007062177, 4152374885322109258062689802569021536167574499219399645254151738611624225495303400075258973904406341, 4152374885322109258062799714587951636404295785802457233205904998880465557977917507365451095355180869, 185542896992690996184649263049546999408408680866, 185542897035309369116416987207402278281997736866, 185542897120546114979952435523112836029175848354, 1099780587553, 1099780587553, 141979007062177, 1099780587553, 141979007062177, 1099780587553, 185542899677648572015654299748685216823200733602, 185542896950072704382519953498373416323824769442, 8304733559402423817928220410557931123334961368570029326367735716208723664944423239291009003889371781, 368231301258249606540097463800165827907278625186] = some [] := by
  decide +kernel

private theorem solve_0_1_0 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 0)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 0) (q1 := 1) (a1 := 1) (rem1 := 102) (cur1 := ⟨1, [1, 0, 1], 1, []⟩) (step1 := 5) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_0_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_0 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨0, 0, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361707945243228186993978698668513875979164066] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_1 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨0, 0, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361708604457242100265445272760583446399572386] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_2 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨0, 1, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361707987861601118760493930704178120393513890] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_3 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨0, 1, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361707966427799369507798163091273760663165346, 1464361708008963095551538965083501750711412087714, 1461551814199018829399767798421969011063156399522, 1464361707923892503187476631537828701989267069346, 1461596415859557075374175537540156215589164046754, 1461507212538480583425360059303781806537148750242, 1461685619180633567322991015776530624641179343266, 1464361709285021981012473972695816059233879751074, 1464361710646151458837471314148951321657845242274, 5798215891249846979000126464971378168970631586, 259775868603384255515419077315554859628040130175772315154547246164857244383613264793466844185902213, 11507228440145169443294931998744234347667151266, 354088120756577, 72613144045921, 2233651953697, 72613144045921, 2233651953697, 91433404103570399133930106529839607573515604899, 183045216231363797043582874137294921141155027362, 182777604885892962424121285749461831702529975203, 2233651953697, 283719376576865, 283719376576865, 283719376576865, 5720168387290531641744781863380854846151252386, 11440331308785119417610355256290035205600762786, 2233383518241, 72602127695905, 2233383518241, 72602127695905, 2233383518241, 183045218953622752693577557043565445989086067106, 2233383518241, 283719376576865, 2233383518241, 283719376576865, 354088120756577, 72613144045921, 2233651953697, 72613144045921, 2233651953697, 91433404103570399134007478077442849020049626019, 182777604885892962424198657297065073149063996323, 2233651953697, 283719376576865, 283719376576865, 283719376576865] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_4 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨1, 0, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361708073098346982293524394775506609222213026] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_5 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨1, 0, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361710646151458837703428791761045997447305634] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_6 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨1, 1, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361708243571838709359585322918163586879609250] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_7 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨1, 1, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361707923892503187786117433093762596050327970] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_8 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨2, 0, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361708584518822163491707179203477542194403746] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_9 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨2, 0, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361707902624855255227463466632849631564814754] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_10 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨2, 1, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361709266412789071755950891774105452824000930] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_11 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨2, 1, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [8563507998120570974640664310994613331584637346, 1464356481847362916548692909745233325582466439586, 14272520589551189620965427834746645813427985314, 1464356154558199649653784075889497987303452203426, 1464356176378806428775876904465883339887366658978, 37520834822177, 37523051513953, 37520834822177, 37523051513953, 37520834822177, 37525268205729, 37525268205729, 37525268205729, 37520834822177, 25690545772412426913614954882250710777114680738, 1464357529240475998396445400369739239706300799394, 48526596138134901498914008977258840704488069538, 1464356132716325222599442079537064687541188319650, 94198696849641430732738379073717994655029680546, 2854495385422304395757246820781667885255776674, 185542898311202101078149679580846707304242903458, 2854495385422304395757246820781667885255776674, 368231301242298809743681775832526974964351392162, 365466006453036891340314415753593278265355796899, 508464070134240, 8863091168, 508464070134240, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 132907923813795856525017077268992158104160142326848007656877358548351224751618509613216216915132805892, 292753632659936, 290554810730976, 292753632659936, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 730842809582337529055181969915056073701933056419, 72645148674528, 8863091168, 72645148674528, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_12 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨3, 0, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [1464361710630200722888284438316915361274083170722] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_13 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨3, 0, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [265751093741069849903969628955451174890729657689484768061452866597671800023918629345388275563213399909, 1461551817431701339234044605660386410102315309474, 6701399454010997844059480510268830845854833058, 37660490467425, 12421562375505585619925053903178011205304342946, 37660490467425, 86252007721440, 290554810730976, 86252007721440, 8863091168, 154352942057952, 8863091168, 154352942057952, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 1461596418922098400480332512818656909415735646626, 1461507212538480583425360059303781806537148750242, 1461507212538480583425379402190682616898782255522, 265783407324241994635944827399191121606148642937707463482596690906925202020431751154574505858285599172, 51067300088288, 282409062914737679354124916852056426506184349900845129873882928690140793970324053595987275387857719844, 51067300088288, 83983929444832, 281483705584096, 83983929444832, 8728873440, 149817188157920, 8728873440, 149817188157920, 8728873440, 281483705584096, 8728873440, 281483705584096, 8728873440, 282409062914737679354124916852056426506184349903754476920598163235623999791825155008791890207754080804, 11507228424194451206351019023039263127533283747, 86252007721440, 290554810730976, 86252007721440, 8594655712, 149817188157920, 8594655712, 149817188157920, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 52201305672160, 37660490467425, 52201305672160, 37660490467425, 86251806394848, 290554810730976, 86251806394848, 8863091168, 154352807840224, 8863091168, 154352807840224, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 265783407324241994635944827399191121606148642937707463525949339572868733407577187476602920625911527876, 52201305672160, 52201305672160, 86251806394848, 290554810730976, 86251806394848, 8863091168, 154352807840224, 8863091168, 154352807840224, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 265783407324241994635944827399191121606148642937707463525949339572868733407577187476602920625911527876] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_14 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨3, 1, false⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [265783407324362844184192764436707262067272322618928033760363760662637854743290679683421168160701674244, 574228609370592, 105438906063949064503574939516963260931740825534957748011266091957259310441302616689025577887200004, 265792024279762565116150339279884493939199149066668175148185010821841653355950946162733190805710697220, 304935685084730081452079659553639456680891665114369546505697037652422371963421164017868075572657092, 265783407324362799927767063419316865183280757793455931527996532667628757510255328628447453762650370820, 86045849291232, 290554810730976, 86045849291232, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 574228609370592, 97320910291060870552577929759514207084318515453328651684100852478209261547912253819626033420169988, 291962731840096982364696693457510756471275361680589228946264999914006115548103409120734841579780228, 81647668562400, 290554810730976, 81647668562400, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 572029653223904, 97320910291060870552577929759514207084318515453328651684100852478209261547912253819626033420169988, 291962731840096982364696693457510756471275361680589228946264999914006115548103409120734841579780228, 81647668562400, 290554810730976, 81647668562400, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 572029653223904, 265783407324362786097634031851382366157033393788359788079492082832161427313610639267628781038559294212, 81647400126944, 290554810730976, 81647400126944, 290554810730976, 149817188157920, 290554810730976, 149817188157920, 9079565584864, 290554810730976, 290554810730976, 290554810730976, 9079565584864, 45363717736928, 1461680397196797010129326214897700193236553882018, 45363717736928, 1462216660428992926207682831623037784304643004834, 81647601453536, 290554810730976, 81647601453536, 290554810730976, 154215368886752, 290554810730976, 154215368886752, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 265799627475796019048683373518995713911825477452024455085589783605196154291679658348967786622480284100, 45363717736928, 45363717736928, 81647601453536, 290554810730976, 81647601453536, 290554810730976, 154215368886752, 290554810730976, 154215368886752, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 81647400126944, 290554810730976, 81647400126944, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079565584864, 290554810730976, 290554810730976, 290554810730976, 9079565584864] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_1_15 : checkTree 3 ((baseTable 0 1 1).set 2 1 ⟨3, 1, true⟩) 102 ⟨2, [0, 0, 1], 1, []⟩ 5 [265751093741069849903969628955447899257234004258296899433929587261822384517897096623799897640754259813, 1461551814199018829399767798421969011063156399522, 37660490467425, 37660490467425, 86252007721440, 290554810730976, 86252007721440, 8863091168, 145144532175328, 8863091168, 145144532175328, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 1461596415859557075374175537540156215589164046754, 1461507212538480583425360059303781806537148750242, 1461507212538480583425379402190682616898782255522, 265783407324241994635944827399191121606148642937707463482596690906925202020431751154574505858285599172, 282392842763062805396738711853839345015064850475415316293034184577993486975832443103965758775446131236, 74912958515680, 290554676513248, 74912958515680, 8728873440, 140746217228768, 8728873440, 140746217228768, 8728873440, 290554676513248, 8728873440, 290554676513248, 8728873440, 282392842763062805396738711853839345015064850478324663339749419123476692797333544516770373595342492196, 11507228429521768065617355821581978507587660195, 72645148674528, 290554810730976, 72645148674528, 8594655712, 140746217228768, 8594655712, 140746217228768, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 37660490467425, 37660490467425, 81716320930272, 290554810730976, 81716320930272, 8863091168, 145144397957600, 8863091168, 145144397957600, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 265783407324241994635944827399191121606148642937707463525949339572868733407577187476602920625911527876, 81716320930272, 290554810730976, 81716320930272, 8863091168, 145144397957600, 8863091168, 145144397957600, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 265783407324241994635944827399191121606148642937707463525949339572868733407577187476602920625911527876] = some [] := by
  decide +kernel

private theorem solve_0_1_1 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 1)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 1) (q1 := 2) (a1 := 1) (rem1 := 102) (cur1 := ⟨2, [0, 0, 1], 1, []⟩) (step1 := 5) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_1_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_1_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_0 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨0, 0, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [8563507998120651787366428860618958746413980066] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_1 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨0, 0, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464356481867301412544502661532554521288863930786] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_2 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨0, 1, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [14272520589551270116778542327313640854081526690] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_3 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨0, 1, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464356154558199730466509840439122332718281546146, 1464356176378806509271690018958450334928020200354, 1464356220020020066882050375997106339347497508258, 1464356132737592951661329662214942235687895718306, 1464356307302447182102771090074418348186452122018, 39618995554401, 39618995554401, 39584633718881, 39653353195617, 39653353195617, 39653353195617, 39584633718881, 39722074769505, 39653353195617, 39722074769505, 39653353195617, 39868105763297, 39868105763297, 1464356481867301412544212518229042365864361351586, 1464356307281262530107223228800389577748404787618, 11774838382179841909172385832431749912265228707, 1464356307281345607173872436099503416063848110498, 39582553341985, 39653420304481, 39582553341985, 39653420304481, 39582553341985, 39724291461281, 39582553341985, 39724291461281, 39582553341985, 39866025386401, 39866025386401, 1464356830997009873427095374538290401220179818914, 11774838382179841909191728719332560273898733987, 39582553341985, 39653420304481, 39582553341985, 39653420304481, 39582553341985, 39724291461281, 39582553341985, 39724291461281, 39582553341985, 39866025386401, 39866025386401, 1464357529256426795192861087156786471931816728994, 1462931678061619258047733987047641862726990485922, 1462931678061951566314330816244097215988763777442, 1461682836331498467951598474413739614267975457186, 265750967021617314499175682752139188333409686778175578701427336973878131178466541098127994352861541124, 1461861242294415946003118076945742214207116474786, 1462931678066603882046686424994472161653589858722] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_4 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨1, 0, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [25690545772412506775602769260703005069416619426] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_5 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨1, 0, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464357529256426795193093201799596196271418792354] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_6 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨1, 1, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [48526596138134980093251223127481733500086802850] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_7 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨1, 1, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464356154537015078471270256425075227418768202146, 1464534887828889581470598933584971618378719451554, 1464356176357704934343098433313085767296348085154, 1464356154558199649653784075889497987303452203426, 1464356176378806428775876904465883339887366658978, 74801150951457, 74803367643233, 74801150951457, 74803367643233, 74801150951457, 1464356830997009802438661761757443917404800317858, 74801150951457, 46028913675635989580919068515465717706152503715, 46028913675635989580996440063068959152694929827, 1464356219999084646086754787089106847051507850658, 1465071153102779714286393533829309671997856307618, 1464356307281844069574067494641149006561827379618, 1464356132737592870532000733503525600505673832866, 1461680392423539241771708623552515522201748789666, 1461501637330913302837325507598165697268422826402, 1461859147516165180706091739506865347135074761122, 1461501637330913302837325507598165697268422826402, 1462216657701417058574857971415564997001726679458, 46028913680790661950901273964093354513348452771, 46028913675551614435027285845593304316686369187, 363122376837600, 290554810730976, 363122376837600, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 46028913686107594216450541107379006701729522083] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_8 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨2, 0, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [94198696869579926728548130861039190361427171746] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_9 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨2, 0, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464356132737592951661639148110207296294678976930] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_10 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨2, 1, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [185542898332469819999141946328154104084107917730] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_11 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨2, 1, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [1464356132737592951661639148110207296294678976930] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_12 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨3, 0, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [368231301258249606540329577262383931529469385122] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_13 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨3, 0, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [493152800340355611003444616353388846231033216485973132312116941581842425570278213373376068545327845924, 365733616413777941818854814728496792933445150627, 365733616413777941818859659894954961400583424931, 66439769274257944515650211869622038848682209864183913126310926270656913314489260171168089479899558469, 66439769274257944515650211869622038848682209864274830221520774776277864783526417575172043569617744453, 66439769274257944515650211869622038848682209864274830222875545087463900511341532099688570987121521221, 365733616413777941818927492225369319940519388067, 1978658307634536437343529631093544991039956491992290361622019866666456950943156454709660673155881810684598497952949090100946175117601082675622752956162484896107205353721027622, 365733616413777941819004863772972561387053409187, 544335603436000, 365555211813490510967745050586174228234461272482, 544335603436000, 508051753273824, 290348652300768, 508051753273824, 508051753273824, 435484052949472, 435484321384928, 435484052949472, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 365733616413944095952457945908543001593746302371, 544335603436000, 544335603436000, 508051753273824, 290348652300768, 508051753273824, 508051753273824, 435484052949472, 435484321384928, 435484052949472, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 365733616414276404219054699547134628941196691875, 435553175079392, 9131526624, 435553175079392, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_14 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨3, 1, false⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [132907923813682560075222912397671509287678051109115462533821751657214337202297824540127040998618428164, 132907923813675951115651560467372241278268368157378427151495855611356182726360312069470963053807855108, 132907923813678783526896425580357641853729660849752632958588249782077216261792367176022108466049171204, 132907923813675006978569938763043774419781270593253691882465057553608019456800318291465307511060427524, 132907923813682560075222912397671509287678051106251574034711442015593325613280268515510551853039350532, 132907923813795856525017516917087532306105353429308954522758010997159485081832438962714285052019077892, 291447929047520, 730932017665050084050120312454633883125184256418, 291447929047520, 292547474229728, 290348652300768, 292547474229728, 292547474229728, 294746564594144, 294746833029600, 294746564594144, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 132907923813795856525017516917087532306105353431854633188633841789711495383181377651262275403644924676, 291447929047520, 291447929047520, 292547474229728, 290348652300768, 292547474229728, 292547474229728, 294746564594144, 294746833029600, 294746564594144, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 132907923813675006978569938763043774419781270596163038929180292745096031229770533935520153627204252420, 294815686724064, 290555079166432, 294815686724064, 290555079166432, 290555079166432, 290555079166432, 290555079166432, 290555079166432] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2_15 : checkTree 3 ((baseTable 0 1 2).set 3 1 ⟨3, 1, true⟩) 102 ⟨3, [0, 0, 1], 1, []⟩ 5 [268898052637889362199852833742574968439710238859908379855629044018116147644529081498704711624428278308, 731110419543078579533722368889959588370022410147, 731110419543078579533727214056417756837160684451, 132877511029541423593096155114349458485592243395702762470997853816046774131613906716123226164805284421, 132877511029541423593096155114349458485592243395793679566207702321667725600651064120127180254523470405, 132877511029541423593096155114349458485592243395793679566207702341855375786634473939853749982531203653, 731110419543078579533795197502559569404775146403, 1978658307634536437343529631093544991039956491992290361622019866666456950943156454709660673155881810684598497952949090100946175117601082675622752956162484896107205353721027622, 731110419543078579533872569050162810851309167523, 114358657790543304473612058051608215497089244578, 72645148674528, 8873675590112, 72645148674528, 72645148674528, 217780750649824, 217780817758688, 217780750649824, 77314132448, 8873675590112, 77314132448, 8873675590112, 77314132448, 731110419543244733667325500070005797030323561891, 72645148674528, 8873675590112, 72645148674528, 72645148674528, 217780750649824, 217780817758688, 217780750649824, 77314132448, 8873675590112, 77314132448, 8873675590112, 77314132448, 731110419543577041933922253708597424377773951395, 145282105346528, 9131526624, 145282105346528, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

private theorem solve_0_1_2 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 2)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 2) (q1 := 3) (a1 := 1) (rem1 := 102) (cur1 := ⟨3, [0, 0, 1], 1, []⟩) (step1 := 5) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_2_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_2_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_0 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 0, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_1 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 0, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [145981365194715179126654310487015194338644540159662711044156589204996299767480860273682974296008741, 145981365194715179126654311115936839561597339419452843865298922059433866527919172776344949775679781, 32078680625261880627239962284127814376757091751078737692195685749415435980360364170884188086230961749779844522166619631258590357502592092207177544106008250499399017978919, 282393096202932725302321992010758841043504976245541567230504502768023817018119153054828951084127146532, 26201135451843916001640837336806061275857478491771672621977775892822521120718517767245280343396295447792563637812386453755168373766506122312149721190927090582684142616827227962367648632428046375041101139510205430128516944874539915991712504291309527330680878933717639767900112829439333531457058140986538903156117216658163867381800067834823893353788029017404794856579818285961514, 282393286282834693162969295596291384757886656510365992151254202260932354294607450834244016745412042020, 282395123721892084546995212679524463908838718964652054230513260784421062447411438872160461056616616484, 282396834440994689099514997680061887602486381667985903437321018868351003454023094957178436091735186724, 69576771379183008211035528450460993759715238630185603299520371095041520115743792451230488704164320663351211113340122255784884088865897633182110587017685127104145916198378534, 32078680625261880627239962284127814376757091751078737692195685749415435980360366203941578764728280224998996767714957627897166025705220639312593690529416257128944311622695, 26201135451843916001640837336806061275857478491771672621977775892822521120718517767245280343396295447792563637812386453755168373766506122312149721190927090582684142616827227962367648632428046375041101139510204941167749618125445436138010697684647066103378874090413172682866465843827604138784713620476041747494506106067391407983921150869632449269984386822826702541905531953221930, 472541914655058258789627028590114585992490640028300795224311902830844778482465921643452564362218018495728181861384728894802470725272819557439104665949897804174656047691662236431381637258096659359649150118033759013925460900141798304050044412402631704576201638761, 282393096202932725302321992010758841043504976248450914233867088646301763315850855031872240528397095460, 472541914656516886946819141369378261600366505462375812279769547586017130064134526924415513893216627535596249646772076457345204756649792325668740721583488964699067249565363446112370728151226127205742439805322601409636416740668394276922152017768776466433076922761, 68935648092638795464561839991892486836653331041736177673670137999632927941520901513851119181273573, 3201491998481280926669090456827455100323767876368674496560480327916803895690680021146036838125130157097854853126105666385763937396012449170037929306198054387266405791620352929920663853009091157299778257631056801656973304280997916843260930217075878206709673702226871859136971821426585835144165060352034605946264418512957166480028874791220179164497468822755100320758289600811, 145981365194715179126660321929740783730676025406533139412732205306168943293441132054223171081748773, 68935648092638795464561839991892486836653331041736166835507971513750081155161821006747427274791397, 68935648092638795464561839991892486836653331087194716472588766095651811012985210227628516010138085, 145981365194715179126653451589688368192771700066554607933264283603144083458360378722999910583006501, 26201135451843916001640837336806061275857478491771690129278540848952453738206326426842912541314896330144244564119780469925569597092886362497656336721812356223856735662390540800990111408672551808887652486421799167148738553820452260511102374017599816145735643907670104530484259910115553449278369611723640858725375896836224397332786540315555273988830099226213665678092814692127018, 72990685981144898199108639012198745929219380360958359606575908369506056945778132792484931172344837, 72990685981144898199112073762931061439241282463498591282292304797980448741135299019899559010673669, 282394870282022164641411108182438834331598840835597544049986774028933185791131932515213885744335213092, 282392842763062805396738711853839345015064850478142829149329717590201148198975430089993746737338700324, 32078680625261880627239962284127814382435519284638166524612277998540471404998448037880260530368901123805007274581422323319831938979335554438633232975878018847742221769767, 137871292197242541952077247388050829783957693571081231719991538862604671553921566648148352784443237, 282392842763062805396738711853839345015064850478142829149329717590201148198975430089993746737338700324] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_2 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 1, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_3 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 1, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [267859840193964464254131564352664027350999370047361459307387735739067009657478003316621504856334193188, 137871290263649813197874829377640090687236081877744851890776808687185710933523429371650448972503621, 12845278235181927831414213604533892900308913059, 12845278245649638229214616634794435230841473955, 12845278235348081964712911544678484115869436835, 12845278235680390865134757513331623541320453027, 12845278235680390231309438509678933720349019043, 12845278245649638229214616634794435230841473955, 12845278236345006764503399134044543901189311395, 12845278237674239830890432577949042363608599459, 12845278235680428260827747588015882278738889635, 12845278240332705963665349491508783042468809635, 12845278245649638229214616634794435230841473955, 282395123721892084546995212679524463908838718964652054230513260784421062447411438872160461056616616484, 7446115018805182963688482247314431338727380779235194519995902625645826407709586757146666296117372711388821168725472359450569596751966518032404494167812051823206079237964240154176225547708800636342025897741835379264245008463346947597814586716634681966593119702761, 275742580527299595780415291787211560354502060748352179734084519258819393127450513653555048106471045, 275742580527299595780422161288688986817411589391958758768423554530087464414765184617464250443542149, 282394870282022164641411108182438834331598840832870031192336470735820964119148945734259224956950467108, 282392842763062805396738711853839345015064850475415316291679414297088926526992443309039085949953954340, 249081520052720181906560410571328913993193789330737681096854481598882023028790877516283987749914677760034919749687015892381120413084493355899592636784833071042131932374055, 249081520052720181906560410571328913996033003118836299203469768348647233326867034064040584839572113295506883506976436734845364215215828093918203467511023248789487091641511, 282392842763062805396738711853839345015064850475415316291679414297088926526992443309039085949953954340, 267859840193964464254130685915160958826881444833858701451325051766833932076425434788386587452572881444, 137871292318092102805824554545458564780657953034478879503622060117857319640937240038677372115920933, 12845278245669109342443793681851833896061404067, 12845278235347432927615266134675322847206082467, 69576771379183008211035528363052034339964842015030446766168603487701221548521575668556090535626975453736925870659610421009081052559319238931795120857493563339591425622531110, 12845278235680390231319109953129338901165771683, 12845278245669109342443793681851833896061404067, 12845278236346304838727704284402081980966278051, 12845278237678134053544061810734813459165488035, 12845278245669109342443793681851833896061404067, 12845278240341792483177456883309118516007060387, 265783407324241935627376786394575218425501221154387766224371104011348633774019181851175366176530944548, 12845278245669109342443793681851833896061404067, 30931514087135767885790887542085358284177137918983560197119776401871428608841410275371425739369179321433202403451731337903091160600716162706877783504042727777123865914465318, 282392842515562936116115510618436814340370584318605049781465947743946180716036722084032781539430791620, 2071407208302122830763227807840839868814799196631136887665716793965921232546848558502264091558242008435281635746614855069033870850996798814892121746861950146592966758823353382, 30931396149010424764082009428750551024943207737725818123668940867538195660968166105523225869041325532721316801828848259789307748948677086514367296150720819331171044916190246, 275742580527299595780416150579707714436717166770240709430617406960443726074196569835239658671354437, 12845278235014516188749670275008061392088728483, 12845278235347432927634609021576133208839587747, 12845278235014476257755460854327010588644082595, 12845278235680390231338452840030149262799276963, 12845278245669109342463136568752644257694909347, 12845278236346304838747047171302892342599783331, 12845278237678134053563404697635623820798993315, 12845278235014516188749670275008061392088728483, 12845278240341792483196799770209928877640565667, 12845278245669109342463136568752644257694909347, 137871292318092102806703421392357432324208727234255892876498805044871605752881491887487826579728421, 275742580527299595781294588082769840832875852865144708743252433290097995806034301227746738907951685] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_4 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 0, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [23014456859012306320990163462478378611585866146, 23014457008218145044895169511242516637944929698, 23014459756729352343913969131530587983175507362, 23014456178447567408510835622811557761236621730, 23014456839073886384216425368921272707380697506, 23014456157179919475952181656350644796751108514, 23014457520967853292480669081491900618010294690, 23014457009547373040680085384146323698225274274, 23014459735461704411355315165069675018689994146, 23014459731474026762253568687505261321364987298, 23014462463037572044412290015352186661208382882, 23014456158509147471737097529254451857031453090, 73126185011680, 23549676955612502321315111887108190062880251298, 73126185011680, 360684989196641, 360684989196641, 72645148674528, 86252007721440, 72645148674528, 70377338833376, 74912958515680, 70377338833376, 74912958515680, 72645148674528, 81647668562400, 86252007721440, 81647668562400, 70377338833376, 290314296762657, 290314296762657, 77043262294496, 86045513746912, 77043262294496, 74775519562208, 74912958515680, 86251672177120, 74912958515680, 77180701247968, 86045513746912, 86251672177120, 86045513746912, 74912958515680, 22836050216859403553016964409525090363355716002, 77043262294496, 86045513746912, 77043262294496, 74775519562208, 74912958515680, 86251672177120, 74912958515680, 77180701247968, 86045513746912, 86251672177120, 86045513746912, 74912958515680, 22880651877397648259769267596204434875961335202, 81922479360480, 22836050216859403552726822212817579361426233762, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_5 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 0, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [398675109006424366594140062068643631235359227541975554177834674265490359425994121906920023705671596484] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_6 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 1, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [73126185011680, 45672100412440693409886701829943075188769839522, 73126185011680, 79210012477793, 79210012477793, 72645148674528, 86252007721440, 72645148674528, 70377338833376, 74912958515680, 70377338833376, 74912958515680, 72645148674528, 81647668562400, 86252007721440, 81647668562400, 70377338833376, 8839320043553, 8839320043553, 77043262294496, 86045513746912, 77043262294496, 74775519562208, 74912958515680, 86251672177120, 74912958515680, 77180701247968, 86045513746912, 86251672177120, 86045513746912, 74912958515680, 72610788936160, 10997242916722250839388602244746978897983385526526078547573790495683462790872411185077842018528433010396427714988876316730870710601428537904821493047808814797056273721729571948678006699449594210401424339334055851898000785353244451556294508526527811300766171064353227997540681006151198367528462708976589196515110370363711663649362709304700124873131186208140025650487665172838384044185511912566409930755688892886351879436154466882706468521775648827156781039097523613371329201547561341186703471110391137058766749384879083982091054315841758779235689112364657837305039634050178621114761567416491975692671194613977432447416050064280106867225102927361350221109806, 72610788936160, 275746542458830361995395577626483424878076168460166774877225440530229075913208756950827000117899845, 77043329403360, 70652216740320, 77043329403360, 70377338833376, 81510229608928, 70377338833376, 81510229608928, 86252007721440, 70652216740320, 86252007721440, 70652216740320, 70377338833376, 77043262294496, 86045513746912, 77043262294496, 74775519562208, 74912958515680, 86251672177120, 74912958515680, 77180701247968, 86045513746912, 86251672177120, 86045513746912, 74912958515680, 275746540525237618834145112873947107762295898479677678457819858713105994032343163666785907439088197, 72645148674528, 86252007721440, 72645148674528, 72645148674528, 77112048880096, 86252007721440, 77112048880096, 72645148674528, 72851307104736, 86252007721440, 72851307104736, 72645148674528, 81922479360480, 8839320043553, 8839320043553, 85839690861024, 86252007721440, 85839690861024, 86252007721440, 85908410337760, 86252007721440, 85908410337760, 86252007721440, 86045849291232, 86252007721440, 86045849291232, 86252007721440, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_7 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 1, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [79210280921441, 79210012477793, 79210012477793, 79210012477793, 79210280921441, 79210280921441, 79210213812577, 79210012477793, 79210213812577, 79210280921441, 79210012477793, 79210012477793, 79210012477793, 79210280921441, 1046199806413757721291254084594871978834843688155977183117832388746838367539566221257720692360901669, 2092399581648332226804328661177723208960128812576584942614992189549438231686907424274636706765110853, 79210280921441, 79210213812577, 79210012477793, 79210213812577, 47099353529071834159807623881240912700153825699, 72645148674528, 508052155927008, 72645148674528, 72645148674528, 77043262294496, 217780817758688, 77043262294496, 72645148674528, 81441443023328, 508052155927008, 81441443023328, 70446058310112, 47099353528739487864001065097885179675818363299, 72645148674528, 508052155927008, 72645148674528, 72645148674528, 77043262294496, 217780817758688, 77043262294496, 72645148674528, 81441443023328, 508052155927008, 81441443023328, 70446058310112, 47099353529051026943163452752371507294981065123, 47099353539041044128502770188001130790790400419, 47099353529736412663791552687251239461138237859, 217849403017696, 145281971128800, 217849403017696, 145281702693344, 145281702693344, 145281971128800, 145281702693344, 145281702693344, 145281836911072, 145281836911072, 145281836911072, 145281702693344, 47099353531044876542744427931103626865620814243, 47099353539041044128502770188001130790790400419, 47099353533724111862953503044715478602417736099, 1046199790824166229553675245086128487816993179916484051651483219040765625153770238619913838909329541, 363122376837600, 290554810730976, 363122376837600, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 47099353539041044128502770188001130790790400419] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_8 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 0, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [91522607445756175892527830974557297178517199266, 290314296762657, 360684989196641, 290314296762657, 360684989196641, 290314296762657, 275748522457828805774117864284209659926808141390104113070738279090592516085530491795770943705494085, 275748520524236062612867399531673342811027871409615016651332697273469434204664898511729851026682437, 290314296762657, 290314296762657, 290314296762657, 290314296762657, 91388803123770830877583621606880900613267283362, 143013892852192, 156208435038688, 143013892852192, 143013892852192, 147412006472160, 147412073581024, 147412006472160, 147412006472160, 156208233712096, 156208435038688, 156208233712096, 143013892852192, 92057828052779861427239598658850535269244885410, 143013892852192, 156208435038688, 143013892852192, 143013892852192, 147412006472160, 147412073581024, 147412006472160, 147412006472160, 156208233712096, 156208435038688, 156208233712096, 143013892852192, 91344200803603191994916217388709289436120111522, 145282105346528, 140746619881952, 145282105346528, 145282105346528, 154215637322208, 154353076275680, 154215637322208, 140746619881952] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_9 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 0, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [184115306274018920761690655252432781739705803235] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_10 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 1, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [182733003906095990306300510147246599472411598242, 143013892852192, 156208435038688, 143013892852192, 143013892852192, 147412006472160, 147412073581024, 147412006472160, 147412006472160, 156208233712096, 156208435038688, 156208233712096, 143013892852192, 2815208608941454542145100114833047331147428300081729450200309017089283399406337031482191916083482791902173039837153284854765583291062843911370005852222429409820375115583118181572901712023899527598992159074205715247109166210570608738578641866338579887130166593450307107944130293383227642114074916441883181310957379570905612016724761309856218332116827486206676126278128235744419195598616381508716578072721534825088527886168188504573507920560227969299705799081732385901628611532872639299521961928382765240762730658547005096022605513984692961819003344582017443009957760653178855007977208320094046823942182921383083465318767073430932022464539423052177864131811886, 154352606513632, 154352942057952, 154352606513632, 154352942057952, 154215234669024, 154352942057952, 154215234669024, 154215234669024, 154352807840224, 154352942057952, 154352807840224, 154352942057952, 143013892852192, 156208435038688, 143013892852192, 143013892852192, 147412006472160, 147412073581024, 147412006472160, 147412006472160, 156208233712096, 156208435038688, 156208233712096, 143013892852192, 16641875741928918598441933800213912047250555367663905373215421239486110274985491956626804112108473188, 143013892852192, 145281971128800, 143013892852192, 140746083011040, 140746217228768, 140746083011040, 140746217228768, 140746217228768, 145281836911072, 145281836911072, 145281836911072, 140746083011040, 145282105346528, 140746619881952, 145282105346528, 145282105346528, 154215637322208, 154353076275680, 154215637322208, 140746619881952] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_11 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 1, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [184115654723162647802677241748030791870354334179] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_12 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 0, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_13 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 0, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_14 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 1, false⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_15 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 1, true⟩) 101 ⟨3, [], 1, [1, 1, 1]⟩ 6 [558887340512] = some [] := by
  decide +kernel

private theorem solve_0_1_3 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 3) (q1 := 3) (a1 := 1) (rem1 := 101) (cur1 := ⟨3, [], 1, [1, 1, 1]⟩) (step1 := 6) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_3_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_1_0_0 : checkTree 4 (baseTable 1 0 0) 107 startPos 0 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_0 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 0, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [574503453723104] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_1 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 0, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [1461596415689447448768746589210334639930076037603] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_2 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 1, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [574503453723104] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_3 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 1, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_4 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 0, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [576702510533088] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_5 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 0, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_6 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 1, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [576702510533088] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_7 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 1, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [265783407324243882911907990298147970559631235670119628938687261655727140700640365878094949614472082180, 1462934465675714803745386655399432666719699638690, 265783407324245771186071234350820668984908382227623765319315942407111471433076153369901662722142437124, 1461507217983008838793706625630164755234870565282, 576221474195936, 265783407324241994637745625970996761143131008551467653690527810062402279291809095897974322367062815492, 576221474195936, 571754641099232, 571892214270432, 1461507217961741190861147971663703842270385052066, 571892214270432, 97320910292831127581058313721749062936746978328181795385811040149825243377345583921679608307725060, 291962731843401462150812346953504257364760698835872491238515321101349607209961626948166748817784580, 83640264952288, 290554810730976, 83640264952288, 8804687677920, 149679749204448, 290554810730976, 149679749204448, 8804687677920, 290554810730976, 290554810730976, 290554810730976, 8804687677920, 265783407324362844184192434740886716710039687021035923633203080197447905474229329956502249864385737476, 1461507217983008838793706625630164755234870565282, 265783407324241994637745186322914489475241627285854052913293825448182945763887185941572950499189273348, 51173900519636599227525940566175921277657187376315769919534960678449460327679749774373424313245308238241640699228891267376423512607435388756447021451169446502606450217153677499151762908515806061785485005810097204077498939785780890233436709393463566477979091112001171479207711806562583353479063096766628453590484154732870550281342428495443278191409444911921149835639696422699, 83640264952288, 290554810730976, 83640264952288, 8804687677920, 149679749204448, 290554810730976, 149679749204448, 8804687677920, 290554810730976, 290554810730976, 290554810730976, 8804687677920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_8 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 0, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [572304531130848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_9 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 0, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [576187517110752, 1461596415668350741310561062359225751496946745827, 576187517110752, 265751220461005753993829038824317256017160829254141866735554266710039513100153328857399044583949102597, 571823763229152, 572029787441632, 571823763229152, 1461507217961741190861147971663703842270385052066, 571892348488160, 572029787441632, 571892348488160, 282360655652323859374720315775989799728435406586390606183613235446395762293147737900875689036543388613, 79654870845920, 290554810730976, 79654870845920, 8804956113376, 149679883422176, 290554810730976, 149679883422176, 8804956113376, 290554810730976, 290554810730976, 290554810730976, 8804956113376, 572029787441632, 1461596415678818431742864249703605486726399677923, 572029787441632, 488421460994649976970710816934778498532510358465968722870978789950619449975962554146756547081962407621, 79654870845920, 290554810730976, 79654870845920, 8804956113376, 149679883422176, 290554810730976, 149679883422176, 8804956113376, 290554810730976, 290554810730976, 290554810730976, 8804956113376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_10 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 1, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [572304531130848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_11 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 1, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [97320910292831127581058313721749063131942283964346021257109056343344016366945970404632539034759940, 291962731843401462150812346953504257559813004248127439288662203217070930549020181646150483258572548, 551485160578754158249126678266815253934631402135609079167151442206714596388018875611413757980521220, 1038216434862208450472860463563702014687078972798410510074852032309127638645415159196726676081914437, 290348652300768, 290554810730976, 290348652300768, 290554810730976, 290417505995232, 290554810730976, 290417505995232, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 2108619732968210641501211674865387073570137481387809067839107180279275816546482845821801610487214852, 2076306149788512811057953326762567897312569219244016287991970656849299809214188840378174081575465541, 83640264952288, 290554810730976, 83640264952288, 8804687677920, 149679749204448, 290554810730976, 149679749204448, 8804687677920, 290554810730976, 290554810730976, 290554810730976, 8804687677920, 4184799162934116273470436306276958591399712921086944642559602995241322656398185856013564165314786052, 1070530018041966096240601261464402594782422855839994827549761784401849212291803655470681236525232900, 2108619732968270341574586172279579077141766761316796149325849483207053763249480072950379958367367940, 431086274873824, 290554810730976, 431086274873824, 290554810730976, 290417505995232, 290554810730976, 290417505995232, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 149611029727712, 149817188157920, 149611029727712, 149542310250976, 149679749204448, 149817188157920, 149679749204448, 149679749204448, 149817188157920, 149817188157920, 149817188157920, 149679749204448, 8873407154656, 9079565584864, 8873407154656, 8804687677920, 149679749204448, 9079565584864, 149679749204448, 8804687677920, 9079565584864, 9079565584864, 9079565584864, 8804687677920, 33251311180870641596884077175029921143872784091614547814871049204482941538591738515925425347079910148, 33218935722611754430795465746279040733141405270160937516561120920800246274342540932758696127007362437, 290348652300768, 290554810730976, 290348652300768, 290554810730976, 290417505995232, 290554810730976, 290417505995232, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 66437805115254270909713555563728376999745610915912846933776852868596844005879720152806271826084537989] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_12 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 0, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_13 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 0, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [1461596415689467893476774525164921084529287906787] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_14 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 1, false⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_15 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 1, true⟩) 103 ⟨1, [0, 1], 1, []⟩ 4 [85804962023904, 354088120756577, 85804962023904, 354088120756577, 83640264952288, 83984264989152, 83640264952288, 83640264952288, 83709118646752, 83984264989152, 83709118646752, 83640264952288, 83846691817952, 83984264989152, 83846691817952, 83640264952288, 290829688637920, 85804962023904, 283717229093217, 85804962023904, 283717229093217, 83640264952288, 83984264989152, 83640264952288, 83640264952288, 83709118646752, 83984264989152, 83709118646752, 83640264952288, 83846691817952, 83984264989152, 83846691817952, 83640264952288, 265799623515798081054442861461232670445896795195103067541527664569941472998258955464357488710878706116, 16658095707978888284936390092739011560132949983119440263989784339057190394188305010008999196300097988, 508017829743072, 469219808793067172204750668955621712545155182518698988177397395983456359741921808924919384149626677357633646462946995344816987793243086217473680820520270949661574777430321867012113638678532546442033634937561387142503556673738706398483632227396507072991240076838761, 508017829743072, 91388802443029882866704208122140090680396257187, 435484388493792, 290554810730976, 435484388493792, 290554810730976, 290417371777504, 290554810730976, 290417371777504, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 151775726799328, 151775726799328, 154009143347680, 149817456593376, 154009143347680, 149542310250976, 149679749204448, 149817456593376, 149679749204448, 149679749204448, 149817456593376, 149817456593376, 149817456593376, 149679749204448, 182733003225355042295421134441581768234533955491, 8873407154656, 9079565584864, 8873407154656, 8804687677920, 149679749204448, 9079565584864, 149679749204448, 8804687677920, 9079565584864, 9079565584864, 9079565584864, 8804687677920, 290829688637920, 290829688637920, 290829688637920, 9354443491808] = some [] := by
  decide +kernel

private theorem solve_1_0_1 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 0 1)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 0 1) (q1 := 1) (a1 := 1) (rem1 := 103) (cur1 := ⟨1, [0, 1], 1, []⟩) (step1 := 4) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_0_1_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_2 : checkTree 4 (baseTable 1 0 2) 107 startPos 0 [565192467941856, 1461864025121151791382348477326858099428379591139, 565192467941856, 265783407324243882917339402572807689643305968769445871975796724827561534756218353760814531801384170244, 265783407324245771191530783459149291195767471979406279704092760132362323224059540141706588681828499204, 265783407324249547739913545231832494300690383065843068395858076063424987540027670071159623945862460164, 265783407324241994643148021686466088090844560892969491012327444363431724464270670326932566545856148228, 265783407324249547739913545231832494300691527067651389573779132214724035932966325855262940164113249028, 265783407324241994643148021686466088090844560892969491012327444201930522976403391769120008721794282244, 265783407324362844191396398412328587448374664987457872674361404242315276884560959237569485815547114244, 97320910298495955585734165887445969491598231675302708255783225846290934185673863306399017263641348, 291962731847178015992244790462267446946799159454041825453815125990426539681290805513126427660333828, 91522258975500889867906899329545675609227657635, 23014456837910807412519240093312799293988689827, 4433748951073, 45850507033492097269698471673173218682523114403, 4433748951073, 91522607424644616908893523604219664434869834659, 182866808206969776337610449923661341989007532963, 365555209771630155270207713791219090122005042083, 730932012900941177578792488724242861331222664099, 265882752040042480690309073072312829681224124211012662892171891713181654047711220544583576202119663109, 23014456837921192006313681296173101733189556131, 4433748951073, 45850507033502481863492912876033521121723980707, 4433748951073, 91522607424644616908970895151822905881403855779, 182866808206969776337687821471264583435541554083, 131788731406660754409992995905682648293619900224050565559667287649849027419782893501030817865937221, 365555209771630155270285085338822331568539063203, 730932012900941177578869860271846102777756685219, 567425850935776, 1461864025121651226389023656289477498078922539491, 567425850935776, 265783407324241994643148021686466088090844560895878838059042679393418534749373607413174854837938107140, 571892616923616, 562959084947936, 571892616923616, 97320910292831133011591506862641312106802604250635985796320696830791990654985658342414945538487044, 291962731843401467609483017779064342022744074115437843257369583582918960315203726632983498550869764, 551485160578754163764072304461711009373608637682354176780749546592929804832786358606262845325914884, 1070656737975936739060448245733048103378793107835764321121577438546561247826621613786326511554605828, 2108873172836256800133024577686521880102334320425248212799226850232824056506244739191276105948672772, 431429536713184, 281758717708768, 431429536713184, 281758717708768, 281758583491040, 281758449273312, 281758583491040, 281758717708768, 281758717708768, 281758449273312, 281758717708768, 281758717708768, 2108619732968210647016157301060282829010258718725828388021914353502686212323695641897672444121133828, 74844171930080, 8863091168, 74844171930080, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 149680151857632, 9131526624, 149680151857632, 9131526624, 281758986144224, 9131526624, 281758986144224, 9131526624, 563233962854880, 1461864025131639926522527348878805181746420666851, 563233962854880, 265751980780636284726475874657056309611839796676833200885980282565267410378516828953741049368388570597] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_0 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 0, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_1 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 0, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [12845253755993649193642009381884802845974200803] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_2 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 1, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_3 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 1, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [265783407324243823925091538273394505047843838937819720671400158273792476601127160218155098115355652868, 265783407324245712242502084883385901909762222160078963352292357680996476865917269083047745611360567044, 265783407324249488848397851043530160752009262265485754001085847323501754282904276219512543467465290500, 265783407324241935634580420329945558912384384100960169067698056548913217696675172171459512767137133316, 265783407324249489194151176832728523227665446365684754799776216294026497051434311875620584610200761092, 265783407324362786104837665827003691538135736156889626993489726411838849454880918821777098693404734212, 265783407324241935634580420329945558912189141128582701749219707993192564952601445949902345613586150148, 265783407324249488848396973464714784903351611488292631846528874160265721786819887052242071337157473028, 265783407324241935634579547903256300730156446100782086602590059799595103615535637774841342580846965508, 265783407324241935634579541033754810508249908175475083856087155683739122592378916600647969168676827908, 265783407324362786104836800269815923578008053718674315629937370232220617131536866493604821880447120132, 145981366161511564213322928592235066978899565543433229410997796071760786573451083792492608327144453, 265783407324241935634579650945778654058766717666160719507538518352448835038366178006179121302507565828, 145981366161511564213707620675687493723668682631801545618363747662642016307368731024329212326696773, 145981366161511564213487796628000392763265815902080487144357710655418528904569551441963909878454085, 265783407324362786104837665827003691538327928457823696385116850612398621785209140740775698502120583940, 265783407324249488963648080558410788075861450850270164437836811206974709424990586228735270962407355140, 265783407324249489194150298395225461101269287680863044931478179258095343799956827144610237804573831940, 265783407324362786104836788248188315689670277680630574230559878246574771635469439452704730628118229764, 275742580527299594880022982820099307000546018067782587562087576756114896896062058650500942363427909, 265783407324362786104836793400314433356099990457645613920008854819470435265033646553703769180196778756, 145981366161511564213271407331058402683297131285204851865312361645515558910246967798410153050551301, 265783407324241950386721455111887923246728364303634822389974319341794108467930495405731879099675390724, 145981366161511564213322928592235066978899565713929141339857471464472324754560121024572245844321797, 145981366161511564213707620677325310483698084170017698579783292682516895894831364720505485856878085, 145981366161511564213707620675687493723668682802491677413246850119093439371162024942278441534238213, 145981366161511564213487796628000392763265816072637439602539034553876887985857432025383643159784965, 265783407324241935634579547903256300730156446100782086602590060443076453293756825778625752661093462788, 265783407324362786104836800269815923578008053718674315629937370868131597990014275814991768312690717444, 145981366161511564213322928592235066978899565623006496990977161238697524806723991963376983060958725, 265783407324241935634579650945778654058766717666160719507538518917703040245901652958523073686724096772, 145981366161511564213707620675687493723668682711530189091161854480570662446789044543909260434304517, 145981366161511564213487796628000392763265815981720344392687965101351799055652922738524294041890309] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_4 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 0, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_5 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 0, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [47099263715152108716743742955705732899067134435] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_6 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 1, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_7 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 1, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [265783407324243823925090659191875678213143966158779767598829906742445530519837212023373298334947291908, 265783407324362786104837665827003691538135736159753515492600036053459861043898474846393587838983811844, 265783407324245712213688429296782976243728048136481929884539370512106232307789747090805840444402368260, 265783407324243823925091538273394505047648643632183556445528860257598957828137559831672145184628617988, 265783407324245712242502084883385901909567169854666708404242210798880755542578210528349761876919779076, 79201344946209, 79201414154337, 79201344946209, 79201414154337, 79201344946209, 79210280921441, 79210213812577, 79201414154337, 79210213812577, 265783407324249488848396973464714784903351611491196296574793493658020358536796020243867122831980704516, 265783407324241950386722320669075691206901806815683112941331464335419929045573759964697759839154287364, 265783407324249488963648087213240356728333385634938654212021977528198713490625465520294320882317472516, 265783407324241935634580420329945558912189141131492048795934943184680576725571661593957191729729975044, 265783407324362786104836800269815923578008053721538204129047679873841628720554422518221311026026197764, 1978658307749707751789734961775451259153398309878422119076333187397063250485152884542641564562978936994537768037888631273769715928254239926824240561370656828292219194246689958, 506196327401952, 8863091168, 506196327401952, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 1978658307749707971463312472991373591242409203705153481138424918678212679573373447250252065622081510881507348197770193929342547563098205001955522134550817884299024538176218150, 224446472784352, 149679883422176, 224446472784352, 149679749204448, 149679749204448, 149679883422176, 149679749204448, 149679749204448, 149679883422176, 149679883422176, 149679883422176, 149679749204448, 83640264952288, 8863091168, 83640264952288, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 398658888854809917409077246861530869467591308384273408647113751133273790493333495694141042732885555652, 265783407324241935627377226042657490493199402085131399902283520160409073529463277148678386174864341444, 265783407324241950386721881020980317004932190339129303994765188180693207865462495290070571616699626244, 265783407324241935627377226042657490493199402085131399902283520160409073529463277148678386174864341444] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_8 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 0, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_9 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 0, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [505818840041952, 184115303530643319966301664879636666853642863075, 505818840041952, 16625655404810414688934948853339997148698313978719944250049752611969148602669298947383256116826241157, 16625655590616592352086360695565330801971699171344686586427652221624401061133470629318139535594911781, 92057827351103553398514177737967623936622204835, 92057827351103553398519022904461821200779447203, 16625655590616592352086360695565337198131474257174039936464830000923604446369917067767195055227959621, 16625655590616592352086360266116673786620481613148025771589385274540674915057806905009229145084292613, 16625655590616592352086360266116673786620481613057108676379534205088149826127602395722369795966397957, 16625655404810414688934948853339997148698313977493989569061495811274458809781740194726257648769962117, 92057827351103553398586741898008531625916502947, 16625655590616592352086360695565337198131474254263272353510758483747436030356851749895889436525754693, 92057827351103553398664113445611773072450524067, 431086409091552, 92057827351270032050670929565772723998763259299, 431086409091552, 92057827351602989354375037836749780615416514979, 281621547190752, 9131526624, 281621547190752, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_10 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 1, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_11 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 1, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [50654882564576, 92771453919902067578359243807731529144939354530, 50654882564576, 83640264952288, 281552559278560, 83640264952288, 83640264952288, 149611029727712, 431086274873824, 149611029727712, 77314132448, 281552559278560, 77314132448, 281552559278560, 77314132448, 50929760471520, 183402028133595191488983032826132816309638005155, 50929760471520, 431429536713184, 283740998112, 431429536713184, 283740998112, 283606780384, 283472562656, 283606780384, 283472562656, 283740998112, 283472562656, 283740998112, 283472562656, 50654882564576, 50654882564576, 83640264952288, 281552559278560, 83640264952288, 83640264952288, 149611029727712, 431086274873824, 149611029727712, 77314132448, 281552559278560, 77314132448, 281552559278560, 77314132448, 183402028133928148792687169431344798941180985763, 83640264952288, 8863091168, 83640264952288, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 149680151857632, 9131526624, 149680151857632, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_12 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 0, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_13 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 0, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_14 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 1, false⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_15 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 1, true⟩) 103 ⟨3, [0, 1], 1, []⟩ 4 [558887340512] = some [] := by
  decide +kernel

private theorem solve_1_0_3 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 0 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 0 3) (q1 := 3) (a1 := 1) (rem1 := 103) (cur1 := ⟨3, [0, 1], 1, []⟩) (step1 := 4) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_0_3_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_1_1_0 : checkTree 4 (baseTable 1 1 0) 107 startPos 0 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_0 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 0, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_1 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 0, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [265783407324242112653080909623068645468459262263995656150121642139896576426620405737777782594728047364, 265783407324249547732710350944557528415783548570839248938381296888640694283903264082086227370477564676, 265783407324242230670217871572480760273791811374230934085118758166876559843986172525895108810810801092, 265783407324242938773039640263546547133703329360509909641755786425355008152613606406237356812816098820, 265783407324362844184193204125043794662950744818347116577504638291459782556365898687355549105904628484, 265783407324243882910135335858843465576363722242392133121732714641194875491539740711175966541475951364, 265783407324241994635944827399178019671854821849518172517974168010919998030940265987597832082472252164, 265783407324249547732709485387369760455655866132623937574828940709022461960559211753913950557519950596, 97320910291060868753977638642423971764773572204209006820191524319260969357385443604512588563690244, 291962731840096980571372179406295740305859871659837204673318991287056911304471805493277979631384708, 89203323734955546899418858186530169930383779, 2108619732964434091430201241102113839178034463836635854173887939734722308632000118788181336911183620, 89203323734955546899418858186530169930383779, 91433404106065307272474917784332715815883252131, 182777604888390466701191806324698414675027567011, 89203323734955546899418858186530169930383779, 33218999082576874064500666548764917250806651441741588024387190485332728588366148159492657070946077189, 66437868475219390543418756366214253517410857087493495360676447976761114041442241209496348726108359173, 265783407324302419410068246377955467031276160309536161039414174978362092424124054535326700515155243780, 265783407324362844184192764476958247361541304749998463757937580792113602115396650051397723149385806596] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_2 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 1, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_3 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 1, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_4 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 0, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [1461551825088054650771400524885540911831374142754] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_5 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 0, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [5898579793396687966191580854945041509352773922, 5898601571468170906253242510919917142518307106, 527154933241108587672889629050949409171781224997201203442549169656320491646010182536242366284829124, 2798503463671533065861904811818459654560034, 519551760406105089476593666674244076923503013267295718511694635535890902439711804989278063144921796, 5586096613487860958553869595899504842807586, 91522617654227259619041687039688457232453769506, 1038216434862208580118046850718779155577510809907305285761959643281271412767607470757880589902356164, 142974162307169, 519551760406106494102117788484357875595495070992473213183646188328701815201512712150710188442577604, 142974162307169, 508052155927008, 290554810730976, 508052155927008, 8863091168, 435553040861664, 8863091168, 435553040861664, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 91522966103370986660028273535286467363102300450, 142974162307169, 142974162307169, 508052155927008, 9079834020320, 508052155927008, 8863091168, 145281971128800, 8863091168, 145281971128800, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168, 33255374138694598913076819247762908429268548341288425257309551889799844154066977197716900417877570308, 72604344387681, 33264252454071582001292303018707721354717536373079636105138536004283318072383945193047689348140760004, 72604344387681, 296945923394016, 290554810730976, 296945923394016, 290554810730976, 294815552506336, 290554810730976, 294815552506336, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 91525220155120114825979701587579150886658677026, 283719166855265, 91525133085369479247763012953658824657143372066, 283719166855265, 508052155927008, 290554810730976, 508052155927008, 8863091168, 435553040861664, 8863091168, 435553040861664, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 732180864861631475109838376392570557088463362466, 283719166855265, 283719166855265, 508052155927008, 9079834020320, 508052155927008, 8863091168, 145281971128800, 8863091168, 145281971128800, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_6 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 1, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [1461551825258195834231869756635674959620967800098] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_7 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 1, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [1461685619180643951956322166688919854430609775010, 1461507212538490968058691210216171036326579181986, 565226357918176, 97320910291060870553021052843468297282678054492246819985591256291367374217569958279262552526631684, 291962731840096982365143251292168372431349907923486689261622846824004813736584077020589722626914436, 86252007721440, 290554810730976, 86252007721440, 290554810730976, 154352942057952, 290554810730976, 154352942057952, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 565226357918176, 562958548077024, 567494167759328, 562958548077024, 567494167759328, 72645148674528, 290554810730976, 72645148674528, 8594655712, 145281702693344, 8594655712, 145281702693344, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 97320910291060869651848948029598114237994938133661353056392835120862571640166705705902280966091524, 1462394018315584507070148876757645493018452613538, 291962731839860947193562285645477949003272726813764877866443862123409590497444976557243219394902980, 1461501640058499555103404147465572378093588355490, 81647668562400, 290554810730976, 81647668562400, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 1461507212538490968058691210216171036326579181986, 97320910291060870552577970010499501353300646523758649257920981953956633653882621796181022104302340, 291962731840096982364696733708496050740257492751019226520085129389753487654073777097289830263912580, 81647668562400, 290554810730976, 81647668562400, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 1461507212538490968058691210216171036326579181986] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_8 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 0, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [564092553660896, 1461685619180643951956322166688919854430609775010, 564092553660896, 1461685619180643951956322166688919854430609775010, 565226425027040, 572029653223904, 565226425027040, 562958682294752, 567494167759328, 562958682294752, 567494167759328, 5720162985318301157135867840109021604499986850, 11440325949348185115031399222997378267096325026, 77180701247968, 290554676513248, 77180701247968, 8728873440, 145281702693344, 8728873440, 145281702693344, 8728873440, 290554676513248, 8728873440, 290554676513248, 8728873440, 572029653223904, 1461507212538490968058710553103071846688212687266, 572029653223904, 1461507212538490968058710553103071846688212687266] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_9 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 0, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [1461596415540635815550474885798286786233348692386, 12893424910204183797279510262190397650436019802628112916614506592100303721414469241715478454982973825369117281558808226101275869957133520388072940400987028862333394659647946789235237739277327935157607321769524005300241996417249082362119674461370576098840451985296053767436641727710768471728597190681911199863259623836228245377179396892804773683510070397120040736791678147114, 519171600602169245754942001392088978264663682253040712412566497197734480150596796425425119500577413, 1038216434862208565738037154789734929279768230375887464574284882182316043771600508361308816125209221, 4850287357029081957596622856696485984581426219065831157646514499117666221948731012409867645317828886153903308156206097994334807068716543877393783124649729140922437205482681339771211971074040021339904413663634661906035112171700910594958440507787193036373974647496564439060840991907554482443743052616544540660965348944330144137142857187589833268528984052925894688436679179080073748756923358350900854060639162560420627064400051343319868203660532936313025039302149017689032135525913286255895515203628055429260044, 33218999082576874064500639292034564705633178290100867639458547334143690272079830833921731071543249541, 66437868475219390543418729109483900972237383935852774975747143316640924169568691884779359527831767685, 1461596415583254188482241401030322450477763041698, 265751093741069849903969409567033271647334719095886582017581578503775337491395621436236552768149024261, 569624538647008, 1461507217961741231425967178967044690164887624098, 569624538647008, 562958548077024, 85908410337760, 435553040861664, 85908410337760, 145281971128800, 145281971128800, 435553040861664, 145281971128800, 145281971128800, 294815552506336, 435553040861664, 294815552506336, 145281971128800, 562958548077024, 85908410337760, 435553040861664, 85908410337760, 145281971128800, 145281971128800, 435553040861664, 145281971128800, 145281971128800, 294815552506336, 435553040861664, 294815552506336, 145281971128800, 299847055467515784966667068184747484868370978179127825400111181892329601501851590647276775650626413210777510744790920068936726620321734877785504425065254961983161374377458972467300952561161117894063732960038358512314618084644703784351914444562757415643262547556274432778064842516246569831354066557955342999116443605643449599179855971267306082536541555191266479882828496682, 86252007721440, 290554810730976, 86252007721440, 8594655712, 145281971128800, 8594655712, 145281971128800, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 1462394018315584507070129534018318635246495521186, 1462216657701427443207957007685144502451555064226, 81647668562400, 290554810730976, 81647668562400, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 265751093741069849903969628961740391342959187078545081150803747004652403265579087214258216081945129957, 1461507217972375055392246505950275146647130380706, 265751093741069849903969628961737115709463533647357212523280467668802987759557554481726091064975684581] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_10 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 1, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [564092553660896, 564092553660896, 565226425027040, 572029653223904, 565226425027040, 562958682294752, 567494167759328, 562958682294752, 567494167759328, 77180701247968, 290554676513248, 77180701247968, 8728873440, 145281702693344, 8728873440, 145281702693344, 8728873440, 290554676513248, 8728873440, 290554676513248, 8728873440, 572029653223904, 51067300088288, 265783407324362786104837665826993864637816562792849282730551995684986294225993305656630989752243532548, 51067300088288, 83983929444832, 281483705584096, 83983929444832, 8728873440, 149817188157920, 8728873440, 149817188157920, 8728873440, 281483705584096, 8728873440, 281483705584096, 8728873440, 572029653223904, 74912958515680, 290554676513248, 74912958515680, 8728873440, 140746217228768, 8728873440, 140746217228768, 8728873440, 290554676513248, 8728873440, 290554676513248, 8728873440] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_11 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 1, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [551485160572145204080170463423771658209745667380554639902860468115542086395020162706340615150642692, 1038343154798112540360627198532354220001118742392888541710847750239924048473790709019429630976766533, 508052155927008, 290554810730976, 508052155927008, 290554810730976, 435553040861664, 290554810730976, 435553040861664, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 72645148674528, 86252007721440, 72645148674528, 72645148674528, 77112048880096, 86252007721440, 77112048880096, 72645148674528, 81647400126944, 86252007721440, 81647400126944, 72645148674528, 2076432869724416900945720061731220102626608988838494319627966374782560531809408068157386627501568581, 72645148674528, 290554810730976, 72645148674528, 8594655712, 145281702693344, 8594655712, 145281702693344, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 4184799162813384742358141804291982496201621729247227599318626892632987345355841119957978391085527812, 89203321159566499999540037951247966055432611, 4184799162813502759495103753704097301534170839482505534315742919612970762721607908075304607168281540, 143013959961056, 149817188157920, 143013959961056, 140746217228768, 145281702693344, 140746217228768, 145281702693344, 145281702693344, 149817188157920, 149817188157920, 149817188157920, 140746217228768, 217780817758688, 290554810730976, 217780817758688, 8594655712, 435553040861664, 8594655712, 435553040861664, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 16641875741929036608374821777080557053285670363264827508694272797213477106623552881641081211139076868, 16641875741929390659782189152574788573239898531047262496122333659145292619197102946629059860054374532, 143013959961056, 149817188157920, 143013959961056, 140746217228768, 145281702693344, 140746217228768, 145281702693344, 145281702693344, 149817188157920, 149817188157920, 149817188157920, 140746217228768, 2276337388000, 9079565584864, 2276337388000, 8594655712, 145281702693344, 8594655712, 145281702693344, 8594655712, 9079565584864, 8594655712, 9079565584864, 8594655712, 33251311180810216821860369037025765634513692103073457667736478432067706553138021020321536161565635332, 89203321159566499999540037951247966055432611, 33251311180810216821862128273396822082535401684535157076518122041571773922899896170003536161232124868, 292547675556320, 290554810730976, 292547675556320, 290554810730976, 294815552506336, 290554810730976, 294815552506336, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 5898949868139659203499771953441952733244265451295893776248822694930170321850532248597801575286532640449807016626168309943023942323373432719387988341296528629594672302409344572564840928635385574084254236848259863218654495372637228434064931900371063341926643344593086587873019913257746279689110349990564577391141223832892350492470936366429642597222375630559374246124419098588007210, 247330430964384240480789279468615489714209956720644319028889248240617308900596395056401334035567537617496812802480411789500215413070551748120061698505453399323012642699650855, 66437995195155287257221477600186400471473549562313613655075234470220688669769310435861836449498136133, 508052155927008, 290554810730976, 508052155927008, 8594655712, 435553040861664, 8594655712, 435553040861664, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 292547675556320, 290554810730976, 292547675556320, 290554810730976, 294815552506336, 290554810730976, 294815552506336, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 989321635434085678447492215219005423799035556362553008770332847509744555949434541084941507813463722167734990652686250604975951825117364729580889095924500621102153158666222375, 132875736950438766334667420871747810554473907916382862549062145822172197573529634594567519534109392453, 2276337388000, 9079565584864, 2276337388000, 8594655712, 145281702693344, 8594655712, 145281702693344, 8594655712, 9079565584864, 8594655712, 9079565584864, 8594655712] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_12 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 0, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [5720173874343738846233422223166174790715218210, 1461680402651959130028771315510654446311020992930, 5731346067549782962983159671199200533604769570, 1462216655016469948506666548066897655053451057570, 1462216655675683962419938014640989724623871465890, 1462216655059088321438433063298933319297865407394, 1462216657717378179157375998159990187174919199138, 1462216655144325067301966093763004647786694106530, 1462216660429003310841013982535427014094073420194, 1462216655314798559029032154691147304764351502754, 1462216654979168487558039696326477219050158086562, 1462216655655745542483164276547432618719666297250, 1462216657701427443207957007685144502451555064226, 1462216656337639509391428520260003246630295894434, 1462216657701427443207957007685144502451555064226, 1462216654995119223507458686801322903773522221474, 1462216660429003310841013982535427014094073420194, 1462216657722695091140515661651605415416040577442, 22880662766433389769182066200659193655976828194, 1462931683527082934211603421203108825469895612834, 22925351539257566236181015992791296627535026466, 36327106546144, 72602127695905, 36327106546144, 72602127695905, 72645350001120, 290554810730976, 72645350001120, 8863091168, 145281836911072, 8863091168, 145281836911072, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 91522618334791993460976642110631269117023263010, 1461501648241227158002652443268875249288324618658, 183045224398151048626665959125686001134776400290, 182777604885810047597484598875140645669058904483, 292547675556320, 9079834020320, 292547675556320, 8863091168, 145281836911072, 8863091168, 145281836911072, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168, 291413804190176, 2233383518241, 291413804190176, 2233383518241, 292547675556320, 290554810730976, 292547675556320, 290554810730976, 294815418288608, 290554810730976, 294815418288608, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 544301478578656, 283719166855265, 544301478578656, 283719166855265, 508051954600416, 290554810730976, 508051954600416, 8863091168, 435552906643936, 8863091168, 435552906643936, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 366805460973413231700138142424633218506140195106, 283719166855265, 283719166855265, 292547675556320, 9079834020320, 292547675556320, 8863091168, 145281836911072, 8863091168, 145281836911072, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_13 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 0, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [5809366285199834794091636427249307442998188322, 37004748116916890930044771014220329375896115334236096975944125430567402702716868703533844325626299977109579640237557640827215283354298971573780041243346427183132966915346674565015472588407208641853870368673383004118374415957512711475636404697282766430279914774016133623158439949481721872234797130346592955790872888954934265994248279370956475747528016810801072402303119744111055471295636701022301979860297663503991224603692183402615084330050578171247941003876927689006065662798158756246811982134158123213, 11518378493823174931165048152904617320023890338, 916458909231211080024136608503375299624872205406724691390554186479769258399972868165454523592585879857950399157910577909994771430975729915843664136794854965733216946870303119250050289820542939025519967629690014329020036141468367963738297026021672624161205593161, 23070208062794619004896475871681886108458720546, 91525045930548251305486408376673633968753514786, 23070295175080550765143122495581388641120853282, 1103104962041096370566309839603713661807562644688093400147242681950633054262539253406571809594356484, 4152366965484612265583708562642237195957609522079781939406229148191847240734709457139327484901080388, 3289984392160513165293126642687495384596236999590684125957673244743987507693291023082959811394528263255063174575079514405675551855119701457414342984284832746265246734230748198, 4152865925360874218503570676122835167845057575774585460936385729384583381469163238775256272341069508, 132939261752357177292885716203629495234981758438535760747586169463998873024975081692735615911420180932, 91525220155120114825979701624472639034077780258, 730753606301240417628163963195713684880772602274, 5987772565730111365273995529700827962501274018, 11707935487224699141139568922610008321950784418, 354088120756577, 72610996562273, 283717229093217, 72610996562273, 354088120756577, 157373273724723817972607464809744429208098297335481372063936456583993567266955313400613316999924013439081918335866696190709773670493180591854133537931793766720159690589889477964801571288751453485120887497889568407416668767034239094090257595272110123475934913141236581177498162523230806588196812521049478886760145437858182035477959695195448422564410757384258673713318481536365828108809400275758411185500803904228572726468109515535660554220249593266339443756601405002621904564289690132448086971367360767049697938999595100954372241918182131070458239846813109312576911499964620711953811173573682143934359052672777234054228105796476157823257915286772138968805278356268564425784100371533966794904527245034629781547709223014853925670104365925462378395853319338698465836029148898581385743075237676038707336731847856809371759551630378001, 183045214189679964939553413078286929826071755170, 354088120756577, 283717229093217, 283717229093217, 283717229093217, 5820516360145490710207525710303749566494710690, 11529528909040813174502331244076605745191230370, 23081358478022641841950828618110935663723454370, 494660803867586613243661171024528858939526350427366968667206074843296085271213054225945687155117254243700736602699116946816898032081547006376131739568605503484229217239718950, 45962010164000992945413122189747657101521492898, 28816294561899373882967312237124875024300229896982137180413468101891215730208349892, 620846106895971135335570106579700401632777166881058830365710195040162431635235689337170947725875233145048401887220125452101900337171823160495554507554713825624502582534140462631652769958573684105427642108012997844831590933309098265077781079830172253805688998846839321417630895554510981920918301664004529002434349670494207067573419616118877221149143286661076242101889869255338915350872244792551874841934229890343730331252893488165349752950986305593913902849369569216185357727534811279674691153223895463360291021, 519821040273679233410212847566651670628769685758551442365217151449430175629203051721829236238395268, 16611462958037506368780139006520946874219927284917552438266069052945953945588334129818731525170583684, 5162890291892643612578337617500187109960363822647542704783145555597826694372988758809866412927650472968387267063800074698331336034249691225028250020605496250778379438768106741003616582367221546666794103004389973578941381558095860552585204739193467190358734999679186147696993137705411465234147069588187779034068391533360763674518748026012540684600813530666234123853591125856002410, 730753606343858790559930478427749349125186951586, 5798215891260231612331277377360607958401063330, 1832903834622305650840023757141568944603126912411314816997772825934063160341618317616315902661269971477539766810945763616838092990665976274996981151415950004346828681518680651480246923450168606275980954587601930684338968300843809539887032966633658261536080593161, 11507228440155554076626082911133464137097583010, 129887936237173166705855066297646753387060132336347388671140830631263040319497098849512741018661925, 354088120756577, 72610996562273, 283717229093217, 72610996562273, 354088120756577, 91433404103568127533765058485673309672996887459, 182777604885893286962481984805114987227134585763, 354088120756577, 283717229093217, 283717229093217, 283717229093217, 265783407324242938773039641980921894098292897715475085913011613050441373470331082920075674725361396068, 265799627475796019048684252815166809114430771711472694533498106294669395020026431599152152251004565956, 265783660764111914541556245033782234717557007622065650297984523127032304682238308793560386326667409860, 265783407324241994635944827399178019671854821849518178067113197241598190492564410297371637474587260516, 5987772886063673755721651244261268359966923042, 11707935467286279204365830829052902417745615778, 77112250206688, 435553040861664, 77112250206688, 145281836911072, 145281836911072, 435553040861664, 145281836911072, 145281836911072, 294815552506336, 435553040861664, 294815552506336, 145281836911072, 265751093741069849903969464140660832427277771977904772760599977763409104655856402008696054690551764805, 6166179528216657653333264534961370923011209506, 11886342110768491097762360287804717220423056290, 77112250206688, 435553040861664, 77112250206688, 145281836911072, 145281836911072, 435553040861664, 145281836911072, 145281836911072, 294815552506336, 435553040861664, 294815552506336, 145281836911072, 5809365966112423649692339343536186164545362338, 11529528930142307607587870726424542827141700514, 86252007721440, 290554810730976, 86252007721440, 8594655712, 145281836911072, 8594655712, 145281836911072, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 6522992816510309435911239325368807588646410530, 12243155397732914884555418910160441646425103266, 129887934301692149381361139272600465396043899724051561289118887051963101059701198460458907957810181, 86045849291232, 290554810730976, 86045849291232, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079834020320, 290554810730976, 290554810730976, 290554810730976, 9079834020320, 265783407324241994635944827399191122205935057060458397334723547263649613253985463454871634341406128580, 265799627475796019048683373518995714511611891574775388894363991295977034138087934327236500337966922180, 265783407324241994635944827399191122205935057060458397334723547263649613253985463454871634341406128580] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_14 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 1, false⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [5720173874343738846233422518314079970068044066, 5720195694950517651412392107210781532204603682, 22880662766433389769182066495807098835329654050, 8379134281174923944032500829035725503633698, 22880750048860504989897944851393905083875892514, 5586096613487861035925122051235772024002850, 91522618334791993460976642405779174296376088866, 108894873979360, 91433404103484888168767710339386632828341977507, 108894873979360, 217780884867552, 290554810730976, 217780884867552, 8863091168, 435552906643936, 8863091168, 435552906643936, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 91522967464500454343840155828126399290561042722, 182777604885810047597484598879752331687486292387, 292547675556320, 9079834020320, 292547675556320, 8863091168, 145281836911072, 8863091168, 145281836911072, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168, 291413804190176, 2233383518241, 291413804190176, 2233383518241, 292547675556320, 290554810730976, 292547675556320, 290554810730976, 294815418288608, 290554810730976, 294815418288608, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 544301478578656, 283717229093217, 544301478578656, 283717229093217, 508051954600416, 290554810730976, 508051954600416, 8863091168, 435552906643936, 8863091168, 435552906643936, 8863091168, 290554810730976, 8863091168, 290554810730976, 8863091168, 732180864861631475109838376392570557088463362466, 283717229093217, 283717229093217, 292547675556320, 9079834020320, 292547675556320, 8863091168, 145281836911072, 8863091168, 145281836911072, 8863091168, 9079834020320, 8863091168, 9079834020320, 8863091168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_15 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 1, true⟩) 103 ⟨1, [0, 1], 1, [1]⟩ 4 [354088120756577, 72610996562273, 283717229093217, 72610996562273, 354088120756577, 354088120756577, 283717229093217, 283717229093217, 283717229093217, 259775868603384269921807651760668755950822598679707787450424337044304540173298084030297949693509189, 354088120756577, 72610996562273, 283717229093217, 72610996562273, 354088120756577, 91433404103568127573456511290408719916311288739, 182777604885893287002173437609850397470448987043, 354088120756577, 283717229093217, 283717229093217, 283717229093217, 265783407324242938773039641980921894098292897715475085913011613040347548377339378010212389861357529444, 86252007721440, 290554810730976, 86252007721440, 290554810730976, 154352942057952, 290554810730976, 154352942057952, 9079565584864, 290554810730976, 290554810730976, 290554810730976, 9079565584864, 259775866667903252598853056560288063160100594479625128466076871648057102638115016935161636687961637, 72645081565664, 508052155927008, 72645081565664, 72645081565664, 143013892852192, 213382637029856, 143013892852192, 2276337388000, 292547675556320, 508052155927008, 292547675556320, 2276337388000, 265783407324241994635944827399178019671854821849518178067113197241598190492564410297371637474587260516, 265783407324249547732709499126372536172372412972345308900902349024309261619988079327160862065050203748, 265751093741069849903969464113826842630956054013288442319810889933563162091174482523631528996134164293, 74912958515680, 435553040861664, 74912958515680, 145281702693344, 145281702693344, 435553040861664, 145281702693344, 145281702693344, 294815552506336, 435553040861664, 294815552506336, 145281702693344, 72645081565664, 290554810730976, 72645081565664, 8594655712, 145281702693344, 8594655712, 145281702693344, 8594655712, 290554810730976, 8594655712, 290554810730976, 8594655712, 265784928087260488518372846037484733809632023625566305630421062182118465035980280563648196195098031716, 129887934301692149381361112438610669074325935107721120501354075048609145123727313869627928346350597, 81647400126944, 290554810730976, 81647400126944, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079565584864, 290554810730976, 290554810730976, 290554810730976, 9079565584864, 265783407324241994635944827399191122205935057060458397334723547263649613253985463454871634341406128580, 81647400126944, 290554810730976, 81647400126944, 290554810730976, 154215503104480, 290554810730976, 154215503104480, 9079565584864, 290554810730976, 290554810730976, 290554810730976, 9079565584864, 265783407324241994635944827399191122205935057060458397334723547263649613253985463454871634341406128580] = some [] := by
  decide +kernel

private theorem solve_1_1_1 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 1)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 1) (q1 := 1) (a1 := 1) (rem1 := 103) (cur1 := ⟨1, [0, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_1_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_0 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨0, 0, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_1 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨0, 0, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [265783407324249547739800995321093822958741341408831261663684138305536840721900898017781742209352282884] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_2 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨0, 1, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_3 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨0, 1, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [265783407324242938780229643390794554949331658457094226281358242259678686245963385547125664264541709828, 265783407324241994643148021686466088090844560892969491012327444363431724464270670326932566545856148228, 265783407324245771191474508503779955524792951149468432088450636430399719781395440653676809676783025924, 265783407324241994643148021686466088090844560892969491012327444201930522976403391769120008721794282244, 265783407324249547739800995321093822958741341405967373164573828663915829132883341993165253063773205252, 97320910291060868753977638642423971789131274464410663147104538929730450294814757149888436605498116, 265783407324249489653242262735768927048523767275821122804895199038126155472019499126663431380996928260, 291962731839860946300966753324179025708395516148972530748136036867896847383576010383032198554401732, 356813284472111788554779983378364033761542563, 23192863480053401645734002118469788748547621283, 356813284472111788554779983378364033761542563, 46028913675634691502913224253561213463333700003, 356813284472111788554779983378364033761542563, 356813284472111788554779983378364033761542563, 132907923813795856526818315529157259071601711519234498863265885928155274505880053677181905032863494916, 97320910292831125782018334258299331428081502029450879344030944835339107624646902364457535231177476, 291962731843401460357048144555929745010701343189904758791186140793915996229504073173586166258532100, 183044517950835301082646414047243766093307707811, 23192863480063786239528452766387316237648816035, 4433748951073, 46028913675645076096707684346247735626183240611, 4433748951073, 91701014066797595735902736277150066190454100899, 183045214849122755164619662596591743744591799203, 356813284472111788632151530981605480295563683, 365733616413783134097216926464293607065665168291, 731110419543094156405801701397317378274882790307, 97320910291060868753977638642423971862347390196966050094698222068827598368784939762126404655985412, 291962731840096980571372179406295740403290689428684970126674554958826090665329469865922599437432964, 551485160572145196891044914991139690946584218995245666374022255560394019548777779004077233129399812, 2108619732964434091430201241102113839274130612848997026629832918680381957921134019834446791378927364, 32440303108078326161054420281443458463737725419177879322948607367582835815473158050679268978144004, 4184799162820819821987583125780865443620478849381482596608614523492925388988720492939683860916155140, 33251311180810216822759888812098671465011635892471378038485352666953176344508262204424536883214676740, 1978658307634536437343529631093544991039956491992290361619498138269997792207140255562844722185413602566153114037795079521536209841285780536152309406362991826194890159530433574, 1978658307634536437343529631093544991039956491992290361619498138269997792207140255562844722185413602566153114037795079521536209841285780536152309406362991826194890159530433574, 61833072117178394709638826688070690519177454331279056736501499326531702487699574656420040489269723769770235884207135068391423452843279360361110676189064163300741302463655079, 23192863480074170833322893969247618676849682339, 4433748951073, 46028913675655460690502125549108038065384106915, 4433748951073, 91701014066797595735980107824753307636988122019, 183045214849122755164697034144194985191125820323, 356813284472111788709523078584846926829584803, 365733616413783134097294298011896848512199189411, 731110419543094156405879072944920619721416811427] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_4 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨1, 0, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [1461518373821715546445732431341385304067678443810, 1461685629368179614848201987103942422696060557730, 1461529524236850107622420507138055140195829849890, 1461551825067119229975800285508853656339656776994, 1462934476543804815885271591097545550248094505250, 1461596426727657474682552588695533000852262394146, 1461551825067119229975800285508853656339656776994, 1461685630048733964096071702178727065427570104610, 1461507223406591369862779559087266748507245025698, 1461864035329767859833063473540316908947812432290, 36361231403488, 36361231403488, 72645148674528, 290348652300768, 72645148674528, 72645148674528, 145212983216608, 145212983216608, 145212983216608, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 45157559306720, 45157559306720, 81441443023328, 290348652300768, 81441443023328, 81441443023328, 154009210456544, 435484187167200, 154009210456544, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 8873675590112, 51754863954400, 51754863954400, 85839690861024, 290348652300768, 85839690861024, 508052155927008, 154009344674272, 435484321384928, 154009344674272, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 1462934476543804815885194219845090213980913309986, 72645081565664, 290348652300768, 72645081565664, 72645081565664, 147411939363296, 217780683540960, 147411939363296, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_5 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨1, 0, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [97320910291060868753977638642423971813536648557272743832728880759172158669559403665954954417484548, 291962731840096980571372179406295740354479947788991663864705213649170650966103933769751149198932100, 551485160572145196891044914991139690897773477355552360112052914250738579849552242907905782890898948, 364290574387680, 23192863480219718039548394899777546676038795683, 364290574387680, 435827583224288, 290554810730976, 435827583224288, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 2108619732964434091430201241102113839225319871209303720367863577370726518221908483738275341140426500, 46028913675801007896727617034868971390824874403, 508395350657504, 290554810730976, 508395350657504, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 356813284638265923400620811304395521776419235, 91701014066964074389224826205123660692961886627, 146587272088032, 146587272088032, 154352606513632, 154352942057952, 154352606513632, 154352942057952, 145419141646816, 145419141646816, 145419141646816, 145419141646816, 154352807840224, 154352942057952, 154352807840224, 154352942057952, 183045214849289233817941714745489359552106201507, 356813284638265923400620811304395521776419235, 365733616413949288231985320186176208241487799715, 291722806954464, 989336701799703738652773076954372151821016097563143278150728409456497491862284355043023545732374399923079571706111001087633974326246378715597675744327146695472877114670081062, 291722806954464, 295090094868960, 290554810730976, 295090094868960, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 731110419543260310540569944002896064670723515811] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_6 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨1, 1, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [1461518373821715547713383031569614705564381649186, 1461518373864250843578500339507148217511780063522, 1461551825067119231243450885737083057836359982370, 1461507228851098857271709162851414784074052573474, 1461551825237260414703920117487217105625953639714, 1461507223746863353457632210347393350386242853154, 1461685630048733965363722302406956466924273309986, 1461685630048733965363722303587548087641684613410, 1461685630729298699205599229407492658082647939362, 1461507223406580986536693748027716875524466841890, 45157559306720, 45157559306720, 81441443023328, 290348652300768, 81441443023328, 81441443023328, 154009210456544, 435484187167200, 154009210456544, 290348652300768, 290348652300768, 290348652300768, 290348652300768, 8873675590112, 51754863954400, 265783407324362786103035994828495691884872614501654388043670622524202775403273071668920935825652527876, 51754863954400, 85839690861024, 290348652300768, 85839690861024, 508052155927008, 154009344674272, 435484321384928, 154009344674272, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 1462934471099629638010570074535264245731673807266, 265783407324243824830751660083108867715546369497887233607805609666867113276625625575891192873276879620, 72645081565664, 290348652300768, 72645081565664, 72645081565664, 147411939363296, 217780683540960, 147411939363296, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_7 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨1, 1, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [265783407324241994643148021686466088090844560895878838059042679393418534749373607413174854837938107140] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_8 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨2, 0, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [1461685630049730888896152333071605280637392558370] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_9 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨2, 0, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [1461507223406259061596472873268110526964812519842] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_10 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨2, 1, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [1461685630730295627808631660911272101487741802786] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_11 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨2, 1, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [551485160571319076944625923690631854454091585352261610859453038782577437458689811970037332337439492, 23059057819390085078417380806331635347131243938, 551485160571437094079828636731693410625790546552516955753997232582458770967894383312563229445012420, 72645148674528, 86252007721440, 72645148674528, 72645148674528, 77180701247968, 86252007721440, 77180701247968, 72645148674528, 81716320930272, 86252007721440, 81716320930272, 72645081565664, 1070530018034485836516478538663349795338045272505581980814937933363605975416622557091005089894839044, 2108619732961144133284208422270614073397462381669968280576725024452543489556024920152115076754012292, 435827583224288, 290554810730976, 435827583224288, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 2108619732960775560238917136816205427322633290431402564513134755102959830541981384632331266886415108, 2108619732961129611644525275939390095837730174027906860358805566833436632136014816204018296218417284, 72645148674528, 86252007721440, 72645148674528, 72645148674528, 77180701247968, 86252007721440, 77180701247968, 72645148674528, 81716320930272, 86252007721440, 81716320930272, 72645081565664, 72645148674528, 8863091168, 72645148674528, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 145282105346528, 9131526624, 145282105346528, 9131526624, 290555079166432, 9131526624, 290555079166432, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_12 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨3, 0, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [36567893150176, 1461680402636008333232355628723607214085505063330, 36567893150176, 1461512820375947109457560908736957551738193222050, 1461523992526617857709194547182500052199713840034, 1461546336827959354212461824073585053122755075490, 1461501648225276361205927270881710861635378256290, 1461591025430642347218996377855755054968837544354, 1461501648225276361205927270586562956456025430434, 1461680402636008333232065485420095058661002484130, 1461859157046740305258203700548775066045332371874, 1461501648225276361205927271472006671994083908002, 1462931683511132137415032991320855110351311640994, 72851776866784, 1462931683511132137415187734416061593244379683234, 72851776866784, 46028913675468699944567557816900207953429135779, 363122376837600, 290554810730976, 363122376837600, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 145419544300000, 284009433568, 145419544300000, 284009433568, 290555079166432, 284009433568, 290555079166432, 284009433568] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_13 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨3, 0, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [36361231403488, 36361231403488, 1599184301784178489905497686659692740611092225357259589534108107344822880471396142872601467039538772794739450765781403731701877202527197383803753642008254128917278902011253034711133186647082280562792643365494078746956575599369116126247342306190531966855197104927206072497469362541499300321567586783088769760406656192378132116220997463602147739952293172206561818963954127530, 5709012592105619535551042398503079475607017762, 30191929757018575137346184090149466659800196195237821680598969415766630400392620544221113315276186286657090176200872163226753283899850337683462030970467800703963042028582, 5709012592105619535551041845100757264320469282, 41034256484832, 41034290039264, 41034256484832, 36361231403488, 199898227615972830991092359522677080200538766240434561485764476736064902691036221211318408347190463526601475735047119255734714524274356153188558907429416223474221929641151646047890056101203486395715012314402612125789491930280767511723901128614054422305262560786956390642730232676005543590987715993269794123827262873716816601744633124732082638910328109517988591187109264170, 81100758978735554311667992595209663078039282795177499193254096473611655858194742237321348905311940, 36361231403488, 36361231403488, 60384320181721053086282576270161220609137169117337711352326751487997483085260947942255929478204470095020414188331802015232065277442522295855242516932511088346842362731558, 11418025183546622458680225520454822713371957666, 30192620783147864168643720590656225942215136936443356969579949750858618824950114873433634370292284656723176018988464060733435832424691332839733774310184332763402086145062, 11418025183546622458680224967052500502085409186, 41034256484832, 41034290039264, 41034256484832, 36361231403488, 30192620783147864168643720590656225942215136936443356969579949750858618824950122957920165447783939534617001898579071680408687466845758637431291288406395593410045533510694, 275742580527771662527468864723328294600448970311095162525558050719493723548580279896955083067914372, 519298320541849883997552647440459305506057156257070955415332360905933266644714406482486105624214884, 66445977576463772151956562088257272859641656196127114688229267390818282135948552110200388404635103076, 1932386697890668727143911152070343230158396392478276586037214450126149040248304342046690509637363285483180297712672609307956367827766037812949081539777998708420926738492199, 66437867500686759715985251297417752224281205033466400288287690336860831120270725959454904752788861060, 435827583224288, 290554810730976, 435827583224288, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 1038216434860320291574793551587181601815865763216270824933832198995668716120758525851152255242858628, 1039103474413537195050995215782945670626053139232990752382295144590476181981693980821417620041677317, 508464070134240, 8863091168, 508464070134240, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 145419544300000, 9131526624, 145419544300000, 9131526624, 290555079166432, 9131526624, 290555079166432, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_14 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨3, 1, false⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [36567893150176, 36567893150176, 72851776866784, 363122343283168, 23192863479970486837743862943507961317360140707, 363122343283168, 435690144270816, 290554810730976, 435690144270816, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 72851776866784, 46028913675551776694923085078599386032146219427, 363122376837600, 290554810730976, 363122376837600, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 145419544300000, 284009433568, 145419544300000, 284009433568, 290555079166432, 284009433568, 290555079166432, 284009433568] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_2_15 : checkTree 3 ((baseTable 1 1 2).set 2 1 ⟨3, 1, true⟩) 103 ⟨2, [0, 1], 1, [1]⟩ 4 [23014456328660720636139881086248591349158812066, 72645148674528, 86252007721440, 72645148674528, 72576362088928, 77111981771232, 86252007721440, 77111981771232, 72645148674528, 72851508431328, 86252007721440, 72851508431328, 72576362088928, 435827583224288, 290554810730976, 435827583224288, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 72645148674528, 86252007721440, 72645148674528, 72576362088928, 77111981771232, 86252007721440, 77111981771232, 72645148674528, 72851508431328, 86252007721440, 72851508431328, 72576362088928, 1039103474413537195051105100967885974541056461926965875000624296123883396116382763622209424303274501, 72645148674528, 8863091168, 72645148674528, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 145144666393056, 9131526624, 145144666393056, 9131526624, 290555079166432, 9131526624, 290555079166432, 9131526624] = some [] := by
  decide +kernel

private theorem solve_1_1_2 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 2)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 2) (q1 := 2) (a1 := 1) (rem1 := 103) (cur1 := ⟨2, [0, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_2_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_2_15 N h01 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_0 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 0, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_1 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 0, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [265783407324242054573723612732663423703411841784513048393385662613519188647118002767279481692813996804, 265783407324249489653354812646507598390454123575691460629245838900155415920467210373645046649219920644, 265783407324242172590858816089720246769026395410413506880782257102607062648417420293339687728240344004, 265783407324242054573724491814182250537916519257916837240084616128672615955418350575578328542495322884, 265783407324242408625130099953305425609849180844463612965971165400012745147347357463897221719025744004, 265783407324242880693684979544311992956836693501204536181290736732339134144814139227790238587650582020, 265783407324241936556589289101141192180605632062401245331455766532955297034590629911140179423713768196, 265783407324245713104972050873824395285529877817614408730795647812470793665838576623712268335645654788, 265783407324241936556589289101141192180605632062401245331455766371454095546723351353327621599651902212, 265783407324249489653354812646507598390454123572827572130135529258534404331449654349028557503640843012, 265783407324242880693670033226654283190629940490683565751816156133732854460646758601339214646307202564, 265783407324362786103036867255184950066954120272549370052434344156835002880130216671092665658422539012, 265783407324243824830751660083108867715546369497887233650988912046435846471042098809820862929715802884, 265783407324241936556589289101141192180605632065310592378171001562942107319693566997382467715795727108, 265783407324249489653353947089319830430326441137476149265693482720537183597123158045472769836262306564, 265783407324362786103036427607089575864984503795995561105868068002108281700018951996465477435967877892] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_2 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 1, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_3 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 1, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [265783407324242879886927219369515813847167125572560353124456131021372286265429141445444480239235507716, 265783407324241935634580420329945558912384384100960169067698056548913217696675172171459512767137133316, 265783407324245712643967616488226578651515349987360905294730354920729640162044958713371234911715262212, 265783407324249489653354812646507598390454123572827572130135529258534404331449654349028557503640843012, 265783407324241935634580420329945558912189141128582701749219707993192564952601445949902345613586150148, 265783407324242879886926341790700437998509474795367230969899157858136253769344752278174008108927690244, 265783407324241935634579547903256300730156446100782086602590059799595103615535637774841342580846965508, 265783407324241935634579541033754810508249908175475083856087155683739122592378916600647969168676827908, 265783407324249489653353947089319830430326441134612260766583173078916172008105602020856280690683228932, 137871290263649813197050462417235398107777937093256640248377027889049075637912129675611059978916869, 265783407324241935634579650945778654058766717666160719507538518352448835038366178006179121302507565828, 137871292318092102806044056480433842271078564951012210551782863909802622163646540749774725403671205, 137871292318092102806044056483709475815542739233158881468858428119211459637258063607166167526963877, 265783407324242054573723612732663423703411841781649159894275352971898177058100446742662992547234919172, 265783407324249489653354812646507598390454123572827572130135529258534404331449654349028557503640843012, 265783407324242172590858816089720246769026395407549618381671947460986051059399864268723198582661266372, 265783407324249489653354812646507598390454123572827572130135529258534404331449654349028557503640843012, 265783407324242880693796651876235288450325615359926677479943397220343720828406349444835378507989394948, 265783407324362786103036207783041888763999695554854768133474620283123909520945763634535394179161469700, 265783407324243824830892347471532206892986008241808900959920325436183588167332483749773988236649247492, 265783407324241936556588409804950443776666399109339085985928139611867653370453481623511602125307327236, 265783407324249489653353947089319830430326441134612260766583173078916172008105602020856280690683228932, 265783407324362786103036427607089575864984503793131672606757758360487270111001395971848988290388800260, 265783407324243824139273139327567241947249994262211947351735046540219076297133599976209315262755975940, 265783407324245712643966738050723516525119191302539195426432317879751574364071621527429245674086399748, 265783407324242880693684101965496617108373904362498232833510019432421427195261369108299543986223457796, 62270380013180045476745592769853717008101113541469863263575994634180275890045241063793032874360594188279876204136884908264858683036640799899331492667370434762870324083495, 265783407324243824830892347471532206892986008241808900959920326074618025299057819298626755884893811460, 137871290263649813196998941156058733812175502835028262702691593462803847974708013681528604702323717, 137871290263649813197050462417235398107777937263752552177236703281760613819021166907690697496094213, 137871290263649813197215330453000723892144187622460850438595248528576568304372877434807379989491205, 137871292318092102806044056480433842271078565030564668691655774711215358274138508698905602925864997, 275742580527299595780855047218533751646566728811272854629376996952262341072512651912216712535323205, 265783407324242057339750219046250323508661314583241166283798304736096119206340731991527321689118683908, 265783407324242411391155827829389263288897547266688781823625844060135825302847932794458180157377575044, 265783407324242883459935808100560859597526799158947128515899727409636665604892987465355399211883177476, 265783407324245715871447984403676722276551974245420608869799315761554945619035681721484534417726045956, 265783407324241939322615016118537343581915871910931092375451091376065595518693766872375931267191091972, 265783407324249492419380553402906730235575913936204267156106124843114114156345887269720609832566993668, 249081520041846342413335485290846695165735325221663421746006181494228830069412658415674411923163514418090789320495308267586814375542688149604319575243482211279723259967271, 265783407324241935634579547903256300730156446100782086602590060443076453293756825778625752661093462788, 265783407324249489653353947089319830430326441134612260766583173714827152866583011342243227122926826244, 137871290263649813197050462417235398107777937172829907828356393055985813871185037846495434712731141, 265783407324241935634579650945778654058766717666160719507538518917703040245901652958523073686724096772, 137871292318092102806044056480433842271078565030564670045764546694481502741165501199981652112910373, 137871292318092102806044056483709475815542739312711340964163128746478948960722628908566646846466085] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_4 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 0, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [22847211521029706239041676207312802527872850210, 23014467067493774641511231969869921156254964130, 22858361936164267415729752003982638656024256290, 73126185011680, 24263303524224417669019236867172914607590250786, 73126185011680, 22847211457320142972401852739620997730501958050, 79201414154337, 22858361830002485350621827902482846245125659554, 79201414154337, 72645148674528, 86252007721440, 72645148674528, 70377338833376, 74912958515680, 70377338833376, 74912958515680, 72645148674528, 81647668562400, 86252007721440, 81647668562400, 70377338833376, 23014467748048123889380947044654563887764511010, 22836050216869788186348115321914320152786147746, 23192873029082019626372718406244407408006838690, 22880651877408032893100418508593664665391766946, 81922479360480, 22836050216869788186057973125206809150856665506, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_5 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 0, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [45775252290554934916679733180278901733871098146, 265791514430141358644759077213584989381887065798658143568818874538143536259411256810027831825222808324, 22894687759397811438581394170075194776133606690, 4184799162820833659211259070251659012923257179391391509784503435001346132817003178714626110588662532, 290829688637920, 4184799162820833659211259070251659012923257179408438465136350513678014928551324308538188758549476100, 265783403379714642611933737007956389267849369049824910847979256070344956330981425808306178551852512004, 79201414154337, 265783403395185272831386984778230097139485231017813635343008640224997478600702046295190729772103040772, 79201414154337, 437683009096160, 290554810730976, 437683009096160, 290279664388576, 290417237559776, 290554810730976, 290417237559776, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290829554420192, 527154956564126909571455927133096701090765029579903256765285879597368666388635758943301977252793989, 290829554420192, 527154956564126909570577060286191460816595855529092443922486038583092212042905052057432167284238149, 290348652300768, 290554810730976, 290348652300768, 290554810730976, 290417505995232, 290554810730976, 290417505995232, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290829688637920, 290829688637920, 290829688637920, 290829688637920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_6 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 1, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [22847298633315637999288322831212305060534982946, 22847298675850933864405630768745817007933397282, 73126185011680, 22836142943804389548052855016712249469507246370, 73126185011680, 79201414154337, 79201414154337, 72645148674528, 86252007721440, 72645148674528, 70377338833376, 74912958515680, 70377338833376, 74912958515680, 72645148674528, 81647668562400, 86252007721440, 81647668562400, 70377338833376, 23014554860334055649627593668554066420426643746, 72610788936160, 2108619733081507096754486865106970176441876178368690162569871676707983008383806342647245931458802436, 72610788936160, 77043329403360, 70652216740320, 77043329403360, 70377338833376, 81510229608928, 70377338833376, 81510229608928, 86252007721440, 70652216740320, 86252007721440, 70652216740320, 70377338833376, 23014555540898789491504520669090257578801273122, 2108619732968210647016157301060282829011784054447527308772262278836468561068257858455367553380463364, 72645148674528, 86252007721440, 72645148674528, 72645148674528, 77112048880096, 86252007721440, 77112048880096, 72645148674528, 72851307104736, 86252007721440, 72851307104736, 72645148674528, 81922479360480, 23014560474993109845112242585122520120719087906, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_7 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 1, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [265783407324249489653354812646507598390454123575691460629245838900155415920467210373645046649219920644, 79201344946209, 79201414154337, 79201344946209, 79201414154337, 79201344946209, 79210280921441, 79210213812577, 79201414154337, 79210213812577, 265783407324242053766965854060570695579589634219268653676942389900651262962466894566793692855107007236, 47099353528386572594661943954566789212355428771, 265783407324242171784101056773611753936900473748044363072576843202961762609537576346456964402518637508, 72645148674528, 508052155927008, 72645148674528, 72645148674528, 77043262294496, 217780817758688, 77043262294496, 72645148674528, 81441443023328, 508052155927008, 81441443023328, 70446058310112, 47099353528718880861258773151022142474128720291, 508395350657504, 290554810730976, 508395350657504, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 265783407324242053882216967809096267404571408363011011314170873770829617916296339843220890905443775236, 265783407324242407933622575948219442476503926949333877762236271908091949658574804899754814885687949444, 72645148674528, 508052155927008, 72645148674528, 72645148674528, 77043262294496, 217780817758688, 77043262294496, 72645148674528, 81441443023328, 508052155927008, 81441443023328, 70446058310112, 265783407324241935634580420329945558912189141131492048795934943184680576725571661593957191729729975044, 265783407324249489653353947089319830430326441137476149265693482720537183597123158045472769836262306564, 1978658307749707751789734961775451259153398309878422119076333187397063250485152884542641564562978936994537768037888631273769715928254239926824240561370656828292219194246689958, 508464070134240, 8863091168, 508464070134240, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 217849403017696, 145281971128800, 217849403017696, 145281702693344, 145281702693344, 145281971128800, 145281702693344, 145281702693344, 145281836911072, 145281836911072, 145281836911072, 145281702693344, 72645148674528, 8863091168, 72645148674528, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 398675109006424366594139622420543344182725099383239817072874441628912227873539483485450334902444620228, 265783407324241935627377226042657490493199402085131399902283520160409073529463277148678386174864341444, 47099353528469651879699701653082080147029361059, 363122376837600, 290554810730976, 363122376837600, 290554810730976, 290554676513248, 290554810730976, 290554676513248, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 290554810730976, 265783407324241935627377226042657490493199402085131399902283520160409073529463277148678386174864341444] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_8 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 0, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [91355362086588923815339758598539971372717742370, 91522607445766560525858981886946526967947631010, 91366512501723485308940484447655471856617561890, 91355362065248583726453339785297966458528111010, 91366512437847849354937966631922941661058997154, 8830453284897, 79201414154337, 8830453284897, 79201414154337, 8830453284897, 91701023615825818209476772030672197736985573794, 8830721720353, 8830721720353, 8830453284897, 8830721720353, 91388813332241838545351607872055936648219761954, 92771454621402181651017203914631796028263668130, 91433414992780084519754511268517938583819032866, 91344200803613576628247368301098519225550543266, 145282105346528, 140746619881952, 145282105346528, 145282105346528, 154215637322208, 154353076275680, 154215637322208, 140746619881952] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_9 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 0, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [72610788936160, 45672100391256041453952922108194378589408368930, 72610788936160, 26201085477334691778134359223238538211370055604716084236484387964837805092985830088891709897677354286656186417371356937831608484375565197472124216940836012404803598546673806855582235442993746634117787982864848748456284651676052068367080080773810859486154164123893321703590633494212297342324853030326654084175714443746934361605011435518402429579384894961450103362127874722798379, 72610788936160, 26201085477334691778134359223238538211370055604716084236484387964837805092985830088891709897677354286656186417371356937831608484375565197472124216940836012404803598546673806855582224393074456342256235685221518582584114112564230554842622744473969495969969947218175486141852655279631079424876598074622006215244179835869335215331488756291478196247944261080068361716439656573868843, 362882059995616, 1038089714926304245333984535139313735848877779473341797750412839366036851979729374895267652674204420, 362882059995616, 70411698571744, 72610788936160, 45671926166777639593825905814766272969624820130, 72610788936160, 26201085477334691778134359223238538211370055604716084236484387964837805092985830088891709897677354286656186417371356937831608484375565197472124216940836012404803598546673806855582235442993746634117787982864848748456284651676052068367080080773810859486154164123893321703590633494212297342324853030326654084175714443746934361605011435518402429579384894961450103362127874722798379, 72610788936160, 26201085477334691778134359223238538211370055604716084236484387964837805092985830088891709897677354286656186417371356937831608484375565197472124216940836012404803598546673806855582224393074456342256235685221518582584114112564230554842622744473969495969969947218175486141852655279631079424876598074622006215244179835869335215331488756291478196247944261080068361716439656573868843, 362882059995616, 117304953946060064340235644496470037642322098015690549335945211642255074072225028214932924536619380158263635167765052916825034364080378968211638874444922731472875531907078074075651360578784176929784038131663286609886083359205233628470200899742687884771605106782760, 362882059995616, 70411698571744, 1876893526653240986460184327312966599273601958309186372605719373044156268503740387246088755950315549901209206271913865280355716273208304245992092427598623538534836068155264287598271592628996219341398561725881435275781139284048973809660327108353296059858945080593161, 92771453919715468706551028429689230958959269795, 92771453919715468706555873596183428223116512163, 16617545514718730601070087799941674117749361101887098473659742249596642465847928325887932055128927749, 16617545514718730601070087799941674117749361101796181378449891180144117376917723816601072706011033093, 16617545514718730601070087799941674117749361102432601036790558007878354969351675579570540913142189573, 92771453919715468706623592589730138648253567907, 1978658307749707751789734961775451259153409666733489898989966926265725482090633381134076084581760620789186553904570452131076082146007593834887352278062565132399348792867943590, 92771453919715468706700964137333380094787589027, 469219802018897949542320277787188588693372836892195866055761683114360860129805044782755600226592149761603537964833002951944519972074191257783919755414230867765011881188634053049410638492404432069920014338325932470407399589396062466071276844347219280691460106582760, 91567296197655392256293704889350819827407691170, 469219802237395446478927342640237194763838682052206818654755941012862886338447730438482351889017803417476578355984472111956518184041205642463267848559635679276032026616167254552528148782229314963217610849938389403258257425382919810138454845408998959644948231782760, 213382637029856, 508052155927008, 213382637029856, 213382637029856, 217780750649824, 217780817758688, 217780750649824, 217780817758688, 508051954600416, 508052155927008, 508051954600416, 213382637029856, 92771453919881947358707780257494331021100324259, 1876879208075271733498759788092203812639504769497528149263869684502823616951994276955332644367107242349024359440393880627426377469312358756198419820851999116913466202693210406754891122493985757847142949224305386983375653189586502961182799993462887192494372356582760, 1876879208949581785934786721940391268395726591038037872449558331885070058252123609924874920562249865083348815032265021214592107132361735205638712171470288262529631267778833527763084968916691564774008561731363761465421939419543072156576780920788271696478484606782760, 213382637029856, 508052155927008, 213382637029856, 213382637029856, 217780750649824, 217780817758688, 217780750649824, 217780817758688, 508051954600416, 508052155927008, 508051954600416, 213382637029856, 92771453920214904662411888528471387637753579939, 290417640212960, 9131526624, 290417640212960, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_10 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 1, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [91355710535732650856326345094137981503366273314, 91355710578267947038356303084117157806513101090, 91389161781385565586338194367653946778868292898, 91433769609874059566207907049365842936305064226, 16641875742049768145339711637466616029266124783895409550612947023435344626204275227724954354824983300, 91389168204215283051213222515049932324592459042, 154352606513632, 154352942057952, 154352606513632, 154352942057952, 154215234669024, 154352942057952, 154215234669024, 154215234669024, 154352807840224, 154352942057952, 154352807840224, 154352942057952, 91389161951526750314458026327570651991455604002, 16641875741928918598441933840464897141590733784207801248283017844035591639734875787835536075512820484, 143013892852192, 145281971128800, 143013892852192, 140746083011040, 140746217228768, 140746083011040, 140746217228768, 140746217228768, 145281836911072, 145281836911072, 145281836911072, 140746083011040, 145282105346528, 140746619881952, 145282105346528, 145282105346528, 154215637322208, 154353076275680, 154215637322208, 140746619881952] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_11 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 1, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [91388803123781215510914772519270130402697715106, 72645148674528, 290348652300768, 72645148674528, 72645148674528, 147412006472160, 217780817758688, 147412006472160, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 184115654702207106797019883517854423331975070115, 435827583224288, 283740998112, 435827583224288, 283740998112, 283606780384, 283472562656, 283606780384, 283472562656, 283740998112, 283472562656, 283740998112, 283472562656, 72645148674528, 290348652300768, 72645148674528, 72645148674528, 147412006472160, 217780817758688, 147412006472160, 77314132448, 290348652300768, 77314132448, 290348652300768, 77314132448, 184115654702540064100724020123066405963518050723, 72645148674528, 8863091168, 72645148674528, 8594655712, 8728873440, 8594655712, 8728873440, 8594655712, 8863091168, 8594655712, 8863091168, 8594655712, 145282105346528, 9131526624, 145282105346528, 9131526624, 284009433568, 9131526624, 284009433568, 9131526624] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_12 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 0, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_13 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 0, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_14 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 1, false⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_15 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 1, true⟩) 103 ⟨3, [0, 1], 1, [1]⟩ 4 [558887340512] = some [] := by
  decide +kernel

private theorem solve_1_1_3 (N : Machine4) (h01 : N 0 1 = none)
    (hAlive : ∀ q a, ¬ (q = 0 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 3) (q1 := 3) (a1 := 1) (rem1 := 103) (cur1 := ⟨3, [0, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h01 hAlive h107 hm
  intro m hmem N h01 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_3_0 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_1 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_2 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_3 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_4 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_5 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_6 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_7 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_8 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_9 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_10 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_11 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_12 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_13 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_14 N h01 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_15 N h01 hAlive h107 hm' hsum1 hrun1

end OMA.BB4Hole00

open Turing Turing.BusyBeaver OMA.BB4Hole00 in
lemma step_H1 :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b c q u v N h107
  have h01 : N 0 1 = none := rfl
  have hAlive : ∀ r s, ¬ (r = 0 ∧ s = 1) →
      ∃ r' w d, N r s = some (some r', Stmt.write w d) := by
    intro r s hne
    fin_cases s
    · cases hs : (v r).2 with
      | write w d => exact ⟨(v r).1, w, d, by simp [N, hs]⟩
    · have hr0 : r ≠ 0 := fun h => hne ⟨h, rfl⟩
      cases hs : (u r).2 with
      | write w d => exact ⟨(u r).1, w, d, by simp [N, hr0, hs]⟩
  have hm : Matches N (baseTable b c q) := by
    intro r s m hget
    fin_cases r <;> fin_cases s <;> simp [baseTable, Table.get] at hget <;> subst hget <;> rfl
  fin_cases b <;> fin_cases c <;> fin_cases q
  · exact checkTree_sound tv_0_0_0 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_0_1 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_0_2 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_0_3 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_0_1_0 N h01 hAlive h107 hm
  · exact solve_0_1_1 N h01 hAlive h107 hm
  · exact solve_0_1_2 N h01 hAlive h107 hm
  · exact solve_0_1_3 N h01 hAlive h107 hm
  · exact checkTree_sound tv_1_0_0 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_1_0_1 N h01 hAlive h107 hm
  · exact checkTree_sound tv_1_0_2 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_1_0_3 N h01 hAlive h107 hm
  · exact checkTree_sound tv_1_1_0 N h01 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_1_1_1 N h01 hAlive h107 hm
  · exact solve_1_1_2 N h01 hAlive h107 hm
  · exact solve_1_1_3 N h01 hAlive h107 hm


/- Inlined Child 2: hole0 1 -/

namespace BlankTapeEncoding

open Turing Turing.BusyBeaver

def instructionCode (entry : Fin 4 × Stmt (Fin 2)) : ℕ :=
  4 * entry.1.val + 2 * entry.2.symbol.val + match entry.2.dir with
    | .left => 0
    | .right => 1

def instruction (a : ℕ) : Fin 4 × Stmt (Fin 2) :=
  (⟨a / 4 % 4, Nat.mod_lt _ (by decide)⟩,
    .write ⟨a / 2 % 2, Nat.mod_lt _ (by decide)⟩
      (if a % 2 = 0 then .left else .right))

theorem instructionCode_lt (p : Fin 4 × Stmt (Fin 2)) : instructionCode p < 16 := by
  obtain ⟨q, ⟨s,d⟩⟩ := p
  have hq := q.isLt
  have hs := s.isLt
  cases d <;> simp only [instructionCode] <;> omega

theorem instruction_roundtrip (p : Fin 4 × Stmt (Fin 2)) :
    instruction (instructionCode p) = p := by
  obtain ⟨q, ⟨s,d⟩⟩ := p
  have hq := q.isLt
  have hs := s.isLt
  cases d
  · have h1 : (4*q.val + 2*s.val)/4%4 = q.val := by omega
    have h2 : (4*q.val + 2*s.val)/2%2 = s.val := by omega
    have h3 : (4*q.val + 2*s.val)%2 = 0 := by omega
    simp [instructionCode, instruction, h1, h2, h3]
  · have h1 : (4*q.val + 2*s.val+1)/4%4 = q.val := by omega
    have h2 : (4*q.val + 2*s.val+1)/2%2 = s.val := by omega
    have h3 : (4*q.val + 2*s.val+1)%2 ≠ 0 := by omega
    simp [instructionCode, instruction, h1, h2, h3]

def machineCode (b c : Fin 2) (q : Fin 4) (u : Fin 4 → Fin 4 × Stmt (Fin 2)) : ℕ :=
  instructionCode (u 1) + 16*instructionCode (u 2) + 256*instructionCode (u 3) +
    4096*q.val + 16384*b.val + 32768*c.val

theorem machineCode_lt (b c : Fin 2) (q : Fin 4) (u : Fin 4 → Fin 4 × Stmt (Fin 2)) :
    machineCode b c q u < 65536 := by
  have hb := b.isLt
  have hc := c.isLt
  have hq := q.isLt
  have e1 := instructionCode_lt (u 1)
  have e2 := instructionCode_lt (u 2)
  have e3 := instructionCode_lt (u 3)
  unfold machineCode
  omega

def digit (key : ℕ) : ℕ → ℕ
  | 0 => 7
  | 1 => 16
  | 2 => 11
  | 3 => key % 16
  | 4 => 13+2*(key / 16384 % 2)
  | 5 => key / 16 % 16
  | 6 => 4*(key / 4096 % 4)+2*(key / 32768 % 2)
  | _ => key / 256 % 16

def action (i : ℕ) : Option (Option (Fin 4) × Stmt (Fin 2)) :=
  if i = 16 then none else some (some (instruction i).1, (instruction i).2)

def machine (key : ℕ) : Machine (Fin 2) (Fin 4) :=
  fun r s => action (digit key (2*r.val+s.val))

theorem action_encode (p : Fin 4 × Stmt (Fin 2)) :
    action (instructionCode p) = some (some p.1, p.2) := by
  have h := instructionCode_lt p
  simp [action, instruction_roundtrip, show instructionCode p ≠ 16 by omega]

theorem machine_eq (b c : Fin 2) (q : Fin 4) (u : Fin 4 → Fin 4 × Stmt (Fin 2)) :
    machine (machineCode b c q u) =
      (fun r s =>
        let v : Fin 4 → Fin 4 × Stmt (Fin 2) :=
          ![(1,.write 1 .right),(2,.write 1 .right),(3,.write b .right),(q,.write c .left)]
        if s = 0 then some (some (v r).1, (v r).2)
        else if r = 0 then none else some (some (u r).1, (u r).2)) := by
  let k := machineCode b c q u
  have hb := b.isLt
  have hc := c.isLt
  have hq := q.isLt
  have e1 := instructionCode_lt (u 1)
  have e2 := instructionCode_lt (u 2)
  have e3 := instructionCode_lt (u 3)
  have h1 : k % 16 = instructionCode (u 1) := by dsimp [k, machineCode]; omega
  have h2 : k / 16 % 16 = instructionCode (u 2) := by dsimp [k, machineCode]; omega
  have h3 : k / 256 % 16 = instructionCode (u 3) := by dsimp [k, machineCode]; omega
  have h4 : k / 16384 % 2 = b.val := by dsimp [k, machineCode]; omega
  have h5 : k / 4096 % 4 = q.val := by dsimp [k, machineCode]; omega
  have h6 : k / 32768 % 2 = c.val := by dsimp [k, machineCode]; omega
  change machine k = _
  funext r s
  fin_cases r
  · fin_cases s
    · change action 7 = some (some 1, .write 1 .right)
      exact action_encode (1,.write 1 .right)
    · change action 16 = none
      exact if_pos rfl
  · fin_cases s
    · change action 11 = some (some 2, .write 1 .right)
      exact action_encode (2,.write 1 .right)
    · change action (k % 16) = some (some (u 1).1, (u 1).2)
      rw [h1, action_encode]
  · fin_cases s
    · change action (13+2*(k / 16384 % 2)) = some (some 3, .write b .right)
      rw [h4]
      have h : 13 + 2*b.val = instructionCode (3,.write b .right) := by
        change 13 + 2*b.val = 4*3 + 2*b.val + 1
        omega
      rw [h, action_encode]
    · change action (k / 16 % 16) = some (some (u 2).1, (u 2).2)
      rw [h2, action_encode]
  · fin_cases s
    · change action (4*(k / 4096 % 4)+2*(k / 32768 % 2)) = some (some q, .write c .left)
      rw [h5,h6]
      exact action_encode (q,.write c .left)
    · change action (k / 256 % 16) = some (some (u 3).1, (u 3).2)
      rw [h3, action_encode]

def hasHalted (key : ℕ) : Bool :=
  ((machine key).multiStep (Machine.init []) 107).isNone

end BlankTapeEncoding

namespace BlankTapeEncoding

open Turing Turing.BusyBeaver

structure Certificate where
  n : ℕ
  m : ℕ
  leftTable : ℕ
  rightTable : ℕ
  states : ℕ
  actions : ℕ

def each (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p

theorem each_of {n i : ℕ} {p : ℕ → Bool} (h : each n p = true) (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def get (w b i : ℕ) : ℕ := Nat.land (Nat.shiftRight w (b*i)) (2^b-1)

def leftNext (c : Certificate) (s i : ℕ) : ℕ := get c.leftTable 7 (s*c.n+i) % c.n
def rightNext (c : Certificate) (s j : ℕ) : ℕ := get c.rightTable 7 (s*c.m+j) % c.m

def safe (c : Certificate) (qa i j : ℕ) : Bool :=
  c.states.testBit (qa*c.n*c.m+i*c.m+j)

def permits (c : Certificate) (qa cmd : ℕ) : Bool :=
  c.actions.testBit (17*qa+cmd)

def successorOk (c : Certificate) (qa cmd s t i j : ℕ) : Bool :=
  let il := leftNext c s i
  let jr := rightNext c t j
  if safe c qa il jr then
    let w := cmd / 2 % 2
    let r := cmd / 4 % 4
    decide (cmd < 16) &&
      if cmd % 2 = 0 then safe c (2*r+s) i (rightNext c w jr)
      else safe c (2*r+t) (leftNext c w il) j
  else true

def transitionsOk (c : Certificate) : Bool :=
  each 8 fun qa => each 17 fun cmd => !(permits c qa cmd) ||
    (each 2 fun s => each 2 fun t => each c.n fun i => each c.m fun j =>
      successorOk c qa cmd s t i j)

def accepts (c : Certificate) (k : ℕ) : Bool :=
  each 8 fun qa => permits c qa (digit k qa)

def correct (c : Certificate) : Bool :=
  decide (0 < c.n ∧ 0 < c.m ∧ leftNext c 0 0 = 0 ∧ rightNext c 0 0 = 0) &&
    (safe c 0 0 0 && transitionsOk c)

theorem digit_bound (k qa : ℕ) : digit k qa < 17 := by
  fun_cases digit k qa <;> omega

def Certifies (N : Machine (Fin 2) (Fin 4)) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
    (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
    L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
    ∀ q a s t i j, S q a (L s i) (R t j) = true →
      ∃ r w d, N q a = some (some r, Stmt.write w d) ∧
        (match d with
         | .left => S r s i (R w (R t j))
         | .right => S r t (L w (L s i)) j) = true

theorem soundCertificate (c : Certificate) (k : ℕ)
    (h : correct c = true) (allowed : accepts c k = true) : Certifies (machine k) := by
  unfold correct at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn,hm,hl,hr⟩,hh,ht⟩ := h
  let L (s : Fin 2) (i : Fin c.n) : Fin c.n :=
    ⟨leftNext c s.val i.val, Nat.mod_lt _ hn⟩
  let R (t : Fin 2) (j : Fin c.m) : Fin c.m :=
    ⟨rightNext c t.val j.val, Nat.mod_lt _ hm⟩
  let S (q : Fin 4) (a : Fin 2) (i : Fin c.n) (j : Fin c.m) : Bool :=
    safe c (2*q.val+a.val) i.val j.val
  refine ⟨c.n,c.m,⟨0,hn⟩,⟨0,hm⟩,L,R,S,Fin.ext hl,Fin.ext hr,hh,?_⟩
  intro q a s t i j hsafe
  let qa := 2*q.val+a.val
  let cmd := digit k qa
  have hqa : qa < 8 := by
    have hq := q.isLt
    have ha := a.isLt
    dsimp [qa]
    omega
  have hpermit : permits c qa (digit k qa) = true :=
    each_of (p := fun d => permits c d (digit k d)) allowed hqa
  unfold transitionsOk at ht
  have htransition := each_of (each_of ht hqa) (digit_bound k qa)
  rw [hpermit, Bool.not_true, Bool.false_or] at htransition
  have hstep := each_of (each_of (each_of (each_of htransition s.isLt) t.isLt) i.isLt) j.isLt
  change safe c qa (leftNext c s.val i.val) (rightNext c t.val j.val) = true at hsafe
  unfold successorOk at hstep
  simp only [hsafe, if_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
  have hcmd : cmd ≠ 16 := by omega
  refine ⟨(instruction cmd).1, (instruction cmd).2.symbol, (instruction cmd).2.dir, ?_, ?_⟩
  · change action cmd = _
    simp [action, hcmd]
  · change (match if cmd % 2 = 0 then Dir.left else Dir.right with
      | .left => safe c (2*(cmd/4%4)+s.val) i.val
          (rightNext c (cmd/2%2) (rightNext c t.val j.val))
      | .right => safe c (2*(cmd/4%4)+t.val)
          (leftNext c (cmd/2%2) (leftNext c s.val i.val)) j.val) = true
    by_cases d : digit k qa % 2 = 0
    · simpa only [cmd, if_pos d] using hstep.2
    · simpa only [cmd, if_neg d] using hstep.2

end BlankTapeEncoding

namespace KeyBitmap

def row (width : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2^width-1 else 0) ||| (row width bs <<< width)

theorem row_bit {width : ℕ} (hw : 0 < width) (bs : List Bool) (k : ℕ) :
    (row width bs).testBit k = (bs[k/width]?).getD false := by
  induction bs generalizing k with
  | nil => simp [row]
  | cons b bs ih =>
    by_cases hk : k < width
    · have hm : k/width=0 := Nat.div_eq_of_lt hk
      cases b <;> simp [row, hm, hk, Nat.not_le_of_lt hk, Nat.testBit_shiftLeft]
    · have hle : width ≤ k := Nat.le_of_not_gt hk
      have ha : k-width+width=k := by omega
      have hd : k/width = (k-width)/width+1 := by
        calc
          k/width = (k-width+width)/width := by rw [ha]
          _ = _ := Nat.add_div_right _ hw
      cases b <;> simp [row, hd, hk, hle, ih, Nat.testBit_shiftLeft]

def repeatWord (width w : ℕ) : ℕ → ℕ
  | 0 => w
  | n+1 =>
    let lower := repeatWord width w n
    lower ||| (lower <<< (width*2^n))

theorem repeat_bound {width w : ℕ} (h : w < 2^width) (n : ℕ) :
    repeatWord width w n < 2^(width*2^n) := by
  induction n with
  | zero => simpa [repeatWord] using h
  | succ n ih =>
    let d := width*2^n
    have hs : width*2^(n+1) = d+d := by rw [pow_succ, ← Nat.mul_assoc]; dsimp [d]; omega
    rw [repeatWord, hs]
    have hlow : repeatWord width w n < 2^(d+d) := by
      apply lt_of_lt_of_le ih
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hhigh : repeatWord width w n <<< d < 2^(d+d) := by
      rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by positivity)
    exact Nat.or_lt_two_pow hlow hhigh

theorem repeat_bit {width w : ℕ} (h : w < 2^width) (n k : ℕ)
    (hk : k < width*2^n) : (repeatWord width w n).testBit k = w.testBit (k%width) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hk
    rw [repeatWord, Nat.mod_eq_of_lt hk]
  | succ n ih =>
    let d := width*2^n
    have hs : width*2^(n+1) = d+d := by rw [pow_succ, ← Nat.mul_assoc]; dsimp [d]; omega
    rw [hs] at hk
    change (repeatWord width w n ||| repeatWord width w n <<< d).testBit k = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hkd : k < d
    · simp [Nat.not_le_of_lt hkd, ih k hkd]
    · have hd : d ≤ k := Nat.le_of_not_gt hkd
      have hx : k-d < d := by omega
      have hb : (repeatWord width w n).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        exact (repeat_bound h n).trans_le (Nat.pow_le_pow_right (by decide) hd)
      have hp : d%width = 0 := Nat.mul_mod_right _ _
      have hmod : k%width = (k-d)%width := by
        have he : k=k-d+d := by omega
        calc
          k%width = (k-d+d)%width := congrArg (· % width) he
          _ = (k-d)%width := by simp [Nat.add_mod, hp]
      simp [hd, hmod, hb, ih _ hx]

def repeatFactor (width : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => repeatFactor width n * (1 + 2^(width*2^n))

theorem repeat_factor {width w : ℕ} (h : w < 2^width) (n : ℕ) :
    repeatWord width w n = w * repeatFactor width n := by
  induction n with
  | zero => simp [repeatWord, repeatFactor]
  | succ n ih =>
    let lower := repeatWord width w n
    let d := width*2^n
    have hl := repeat_bound h n
    have hor := Nat.shiftLeft_add_eq_or_of_lt hl lower
    change lower ||| (lower <<< d) = _
    rw [Nat.or_comm, ← hor, Nat.shiftLeft_eq,
      show lower * 2^d + lower = lower * (1+2^d) by ring]
    rw [repeatFactor, show lower = w*repeatFactor width n from ih, Nat.mul_assoc]


theorem row_bound {width : ℕ} (hw : 0 < width) (bs : List Bool) :
    row width bs < 2^(width*bs.length) := by
  by_contra! h
  obtain ⟨i,hi,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  have hn : bs.length ≤ i/width := (Nat.le_div_iff_mul_le hw).mpr (by simpa [Nat.mul_comm] using hi)
  have he : (bs[i/width]?) = none := List.getElem?_eq_none hn
  simp [row_bit hw, he] at hbit

def coordinate (width steps times : ℕ) (accept : ℕ → Bool) : ℕ :=
  row width ((List.range steps).map accept) * repeatFactor (width*steps) times

theorem coordinate_bit {width steps times k : ℕ} (hw : 0 < width) (hs : 0 < steps)
    (hk : k < width*steps*2^times) (accept : ℕ → Bool) :
    (coordinate width steps times accept).testBit k = accept (k/width%steps) := by
  have len : ((List.range steps).map accept).length = steps := by simp
  have hbound := row_bound hw ((List.range steps).map accept)
  rw [len] at hbound
  have hi : k%(width*steps)/width < steps := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    simpa [Nat.mul_comm] using (Nat.mod_lt k (Nat.mul_pos hw hs))
  have rem : k%(width*steps)/width = k/width%steps := by
    exact (Nat.mod_mul_right_div_self k width steps)
  rw [coordinate, ← repeat_factor hbound times, repeat_bit hbound times k hk, row_bit hw]
  rw [List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, rem]

end KeyBitmap

namespace BlankTapeEncoding

open Turing Turing.BusyBeaver KeyBitmap

def permission (w q a : ℕ) : Bool := w.testBit (17*q+a)

def sharedAllowed (w k : ℕ) : Bool := each 8 fun qa => permission w qa (digit k qa)

def guardedTrace (w key : ℕ) (start : Cfg (Fin 2) (Fin 4)) :
    ℕ → Bool × Option (Cfg (Fin 2) (Fin 4))
  | 0 => (true, some start)
  | n+1 =>
    match guardedTrace w key start n with
    | (ok, none) => (ok,none)
    | (ok, some config@⟨none, _⟩) => (ok, (machine key).step config)
    | (ok, some config@⟨some q,t⟩) =>
      let qa := 2*q.val+t.1.val
      let exactRow := get w 17 qa == 2^(digit key qa)
      (ok && exactRow, (machine key).step config)

theorem exactPermission {w q a b : ℕ}
    (ha : a < 17) (h : get w 17 q = 2^b) (hw : permission w q a = true) : a = b := by
  have hb : (get w 17 q).testBit a = true := by
    change ((w >>> (17*q)) &&& (2^17-1)).testBit a = true
    simp only [ Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      ha, decide_true, Bool.and_true]
    unfold permission at hw
    simpa only [Nat.add_comm] using hw
  rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  exact hb.symm

theorem guardedTrace_sound (w rep k : ℕ) (cfg : Cfg (Fin 2) (Fin 4))
    (halves : sharedAllowed w k = true) (n : ℕ)
    (h : (guardedTrace w rep cfg n).1 = true) :
    (machine k).multiStep cfg n = (guardedTrace w rep cfg n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ]
    have g := h
    unfold guardedTrace at g ⊢
    generalize eq : guardedTrace w rep cfg n = step at g ⊢
    obtain ⟨ok, next⟩ := step
    cases next with
    | none =>
      have last := ih (by simpa [eq] using g)
      simp [eq] at last
      simp [last, Machine.step]
    | some current =>
      obtain ⟨q,t⟩ := current
      cases q with
      | none =>
        have last := ih (by simpa [eq] using g)
        simp [eq] at last
        simp [last, Machine.step]
      | some q =>
        let qa := 2*q.val+t.1.val
        change (ok && (get w 17 qa == 2^digit rep qa)) = true at g
        rw [Bool.and_eq_true_iff, beq_iff_eq] at g
        have last := ih (by simpa [eq] using g.1)
        simp [eq] at last
        have hi : qa < 8 := by
          have hq := q.isLt
          have ht := t.1.isLt
          dsimp [qa]
          omega
        have hp : permission w qa (digit k qa) = true := each_of (p := fun qa => permission w qa (digit k qa)) halves hi
        have hd := exactPermission (digit_bound k qa) g.2 hp
        rw [last]
        change (machine k).step ⟨some q,t⟩ = (machine rep).step ⟨some q,t⟩
        simp only [Machine.step, machine]
        exact congrArg (fun x => (action x).map _) hd

end BlankTapeEncoding

namespace BlankTapeEncoding

private theorem each_intro {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = true) :
    each n p = true :=
  List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi)

def transitionsFast (c : Certificate) : Bool :=
  each 8 fun qa => each 2 fun s => each 2 fun t => each c.n fun i => each c.m fun j =>
    let li := leftNext c s i
    let rj := rightNext c t j
    if safe c qa li rj then
      each 17 fun cmd =>
        let w := cmd/2%2
        let r := cmd/4%4
        !(permits c qa cmd) ||
          (decide (cmd < 16) &&
            if cmd%2 = 0 then safe c (2*r+s) i (rightNext c w rj)
            else safe c (2*r+t) (leftNext c w li) j)
    else true

theorem transitionsFast_sound (c : Certificate) (h : transitionsFast c = true) :
    transitionsOk c = true := by
  unfold transitionsOk
  apply each_intro
  intro qa hqa
  apply each_intro
  intro cmd hcmd
  by_cases hp : permits c qa cmd = true
  · rw [hp, Bool.not_true, Bool.false_or]
    apply each_intro
    intro s hs
    apply each_intro
    intro t ht
    apply each_intro
    intro i hi
    apply each_intro
    intro j hj
    unfold transitionsFast at h
    have hv := each_of (each_of (each_of (each_of (each_of h hqa) hs) ht) hi) hj
    by_cases safeNow : safe c qa (leftNext c s i) (rightNext c t j) = true
    · simp only [safeNow,if_true] at hv
      have actionSafe := each_of hv hcmd
      simp only [hp,Bool.not_true,Bool.false_or] at actionSafe
      simpa only [successorOk,safeNow,if_true] using actionSafe
    · simp only [successorOk,safeNow,Bool.false_eq_true,if_false]
  · have hh : permits c qa cmd = false := Bool.eq_false_iff.mpr hp
    simp [hh]

def correctFast (c : Certificate) : Bool :=
  decide (0 < c.n ∧ 0 < c.m ∧ leftNext c 0 0 = 0 ∧ rightNext c 0 0 = 0) &&
    (safe c 0 0 0 && transitionsFast c)

theorem correctFast_sound (c : Certificate) (h : correctFast c = true) :
    correct c = true := by
  simp only [correctFast, Bool.and_eq_true_iff] at h
  simp only [correct, Bool.and_eq_true_iff]
  exact ⟨h.1, h.2.1, transitionsFast_sound c h.2.2⟩

end BlankTapeEncoding

namespace BlankTapeEncoding

open Turing Turing.BusyBeaver

inductive Outcome where
  | invariance (c : Certificate)
  | halting (permissions representative time : ℕ)

def Outcome.permissions : Outcome → ℕ
  | .invariance c => c.actions
  | .halting a _ _ => a

def Outcome.valid : Outcome → Bool
  | .invariance c => correctFast c
  | .halting a rep n =>
      let (sound,last) := guardedTrace a rep (Machine.init []) n
      decide (n ≤ 107) && (sound && last.isNone)

theorem Outcome.sound (row : Outcome) (k : ℕ) (h : row.valid = true)
    (allowed : sharedAllowed row.permissions k = true)
    (alive : ∃ r T, (machine k).multiStep (Machine.init []) 107 = some ⟨some r,T⟩) :
    Certifies (machine k) := by
  cases row with
  | invariance c => exact soundCertificate c k (correctFast_sound c h) allowed
  | halting a rep n =>
    change (decide (n ≤ 107) && ((guardedTrace a rep (Machine.init []) n).1 &&
        (guardedTrace a rep (Machine.init []) n).2.isNone)) = true at h
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
    have eq := guardedTrace_sound a rep k (Machine.init []) allowed n h.2.1
    rw [Option.eq_none_of_isNone h.2.2] at eq
    have noneAt := Machine.multiStep_eq_none_mono eq h.1
    obtain ⟨r,t,hr⟩ := alive
    rw [noneAt] at hr
    exact False.elim (Option.some_ne_none _ hr.symm)

end BlankTapeEncoding

namespace BlankTapeEncoding

open Turing Turing.BusyBeaver KeyBitmap

def highAllowed (a h : ℕ) : Bool :=
  permission a 0 7 && permission a 1 16 && permission a 2 11 &&
    permission a 4 (13+2*(h/64%2)) &&
    permission a 6 (4*(h/16%4)+2*(h/128%2)) && permission a 7 (h%16)

def lowBitmap (a : ℕ) : ℕ :=
  coordinate 1 16 4 (permission a 3) &&& coordinate 16 16 0 (permission a 5)

theorem lowBitmap_bit (a l : ℕ) (hl : l < 256) :
    (lowBitmap a).testBit l = (permission a 3 (l%16) && permission a 5 (l/16%16)) := by
  have h1 : l < 1*16*2^4 := hl
  have h2 : l < 16*16*2^0 := hl
  rw [lowBitmap, Nat.testBit_and, coordinate_bit (by decide) (by decide) h1,
    coordinate_bit (by decide) (by decide) h2, Nat.div_one]

theorem combineByte (a k : ℕ) (high : highAllowed a (k/256) = true)
    (low : (lowBitmap a).testBit (k%256) = true) : sharedAllowed a k = true := by
  rw [lowBitmap_bit a _ (Nat.mod_lt _ (by decide : 0 < 256))] at low
  rw [Nat.mod_mod_of_dvd k (by decide : 16 ∣ 256),
    show k%256/16=k/16%16 from Nat.mod_mul_right_div_self k 16 16] at low
  simp only [Nat.mod_mod] at low
  simp only [highAllowed, Nat.div_div_eq_div_mul] at high
  unfold sharedAllowed each
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.all_cons,List.all_nil,Bool.and_true,digit]
  have eq :
      (permission a 0 7 && (permission a 1 16 &&
        (permission a 2 11 && (permission a 3 (k%16) &&
          (permission a 4 (13+2*(k/16384%2)) && (permission a 5 (k/16%16) &&
            (permission a 6 (4*(k/4096%4)+2*(k/32768%2)) && permission a 7 (k/256%16))))))))
      = ((permission a 0 7 && permission a 1 16 && permission a 2 11 &&
          permission a 4 (13+2*(k/16384%2)) && permission a 6 (4*(k/4096%4)+2*(k/32768%2)) &&
          permission a 7 (k/256%16)) && (permission a 3 (k%16) && permission a 5 (k/16%16))) := by
    ac_rfl
  exact eq.trans (by rw [high,low]; rfl)

def lookupRow (rows : List (List Outcome)) (i : ℕ) : Option Outcome :=
  (rows[i/32]?.getD [])[i%32]?

theorem lookupRow_mem {rows : List (List Outcome)} {i : ℕ} {row : Outcome}
    (h : lookupRow rows i = some row) : ∃ g ∈ rows, row ∈ g := by
  unfold lookupRow at h
  generalize hr : rows[i/32]? = group at h
  cases group with
  | none => simp at h
  | some g =>
    exact ⟨g,List.mem_of_getElem? hr,List.mem_of_getElem? h⟩

def byteCover (rows : List (List Outcome)) (high : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is =>
    match lookupRow rows i with
    | none => byteCover rows high is
    | some row =>
      let tail := byteCover rows high is
      let mask := row.permissions
      if highAllowed mask high then lowBitmap mask ||| tail else tail

theorem byteCover_sound (rows : List (List Outcome)) (h l : ℕ) (indices : List ℕ)
    (b : (byteCover rows h indices).testBit l = true) :
    ∃ g ∈ rows, ∃ row ∈ g, highAllowed row.permissions h = true ∧ (lowBitmap row.permissions).testBit l = true := by
  induction indices with
  | nil => simp [byteCover] at b
  | cons i rest ih =>
    rw [byteCover] at b
    generalize hg : lookupRow rows i = result at b
    cases result with
    | none => exact ih b
    | some row =>
      by_cases hallow : highAllowed row.permissions h = true
      · simp only [hallow, if_true, Nat.testBit_or, Bool.or_eq_true] at b
        rcases b with first | rest
        · obtain ⟨g,hg',hr⟩ := lookupRow_mem hg
          exact ⟨g,hg',row,hr,hallow,first⟩
        · exact ih rest
      · have hb : highAllowed row.permissions h = false := Bool.eq_false_iff.mpr hallow
        simp only [hb,Bool.false_eq_true,if_false] at b
        exact ih b

theorem byteCertificate (rows : List (List Outcome)) (indices : ℕ → List ℕ) (k : ℕ) (hk : k < 65536)
    (hcover : ∀ h < 256, byteCover rows h (indices h) = 2^256-1)
    (hvalid : rows.all (·.all Outcome.valid) = true)
    (alive : ∃ r T, (machine k).multiStep (Machine.init []) 107 = some ⟨some r,T⟩) :
    Certifies (machine k) := by
  have hh : k/256 < 256 := by omega
  have hl : k%256 < 256 := Nat.mod_lt _ (by decide)
  have test : (byteCover rows (k/256) (indices (k/256))).testBit (k%256) = true := by
    rw [hcover (k/256) hh, Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hl
  obtain ⟨g,hg,row,hr,high,low⟩ := byteCover_sound rows _ _ _ test
  have valid := List.all_eq_true.mp (List.all_eq_true.mp hvalid g hg) row hr
  exact row.sound k valid (combineByte row.permissions k high low) alive

end BlankTapeEncoding

namespace BlankTapeEncoding

private def group0 : List Outcome := [
.invariance ⟨1,1,0x0,0x0,0xfd,0x7ff815541ffe0a0007ff80200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0x1040405,0x7fff80005fffe20007fff8200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x5151,0x5d5d04041fffea0005d5d0200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x1511,0x7fff804015754a0007fff8200200000080⟩,
.invariance ⟨1,2,0x0,0x204000,0xff31,0x7f8015401fe00a00000078200200000080⟩,
.invariance ⟨2,1,0x204000,0x0,0x5ff3,0x17fa815545fe0200017f80200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0x1040501,0x7fff80041fffe20002aa28200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x1151,0x7fff80041fffea000555d0200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0x1050401,0x7fff80400a8aa20007fff8200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x5111,0x5d5504001fffea0007fff8200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0xf111,0x70001400001fea0007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1008208013,0x7fff80011fffe200014010200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101a008001,0x44101000abfe20007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120801a001,0x7fff80100410420007aaf8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101a008009,0x481001abfe20007fff8200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x496c1,0x7fff801014234a00005500200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x100820801b,0x7fff80011fffe200000040200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x253241,0x5f5d010014140a0005f5d0200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120801a009,0x7fff80100001020007aaf8200200000080⟩,
.invariance ⟨1,3,0x0,0x1010208100,0x596c1,0x78054015c0a00005700200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0xb111,0x28001000001fea0007fff8200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x25b041,0x55010001400a0007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x1008608013,0x7fff80011fffe200000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x10086c9013,0x7fff80011fffe200000100200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0x330e0401,0x12000100001fe20007fff8200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x1551,0x7fff804415774a00055dd0200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1008249013,0x6d7580011fffe200000080200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x5511,0xd5044002154a0007fff8200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ff0e01,0x17a0011005e00200000078200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x2494c1,0x5df50010177d4a00055000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1009208013,0x7fff80011ea36200001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x204081000c100,0xf00000dd0ffd999000001,0x3fd780101fffe800000080200200000080⟩
]

private def group1 : List Outcome := [
.invariance ⟨1,3,0x0,0x810200100,0xfc7b41,0x780814040001ea0007d080200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c703a02d001,0x801001a1fe20007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x38dac008001,0x7f81000020080007fff8200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0x330f0401,0x800100001fe20007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120801b001,0x7fff80100004020006a0f8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101a009001,0x1001000abfe20006daf8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101b008001,0x1000100001de20007fff8200200000080⟩,
.invariance ⟨4,1,0x60c081060c100,0x0,0x75333303,0x2a800010aaa020002aa00200200000080⟩,
.invariance ⟨2,1,0x204000,0x0,0xdfa3,0x17c0000145f00200028000200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x253041,0x55010014000a0007fff8200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208000,0x2cb6c3,0x25044400094a0005dd80200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x8008688001,0x7fff80100a80a800000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x80084c9001,0x7fff80100a80a800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x160801a001,0x68570010010002000688f8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x16c901a001,0x68570010004002000688f8200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7f6d01a001,0x68570010002002000680f8200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x88001208001,0x4010001fffe800005050200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x8281008001,0x2a81000100080007fff8200200000080⟩,
.invariance ⟨2,3,0x4000,0x1010208100,0x80c1008001,0x2a81000040080007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x241008208013,0x44100011fffe200008000200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x88201008001,0x40010000001480007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488048008009,0x10010000001280007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488008048009,0x1010001fffe800000048200200000080⟩,
.invariance ⟨1,3,0x0,0x1010208100,0x6c1641,0x5010000001ea00050000200200000080⟩,
.invariance ⟨1,3,0x0,0x1010208100,0x4c1641,0x5010000001ea00000500200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208000,0x2db2c3,0x205044417760a00002050200200000080⟩,
.invariance ⟨1,4,0x0,0x6041810604100,0x55235503,0x705010002020a00007050200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1248208013,0x7fff800101104200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101a208013,0x201001fffe200004010200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ff0c05,0x1780810045e00200068078200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x88041008001,0x10010000010480007fff8200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x88001048001,0x1010001fffe800001010200200000080⟩
]

private def group2 : List Outcome := [
.invariance ⟨2,3,0x204000,0x1020208100,0x4121a01a001,0x2001000010420007fff8200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x16c969a013,0x6805000100480200001200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48008488009,0x480101ffde800010000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210003055540031,0x810001fffe800000040200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210003055540003,0x810001fffe800000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48488008009,0x81000400080007fff8200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x30555432100031,0x7fff801000010800000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x30555432100003,0x7fff801000004800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x8048488009,0x7fff801000002800001000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3a43a005e04000028000001,0x8010000000220007fff8200200000080⟩,
.invariance ⟨1,3,0x0,0x810208100,0x4c1e41,0x5010000001ea00020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4121a01a009,0x2001000001020007fff8200200000080⟩,
.invariance ⟨1,4,0x0,0x60c181060c100,0x11235503,0x5858010000020a00000050200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101a20801b,0x201001fffe200000040200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x2496c1,0xd001002034a00050500200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120825a009,0x7fff801000020200000040200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120825a001,0x7fff801000020200000010200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x120c2000008038008000013,0x200000011fffe200020000200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3f1c2000008038008000013,0x200000011fffe200008000200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x361c4000008038008000013,0x80000011fffe200020000200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x2d145000008038008000013,0x80000011fffe200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x241008209013,0x1000011fffe200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24100820801b,0x400011fffe200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x124820801b,0x7fff800100010200000800200200000080⟩,
.invariance ⟨4,2,0x4081810208100,0x204080,0x545014100040001,0x8004000000220007fff8200200000080⟩,
.invariance ⟨4,2,0x4081810608100,0x204080,0x440004001040001,0x804001fffe200000008200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208000,0x6cb2c3,0x5d8004408014a00020050200200000080⟩,
.invariance ⟨1,2,0x0,0x204080,0x5551,0x8d044402034a00008850200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c703af69013,0x20201011a00a200000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x10c9608013,0x6c75800100508200001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x554100000100320110000321,0x400101efbe800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24120801a001,0x4100100200020002aaf8200200000080⟩
]

private def group3 : List Outcome := [
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x445100000100230010000003,0x100101bfba800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x8488048009,0x206f810000040800000048200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x208001088001,0x50500100880a800040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x80c9688013,0x3ed7801000008800001000200200000080⟩,
.invariance ⟨1,4,0x0,0x60c081060c100,0x23553103,0xd0100000014a00000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc101a0c9001,0x1001000001e200012100200200000080⟩,
.invariance ⟨1,3,0x0,0x1020208100,0x25b241,0x8d010001540a00000850200200000080⟩,
.invariance ⟨1,3,0x0,0x810208100,0x1fd4c1,0x7801000200a00005a00200200000080⟩,
.invariance ⟨4,1,0x60c081060c100,0x0,0x75223303,0x2800010f1a0200028000200200000080⟩,
.invariance ⟨2,1,0x204000,0x0,0xdaf3,0x147800014a000200014780200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x8081048001,0x2022810000040800041410200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x48001088001,0x414100100880a800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24120801a009,0x400100200020002aaf8200200000080⟩,
.invariance ⟨1,4,0x0,0x60c081060c100,0x3753301,0x7801000140a00000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x160869a013,0x6805000101100200000200200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ff0d01,0x1788010405e00200000028200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x8081208001,0x2022810000100800000050200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x868869a001,0x2810000180800000600200200000080⟩,
.invariance ⟨1,4,0x0,0x60c081060c100,0x33553103,0x80100000014a00050000200200000080⟩,
.invariance ⟨1,4,0x0,0x60c081060c100,0x23453103,0x80100000014a00000500200200000080⟩,
.invariance ⟨3,2,0x1000208100,0x204080,0x203001084001,0x2010000001e200028000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x4bf0081c8001,0x1010000001ea00008000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xb3cc0e01,0x1400001008000200000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x73cc0e01,0x1400001002000200000078200200000080⟩,
.invariance ⟨3,3,0x820200100,0x810200100,0xe381c71d2002a80001,0x20000100a000200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x241009208013,0x10000011a0d6200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810204100,0x18e28fda001,0x7801400020800000200200200000080⟩,
.invariance ⟨1,3,0x0,0x810204100,0xfd4c1,0x7805000080a00005a00200200000080⟩,
.invariance ⟨2,1,0x204000,0x0,0xdaa3,0x144000014f10020003c400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc101a608013,0x201001a01e200000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc101a6c9013,0x201001a01e200000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c71ffe28013,0x1382010100008200011000200200000080⟩
]

private def group4 : List Outcome := [
.invariance ⟨2,2,0x204000,0x204000,0x33cc0e05,0x20801045000200068078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ee0e05,0x20801040800200068078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ff0e05,0x20801040400200068078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33dd0e05,0x20801040200200068078200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xe38038fed001,0x402800100000a800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4101b208013,0x201001a016200001000200200000080⟩,
.invariance ⟨1,4,0x0,0x408101060c100,0x11e34501,0x5010000080a00005200200200000080⟩,
.invariance ⟨1,4,0x0,0x6041810604100,0x55335503,0x85010002020a00000850200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x1c783bf6901b,0x202010100014200000080200200000080⟩,
.invariance ⟨3,1,0x820200100,0x0,0xa64485,0x10400001000a0200028000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x481008e08013,0x4000011005e200020000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810208100,0x1012440fc0200001,0x7801400100800002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x38f6dfda001,0x7800400280800000a00200200000080⟩,
.invariance ⟨3,2,0x1000208100,0x204080,0x303001084001,0x2004000001e200028000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xbbcc3f05,0x41010000d040200000008200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c703df69013,0x8000011a00a200000080200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810200100,0x1d21c200003803c02c000013,0x800010044e200020000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810200100,0x1ed1c1000038039029000013,0x800010044e200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7b48e08013,0x6805000104000200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x1688608013,0x6805000101000200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x16c9608013,0x6805000101400200005000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x14c9608013,0x6805000100400200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1249208013,0x6805000100400200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7dace08013,0x6805000100200200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7b6de08013,0x6805000100200200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7f6de9a013,0x6805000100200200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1488e08013,0x6805000100100200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x7f6ce9a013,0x6805000100080200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x10c96c9013,0x6805000100040200001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1248209013,0x6805000100040200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x16086db013,0x6805000100040200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x1249249013,0x6805000100020200000800200200000080⟩
]

private def group5 : List Outcome := [
.invariance ⟨2,3,0x204000,0x810208100,0x1e08fda013,0x6805000100020200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488208008001,0x400100000100800000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xeb81ff02d001,0x100100000020800000078200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100544100000330000001,0x80100000100800000078200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0xc8001208001,0x4010000001e800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488008249001,0x4010000001e800000080200200000080⟩,
.invariance ⟨3,3,0x20204080,0x810208100,0xe000c0040080200001,0x2010000001e800040000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1010208100,0x4810000406d1200001,0x2010000001e800000400200200000080⟩,
.invariance ⟨3,3,0x20204080,0x1010208100,0x4000c00400c0200001,0x2010000001e800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488008048001,0x1010000001e800004000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x68801a0c9001,0x1010000001e800002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488008049001,0x1010000001e800000080200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c0810604100,0x554300320500000330000001,0x40010002000800000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xccec3f05,0x4610010000040800000008200200000080⟩,
.invariance ⟨2,3,0x4000,0x1010208100,0x80c1608001,0x2810000100800005000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810204100,0x18fac49a001,0x7810000080800000800200200000080⟩,
.invariance ⟨2,3,0x4000,0x810208100,0x8fc149a001,0x2810000080800005200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x100220100544110000321,0x2022810000020800000040200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x100220100454010000003,0x2022810000020800000010200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810200100,0xfd70001c0480a00001,0x400000100001e800020000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x6041810604100,0x544500000320220010000001,0x40000100001e800008000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810208100,0x491000040fc0200001,0x4000100001e800020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48008489001,0x1800100000a800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810204100,0x1892c488001,0x7801010000800000800200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1010208100,0x101b440480200001,0x7801001000800002000200200000080⟩,
.invariance ⟨4,3,0x60c1010004000,0x810200100,0x3f0b80025d200082c000001,0x200100000020200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5d71ff02d001,0x100100000020200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xfff1ffe28013,0x100100000008a00050000200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x810200100,0x3a0bf0051ec000029000001,0x80100000020200000078200200000080⟩,
.invariance ⟨1,4,0x0,0x204081000c100,0x2f4df903,0x80100000014a00020000200200000080⟩,
.invariance ⟨2,4,0x204000,0x204081000c100,0x222f00d0fd990001,0x4010000001e200000080200200000080⟩,
.invariance ⟨3,3,0x20208000,0x810208100,0x1c3000040010200001,0x2010000001e200040000200200000080⟩
]

private def group6 : List Outcome := [
.invariance ⟨4,3,0x4081810008100,0x810204100,0x10403000a04002008000001,0x2010000001e200000800200200000080⟩,
.invariance ⟨4,3,0x8101000c000,0x1010208100,0x902800000400da048000001,0x2010000001e200000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4d301a0c9001,0x1010000001e200002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x2323003003550001,0x1010000001e200000080200200000080⟩,
.invariance ⟨4,3,0x4081810008100,0x810208100,0x10407000a04004008000001,0x810000001e200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc101a6c9001,0x5001000001e200000500200200000080⟩,
.invariance ⟨1,4,0x0,0x4081810408100,0x1123b901,0x5010000080a00000500200200000080⟩,
.invariance ⟨1,4,0x0,0x608101060c100,0x11737701,0x5010000140a00000200200200000080⟩,
.invariance ⟨1,4,0x0,0x60c101060c100,0x11337701,0x5010000020a00000500200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810204100,0x120c203802800001a000001,0x2000001008000200000078200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810204100,0x3f1c203802800001a000001,0x2000001002000200000078200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3f0c203a08a00001a000001,0x2000001000800200000078200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810204100,0x361c603802800001a000001,0x800001008000200000078200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810204100,0x3f1c703802800001a000001,0x800001002000200000078200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3f14503a08a00001a000001,0x800001000800200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24120901a001,0x100001002000200000078200200000080⟩,
.invariance ⟨4,2,0x60c081060c100,0x204000,0x3a330d0d000e0001,0x80001008000200000078200200000080⟩,
.invariance ⟨4,2,0x60c081060c100,0x204000,0x35330d0d000e0001,0x80001002000200000078200200000080⟩,
.invariance ⟨4,1,0x20c081040c100,0x0,0xf5ba220b,0x40000010a000200002800200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c703ae28013,0x20201011a00a200010000200200000080⟩,
.invariance ⟨6,3,0xa1418406042850404100,0x810200100,0x71c01c71c0fc0e3f038fc0aaf00000061b,0x10200010a000200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x810204100,0x18f68fdb001,0x7804000020800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc96086db013,0x2001404040800010200200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3fe38002e02038028000003,0x200140000008200028000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3fe3f005e05038028000003,0x80140000008200028000200200000080⟩,
.invariance ⟨4,3,0x4081810608100,0x810204100,0x38e00e00a00002018000005,0x2014000a000200000008200200000080⟩,
.invariance ⟨4,3,0x60c1010608000,0x1020208100,0x904900005a001009000001,0x804000001e200002000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33cc0f01,0x28001405000200000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ee0f01,0x28001400800200000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ff0f01,0x28001400400200000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33dd0f01,0x28001400200200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488208009001,0x400100000040800000070200200000080⟩
]

private def group7 : List Outcome := [
.invariance ⟨2,3,0x204000,0x1020208100,0x488048009001,0x100100000040800000070200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100454110000013000001,0x80100000040800000070200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x155101230332000013000001,0x10010002000800000070200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48488208013,0x2010004000800044010200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xe381ffea8013,0x4120001000008800001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0xe38838fed011,0x4028001000010800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0xe38838fed003,0x4028001000004800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4121a01b001,0x20010000040200000070200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24120801b001,0x10001002000200000070200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4920869a013,0x2001010004a00010000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x704203a00a03a00a000013,0x2000000100880200002200200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5c7038e28013,0x100000010004a200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc7038e28013,0x100000010004a200008000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x704503a00a03a00a000013,0x800000100880200002200200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c7038f69013,0x100200011a00a200000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1fff6de9a013,0x2005000280800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xeb81ffe28013,0x100100000008800061000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488048208013,0x100100000008800004010200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810200100,0xe870001f8ffdb40001,0x2010000000a800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x4b802d1c8001,0x1010000000a800000800200200000080⟩,
.invariance ⟨3,18,0x1020200000,0x1e4080d0e2088f0e3438a06203850604490223030b203858c16241060c10100,0x9159c0023290ec00059159c000006154185506154a43b290ec521f1cefc73bf0001645679159e45670000000000000073bf1cefc73bf,0x8100000014800000800200200000080⟩,
.invariance ⟨8,3,0xe1c3050c0c1810e143840a10100,0x810204100,0x71ff1c0e3f038fff028b6f0000030030db000000000005,0x2001000a000800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xddee3f05,0x810010002040800000008200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48488009001,0x8010004000800000028200200000080⟩,
.invariance ⟨3,12,0x1020200000,0xe2c482122038404101010c1848a0814305000c000,0xd2bd2bcaf15f10bd2b15f15f00fcafcafc8744144144115f15f15f000000000d2bd2bd2b,0x8010002000800000050200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x151001200322010010000003,0x1010002000800018000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x8488208001,0x2810000100800040000200200000080⟩,
.invariance ⟨2,3,0x4000,0x810208100,0x8081e08001,0x2810000100800002000200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x80c1208001,0x2810000100800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x84886c9001,0x2810000100800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x8488249001,0x2810000100800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x86884db001,0x2810000080800000100200200000080⟩
]

private def group8 : List Outcome := [
.invariance ⟨2,3,0x204000,0x1010208100,0x86880c9001,0x2810000040800004000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x384ad1c8001,0x2810000040800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x86880db001,0x2810000040800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x84880c9001,0x2810000040800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x8488049001,0x2810000040800000080200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x608081060c100,0x100320100554330000001,0x2810000020800000400200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810204100,0x303f160ffa680001,0x2810000020800000200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x608081060c100,0x100230110445013000001,0x2810000020800000100200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x204081000c100,0xf00220dd0ddd999000001,0x2810000020800000080200200000080⟩,
.invariance ⟨2,2,0x204000,0x204080,0xcc04a401,0x400000100000a800040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48008488001,0x40000100000a800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1f802d488001,0x8000100000a800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x608008688001,0x4000100000a800040000200200000080⟩,
.invariance ⟨2,2,0x4000,0x204080,0xcc012401,0x2000100000a800040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x6080084c9001,0x1000100000a800040000200200000080⟩,
.invariance ⟨2,2,0x4000,0x204080,0xcc013401,0x800100000a800040000200200000080⟩,
.invariance ⟨3,4,0x20204080,0x60c181060c100,0x140001010100201012000201,0x4001001040800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc960869a013,0x2001001100800010000200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x41001111100210232000003,0x1001004004800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x204081000c100,0xf055d5bb990001,0x2801000020800000800200200000080⟩,
.invariance ⟨3,18,0x1020204000,0x20348111a1c8071e3868b14243850604711122068e0c2420d18101080c10100,0xa79be9e6f051284277000040000109dc0023022218cab022200888004540115004569e6fa79bc144a000000000000004277109dc4277,0x400100000020200000050200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5d71ffe28013,0x100100000008200031000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120100010020010000001,0x40100000014200001000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xbbee3f05,0x210100000840200000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xbbff3f05,0x110100000440200000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xbbdd3f05,0x90100000240200000008200200000080⟩,
.invariance ⟨3,15,0x810200100,0x585142c306141458a10181830214702162c68218144870a10100,0xc3e187c30fa091224e0001048a0914122052a8e5814a224e00008939127224e449c00000000000085410a8215,0x10100000014200000008200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x49702d1c8001,0x1010000000a200000800200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xffee3f05,0x5000010000040a00000008200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x1011002322000454000001,0x4000010000020200000028200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c71ff02d001,0x100010000020200000028200200000080⟩,
.invariance ⟨11,3,0x50a12203090618283022840a081c4070410100,0x810200100,0x7000e38e38e3ffc0e07e3fe001c7e3f000e3f1f801516abc00000000000c361b,0x201000a000200000200200200000080⟩
]

private def group9 : List Outcome := [
.invariance ⟨2,3,0x204000,0x1020208100,0x4949a208013,0x2010004100200040000200200000080⟩,
.invariance ⟨8,3,0xe183850c141810e142070410100,0x810208100,0x7038fff1c0e3f140a2f0071ff0c061b00000004020b,0x2001000800200028000200200000080⟩,
.invariance ⟨2,3,0x4000,0x1010208100,0x16c941a001,0x5001001000200002000200200000080⟩,
.invariance ⟨2,3,0x4000,0x1010208100,0x16c141a001,0x5001000400200002000200200000080⟩,
.invariance ⟨2,3,0x4000,0x810208100,0x7fed41a001,0x5001000200200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x124925b001,0x5001000020200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x810204100,0x3e28fda001,0x5001000020200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x120825b001,0x5001000020200000080200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3a0c2012088038008000013,0x2000000118000200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x7c7838e2801b,0x1000000100014200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0xbc7838e2801b,0x1000000100014200008000200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3d145012088038008000013,0x800000112000200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xfc74bae28013,0x200000110000200022000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x1c783be2801b,0x202010100014200010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48104820801b,0x100000100012200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5c793de28013,0x80000100014200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x1c783df6901b,0x80000100014200000080200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x1204202d008038008000013,0x2040000108000200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x1c7838f6d01b,0x8000100014200000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c7038f6d013,0x800010000a200000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x1c7838f6901b,0x1002000100014200000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x201488208013,0x401000110000200002000200200000080⟩,
.invariance ⟨8,3,0xe1c3050c141810e183840c10100,0x1020204080,0x38e381c0e0700000600c33c0061fe001049000000000005,0x20140000008800002000200200000080⟩,
.invariance ⟨6,3,0x40828206042820808100,0x820204080,0x38038007000080220040c00008000000005,0x20140000008800000800200200000080⟩,
.invariance ⟨3,3,0x20204080,0x810208100,0xe00040040080200001,0x2004000000a800040000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1010208100,0x2410000406d1200001,0x2004000000a800000400200200000080⟩,
.invariance ⟨3,3,0x20204080,0x1010208100,0x2000400400c0200001,0x2004000000a800000100200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810200100,0xf470001f8ffdb40001,0x2004000000a800000080200200000080⟩,
.invariance ⟨3,3,0x20204000,0x810208100,0x93040048fc0240001,0x4000040000a800020000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810208100,0x39012440fc0200093,0x2001404000800002000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1010208100,0x101b440240200001,0x2800401000800002000200200000080⟩,
.invariance ⟨4,3,0x60c1010004000,0x810200100,0x3f1780025d200082c000001,0x200040000020200000028200200000080⟩
]

private def group10 : List Outcome := [
.invariance ⟨4,2,0x60c1010604000,0x204080,0x515011500050001,0x80040000020200000028200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x1020208100,0x9209001201008008000003,0x80040000008200044000200200000080⟩,
.invariance ⟨3,3,0x20208000,0x810208100,0x1c1000040010200001,0x2004000000a200040000200200000080⟩,
.invariance ⟨4,3,0x4081810008100,0x810204100,0x38e07000a04002008000001,0x2004000000a200000800200200000080⟩,
.invariance ⟨4,3,0x8101000c000,0x1010208100,0x482400000400da048000001,0x2004000000a200000400200200000080⟩,
.invariance ⟨4,2,0x4081810008100,0x204080,0x441004101040001,0x804000000a200000800200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33df0d01,0x208010400200200000078200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ee0d01,0x1608010400800200000078200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x488208248009,0x400100000020800000040200200000080⟩,
.invariance ⟨2,3,0x4000,0x1020208100,0x88201048001,0x400100000020800000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xff81ffe28013,0x100100000008800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4880c8608013,0x100100000008800000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4880c86c9013,0x100100000008800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xeb81fff69013,0x100100000008800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48804820801b,0x100100000008800000040200200000080⟩,
.invariance ⟨4,22,0x20c1010000000,0xc1ca93265009020383871a2c38714203050604415083459324447871c3460c0e2c4870a10100,0x8000a0100020000000000003800400000000000000000380040032020001800000000000684414000200000000005068001004800000148000a01000210b006000280000000000000000000000038004003202000180e001,0x80100000020800000040200200000080⟩,
.invariance ⟨4,25,0xc1010000000,0x883224430e1618a8b220c8831c2430b120c086020c09024408182e28b14144c9101e3448c14203800a10100,0x4d169fa68b4fc000000000000f27c5b8000000000000000000f27c5bf93e2dfc9f16e000000000000037137c00809400000006c24a83612541b092a0d84950000000082029345a7e0a092e0000000000000000000000000706c5b0812008c1904de4f8b7,0x80100000020800000010200200000080⟩,
.invariance ⟨5,4,0x20406080840608080,0x204081000c100,0xfff0ffff000df00dff000090009d0000000001,0x80100000020800000008200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x330100555100100110000331,0x80100000010800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x220100444100100010000221,0x80100000010800004000200200000080⟩,
.invariance ⟨4,29,0x60c1010204000,0x490126c19b0e2438712603961234a030e4008d160c4870a0c09726708121a18d1732645172a44693244478e18281080c10100,0xabee69fd5f734fc201124e00000004814db38008051400000000000000b5320aada990556d4c82ab6a64155036635f81b31afc0808d76040002a4814db3a40a6d9d20014cc9000a667914dbbbc8a6ddde4536ee9029b6700000000000000000000000000000abee69fd5f734feafb9a7f42dcd3d,0x80100000010800001000200200000080⟩,
.invariance ⟨2,4,0x204000,0x204081000c100,0x22f044d4fd990021,0x80100000010800000080200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100444100500110000321,0x80100000010800000040200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100444100550010000223,0x80100000010800000010200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x204081000c100,0x22fff0444ddd0f0090000003,0x80100000004800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x220100444100010010000003,0x80100000004800004000200200000080⟩,
.invariance ⟨5,47,0x183080c0820000100,0x1027403538d1a1c6972e5d3810e043a01a2500c180c6092e1c4970e0c08d200c3900234583121c283025499220b96ac2cad529509928608911a2427cf1d2470d9a32605162a50693244478e18281080c10100,0xa107d95b9a7f420fb2b734ffa1f52496db3d083ecadcd3f00000000000000ea2dd90557a1f52496db380000000000000000000000000000000000001d45bb20aa803a8b764155007516ec82aa00ea2dd9055401d45bb20aac769843cc6bf8ed308798d7e1c8df4411eee3b4c21e635f8001000002aae87d4925b6ce00000202699800000404d33743ea492db670000010134cdf4023eca6ddfe8047d94dbbfd008fb29b77fa011f6536eff4023eca6ddc00000000000000000000000000000000000000000000000000000000005002ec2dcd3da005d85b9a7b420fb2b734fe8017616e69ed083ecadcd3f,0x80100000004800001000200200000080⟩,
.invariance ⟨2,4,0x4000,0x204081000c100,0x22ff44ddfd990003,0x80100000004800000080200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100444100550110000303,0x80100000004800000040200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x604181060c100,0x220100444100050010000003,0x80100000004800000010200200000080⟩,
.invariance ⟨4,4,0x81810408100,0x20c0810404100,0xf0c4400f004010a080af001c0000a001,0x20100000010800008000200200000080⟩,
.invariance ⟨4,4,0x60c1010000000,0x60c081060c100,0x22001000555411003320101000003321,0x20100000010800000800200200000080⟩
]

private def group11 : List Outcome := [
.invariance ⟨3,3,0x1020200000,0x10200100,0xec70241f8ffdb40081,0x20100000010800000080200200000080⟩,
.invariance ⟨4,21,0xc1010000000,0x70b242c487241c28e1c38187160c4870a0c08f2848a0826488901a3c68c0c281080c10100,0x2c6bc00000b1055058d780000000000000005882aac4155620aab1055005112c41540015400000887998000001635e000000051100a89a21e6600a660000000000000000000000120a018838440280b1af,0x20100000004800008000200200000080⟩,
.invariance ⟨4,4,0x41810208100,0x60c081060c100,0x20000003050550000030001000000303,0x20100000004800000800200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x10200100,0xec70241f8ffdb40003,0x20100000004800000080200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xecee3f05,0x210100000840800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xecff3f05,0x110100000440800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xecdd3f05,0x90100000240800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xeccc3f05,0x410100019040800000008200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48820805a009,0x10100000010800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48820805a001,0x10100000004800000200200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210103055740011,0x8100000010800000400200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210103055570011,0x8100000010800000100200200000080⟩,
.invariance ⟨9,3,0x40610183860a0c08810184040c10100,0x1020204080,0x1873ce2070381c000003020c33c000c3fc00041240000000000005,0x8100000008800002000200200000080⟩,
.invariance ⟨7,3,0x202081820302182040a10100,0x820204080,0x62070001c0000400220040180000200000000005,0x8100000008800000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210103055740001,0x8100000004800000400200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x3210103055570001,0x8100000004800000100200200000080⟩,
.invariance ⟨11,4,0x4051020287101c28302205080e104870c10100,0x204081000c100,0xd0000fdfdff000ff0fffff0000000000902002d0d2ff0f00f000fdf0900900099d0000000000000000000001,0x8100000002800000800200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xccff3f05,0x100010000040800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xccfc3f05,0x80010000040800000008200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810204100,0x38620e12a02002018000005,0x20010000800800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xeeee3f05,0x2010010008040800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xccee3f05,0x10010000800800000008200200000080⟩,
.invariance ⟨8,4,0xe1c3860c101810e143870a08100,0x60c0810604100,0x55503003000005330300005505000000003000003330000000000000005,0x8010002000800000008200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x444100220100100010000221,0x4010002000800040000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x554101220322100110000321,0x4010002000800010000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x554100220100300110000321,0x4010002000800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x444100220100300110000221,0x4010002000800000400200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x555100330100322332000331,0x4010002000800000200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x444100220110303011000221,0x4010002000800000100200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x204081000c100,0x444f00220d90fd9191000221,0x4010002000800000080200200000080⟩,
.invariance ⟨4,4,0x60c1010000000,0x60c081060c100,0x55541000220011003320101000003321,0x4010000080800008000200200000080⟩,
.invariance ⟨3,17,0x1020200000,0x810202478b062438b121c303020c090164040e1a0860614203050800100,0x89a844d4226a0daf089a844d41b5e0daf526ba935d49aec0e3132f8997c48ae0daf06d7836bc0000000000000997c4cbe265f,0x4010000020800008000200200000080⟩
]

private def group12 : List Outcome := [
.invariance ⟨2,4,0x204000,0x408101060c100,0x1010e230cc540011,0x4010000020800000200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x81000c100,0xc00f00ff0dd0fddb99000601,0x4010000020800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1c8488e08013,0x2010004000800002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48489208013,0x2010004000800001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc8488608013,0x2010004000800000400200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810408100,0xf10a210fa9800ab,0x2010004000800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc84886c9013,0x2010004000800000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48488249013,0x2010004000800000080200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4848820801b,0x2010004000800000040200200000080⟩,
.invariance ⟨6,3,0x81028506040840810100,0x1020204080,0x1b800003e000240000e00028000000005,0x2010000080800020000200200000080⟩,
.invariance ⟨9,3,0x18408102060a0c08208203840810100,0x820204080,0x407a00000007400000240e40006140000a00000000000005,0x2010000080800008000200200000080⟩,
.invariance ⟨6,3,0x81028406040840810100,0x1020204080,0x1b8000039000200000e00028000000005,0x2010000020800020000200200000080⟩,
.invariance ⟨8,3,0xa1c2040a1018108083040810100,0x820204080,0x2038000e00c402002001c0030140028000000000005,0x2010000020800008000200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x155101220322010010000003,0x1010002000800040000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x444100220100330110000003,0x1010002000800000400200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x555100330100032232000003,0x1010002000800000200200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x155101220332010011000003,0x1010002000800000100200200000080⟩,
.invariance ⟨2,4,0x4000,0x6041810604100,0x5555223353550003,0x1010002000800000080200200000080⟩,
.invariance ⟨4,4,0xc1010000000,0x60c081060c100,0x51000020001000030001000000003,0x1010000080800008000200200000080⟩,
.invariance ⟨3,25,0x20200000,0x70e2c20b0e2c1878f1c3090e104070c0c20406020c08912604970e38a941e249910e2478d16284870a10100,0x10135a8809ad4404d6a0000000010428008214ac619e000000000801024644c022204091913d526bfea935fc00000016208d2b186784880100000000000000000002a000415092f7aa4d7f,0x1010000020800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x408101060c100,0x1010e230cc540001,0x1010000020800000200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x81000c100,0xc00f00ff0dd0dfd9b9000007,0x1010000020800000080200200000080⟩,
.invariance ⟨5,3,0x1830808081060c100,0x810204100,0x7c0000e00140007000600000005,0x810000080800020000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x310321022320055,0x810000080800010000200200000080⟩,
.invariance ⟨6,3,0x81028406040840810100,0x810204100,0xf800003d000a00000e00018000000005,0x810000020800020000200200000080⟩,
.invariance ⟨6,4,0x81028406040840810100,0x60c0810604100,0x3300000003500005000000050000030000000000005,0x810000020800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x208101020c000,0xfbf990f0f6b20071,0x4000001000010800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x208101020c000,0xfbf990f0f6b20007,0x4000001000004800008000200200000080⟩,
.invariance ⟨3,4,0x20204000,0x6081810408100,0x8b9011101102a0033000101,0x1000001000010800020000200200000080⟩,
.invariance ⟨3,4,0x20200000,0x4081810408100,0x83001111100200232000001,0x1000001000004800020000200200000080⟩,
.invariance ⟨4,8,0x60c1010000000,0x6180810c0418104143800a10100,0xffffb7dfff35ff3535353535ffffdbbfffffb7dfb7b7b72700000000dfdfdf9f,0x800001000010800008000200200000080⟩,
.invariance ⟨2,14,0x4000,0x22808a140c08a1004301060438a1a2860b00241870a10100,0xa6de99fa6de8b5a2d68b5836e99fa6de99fa6dc3a70000000617e99f,0x800001000004800008000200200000080⟩
]

private def group13 : List Outcome := [
.invariance ⟨9,3,0x4080e183070a0c0880c201020c10100,0x1020204080,0x7c07c38038000000c3004030c0381c7000240240000000024065,0x200001000008800020000200200000080⟩,
.invariance ⟨10,3,0x121c4870c2038506044890c241020c10100,0x1020204080,0xf80f80e00e0000000618104030c187038c00009009000000000024065,0x200001000008800008000200200000080⟩,
.invariance ⟨14,70,0x1a3468c163448d1034304060468d1a3450d1a346870a34100,0x7d01bb360b95838a1d82e56043a94d0df208070d0326405857cf1d0334dcb03661d82e121d583021d4874c911203c70d180e581930e4038d1624385060611d6cc97ad08d19445eb42001ca12a38504ebf325090f1411ebb3ae5c366ad19315eb560608a8017509d2a3427ce9b3230b95284888f1c305080c10100,0x8249244a288924444000000000000000000000000000000000000000000000000000000000000000000000338f2a9ea0ca2a8125000410400008100404000000000000000000a2840d00220401410380400012c800a401000000000000000003fffffffffffffffff000000000000000000000000000000000005aaddad6aaaadb555738f2a9ea0ca2a812500000000000000000338f2a9ea0ca2a81250000000000000000014a2422482088204040a2840d00220401410000000000000000001084028088880210444000004020002000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052890892082208101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010080008001100002000000120040000000000000000000000000000000000000000000000000000016ab76b5aaaab6d5550000000000000000000000000000000000008649645a699964c4c000000000000000001084028088880210440000000000000000010840280888802104414405494464050832000002002400160048801051810020d0121000000000000000000000000000000000005aaddad6aaaadb5557fffffffffffffffff00000000000000000000000000000000000a4502429451524888842100a022220084110510152511901420c8000000000000000000510152511901420cb38f2a9ea0ca2a8125200414604008340486000080000040802020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004104000081004040002a0000ca000124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a450242945152488880000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000200000102008080000000000000000000400100044000282020080000590018803,0x100001000010800008000200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x810208100,0x491000e40fc0200093,0x100001000008800020000200200000080⟩,
.invariance ⟨3,50,0x1000200100,0x5c6980d1a4172d5848d0d324120d509cc1a1a9068d3c50c903c1ca0d3068c161a54a12201468b06243850604d314cbc91f343549156a868f52951a62e652a34031121407ce863834d992e2068d264478e18281080c10100,0x868684da12ddc9011836a8b67868684da12ddc00008002814500828442124dc000080028145008a2420b4554042990828155008a2420b4554511048d14e3b14441234538ed028a5119493f00828442124dd028a5119493f04440014118ec9011836a8b67868684da12ddca091830a8b67000000000000000000000000000000000000001156b8d8c63f0211863371a7c131eb458c7bf,0x100001000004800008000200200000080⟩,
.invariance ⟨4,4,0xc1010000000,0x204081000c100,0x20f00000040d000f00009000000021,0x80001000010800020000200200000080⟩,
.invariance ⟨3,18,0x1020200000,0xe2058722307110e3860a0620385060430f183c80c124078d16241060c10100,0xd98ff663f0001400050001580556015580556015601bb806ee01bb0b59c00230008c2d670b59c2d6700000000000003663fd98fd221f,0x80001000010800008000200200000080⟩,
.invariance ⟨3,15,0x20200000,0x4050c1418606183061018283021c7061c3460b14184870c10100,0x500aa014000000000010046008c0118022020401100220a06000000003060a060c18000000000006050c0f2805,0x80001000004800008000200200000080⟩,
.invariance ⟨6,4,0x40c28206041820808100,0x204081000c100,0xf00d0f0000000000900d00000f000090090000000020021,0x80001000002800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c101060c100,0x444100100100220330000101,0x40001000010800008000200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c101060c100,0x40001111100200232000001,0x40001000004800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x208101020c000,0xfb9f99990f80f66b32000701,0x20001000010800008000200200000080⟩,
.invariance ⟨3,14,0x1020200000,0x1420189120c5061420301060450d180c48216144870a10100,0x4055015c2d501540570b5c2d70b5c2d6193864e193241d95f241cd87361cd870000000000181f607d95f,0x20001000004800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c181060c100,0x444100010100220112000101,0x10001000010800008000200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x40001111100200232000001,0x10001000004800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x208101020c000,0xfbbf11990fb0ff3b33000701,0x8001000010800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xe381fffe8013,0x8001000008800001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x208101020c000,0xfbbf11990fb0ff33b3000007,0x8001000004800008000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c101060c080,0x1102222100220554000011,0x4001004000800000800200200000080⟩,
.invariance ⟨4,4,0xc1010000000,0x204081000c100,0x4f00000200d000f00009000000021,0x4001002000800002000200200000080⟩,
.invariance ⟨4,34,0x20c1010000000,0x1c8470d1808f9d280ce9c020c61818506131830991183c70d162438506045860a643a03c40b9c266cd03325cb15282098c242080c1c305080c10100,0x5000001400ca0000100010140140000050009940004000000000000000000000000000994000400004c30460000030000000000040a00020ca0220128000000801028000a000002901150000200000000000000000a00000290115000021102c2806800000a4000000000000000000000000000000000000994000400004c3046000003002650001,0x4001002000800000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5510301032320031,0x4001002000800000200200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x608101060c100,0x100100764320220110000101,0x4001001000800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x20805a488009,0x4001000800800001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x608181060c100,0x10100444102220110000101,0x4001000400800000800200200000080⟩,
.invariance ⟨4,23,0x40c1010000000,0x38514281830a1c51222141850a0c5030e0c2830234b022054a00084c0101e3868c16244000c10100,0x72968be76d51ca5a2f9db54fffffe000000000001e54eafffffe7953a8f2a75000420040941e7fddc10250000422fffffffffffdca5a2394b4497ee3a5936aa5fb8e924d08000000000000000000000007dbbdc7dd3edf6ef7197471,0x4001000020800002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x81000c100,0xc0f0fdddffb90061,0x4001000020800000800200200000080⟩,
.invariance ⟨9,3,0x3070e203860a0c0870e141050a10100,0x1020204080,0x30c071b81801c01f9000208e001c7000204340000000020065,0x2001008000800002000200200000080⟩,
.invariance ⟨6,4,0xa141840604285040c100,0x6041810408100,0xa0a00f0ff0f0fff00505500a1ab001a1b000000009099,0x2001008000800001000200200000080⟩,
.invariance ⟨12,3,0x101c28810285080e14181102c2080a244850c10100,0x1020204080,0x30000186000e06e060001f803f0400002083c0040e7802004810d000000000008120065,0x2001008000800000800200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810208100,0x220003820043a00a000003,0x2001008000800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1fff6ce9a013,0x2001004000800000800200200000080⟩
]

private def group14 : List Outcome := [
.invariance ⟨10,3,0xe20409122038506044080c081050c10100,0x820204080,0x2080e02e02007c00d88000208e00038e0004810d000000000120065,0x2001002000800002000200200000080⟩,
.invariance ⟨14,3,0x102c3870a2040b142038506044091a3420818244850c10100,0x820204080,0x400002080000e02e021c0007c00d8024000020823e001031c0102004810d000000000004008120065,0x2001002000800000800200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810208100,0x520003820043a00a000003,0x2001002000800000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0xc96c969a013,0x2001000400800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810208100,0x1cfe08fda013,0x2001000020800010000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4920869a01b,0x2001000010800010000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c101060c080,0x1102222100220454000001,0x1001004000800000800200200000080⟩,
.invariance ⟨4,20,0xc1010000000,0x1a3430306201910c1468316181880c141811830793241c4901e3860214184870c10100,0x5091050910509105091c4615000000000000000c4615c4615c461500000209022599320902209021a5a71a5a70000000000080040a1261a5a70a12600000000000000000000402144083a40a3ec4615,0x1001002000800000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5510301032320003,0x1001002000800000200200200000080⟩,
.invariance ⟨3,4,0x20204080,0x60c181060c100,0x1001050300200012000001,0x1001001000800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x20805a488001,0x1001000800800001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x608181060c100,0x10100444102220010000001,0x1001000400800000800200200000080⟩,
.invariance ⟨3,4,0x20200000,0x60c181060c100,0x45101111110230233000003,0x1001000040800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x81000c100,0xc0f0fdddffb90007,0x1001000020800000800200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x60c081060c100,0x3101332100220332000555,0x801004000800002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x333745422320055,0x801004000800000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x311301022320055,0x801004000800000200200200000080⟩,
.invariance ⟨6,3,0xa141840604285040c100,0x1020208100,0x10402090412402090114c028b000000209,0x801002000800001000200200000080⟩,
.invariance ⟨6,4,0x81028306041040610100,0x204081000c100,0x9f000f0000fd000d00d00f00f000990000000000221,0x801002000800000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020204080,0x4ec084ac009,0x801000020800010000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120020010010090000011,0x400100000100200000040200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120020010010091000101,0x400100000100200000010200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120022010101818000011,0x400100000040200000040200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120022010101818000001,0x400100000040200000010200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x810200100,0x3f0bf0021d21f8028000013,0x200100000008200010000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3f438002e02038028000003,0x200100000008200022000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3f438007e02038028000003,0x200100000008200000800200200000080⟩,
.invariance ⟨4,3,0x60c1010004080,0x1010208100,0x1b0980024da61b009000403,0x200100000008200000100200200000080⟩,
.invariance ⟨4,4,0x60c1010608100,0x204081000c100,0x2f0f2000020dd200fd009900000003,0x200100000008200000080200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120222010011098000011,0x100100000100200000040200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120222010011099000101,0x100100000100200000010200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120222010101818000011,0x100100000040200000040200200000080⟩
]

private def group15 : List Outcome := [
.invariance ⟨3,4,0x10200100,0x4081810208100,0x88120222010101818000001,0x100100000040200000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xfd71ffe28013,0x100100000008200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4930c8608013,0x100100000008200000400200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4930c86c9013,0x100100000008200000100200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5d71fff69013,0x100100000008200000080200200000080⟩,
.invariance ⟨4,4,0x4101000c000,0x4081810208100,0x801200020201000010009000000101,0x80100000100200000040200200000080⟩,
.invariance ⟨4,4,0x4101000c000,0x4081810208100,0x801200020201000010009000000001,0x80100000100200000010200200000080⟩,
.invariance ⟨4,4,0x8101000c000,0x4081810208100,0x8801200022201001001811800000011,0x80100000040200000040200200000080⟩,
.invariance ⟨4,4,0x101000c000,0x4081810208100,0x801200002201000001001800000001,0x80100000040200000010200200000080⟩,
.invariance ⟨4,12,0x4101000c000,0xa1428502202880a14181141c58a12142870c10100,0x8141100c00008100200000008105008105000020300000000000200000010000290500200000000000000441100c411,0x80100000010200008000200200000080⟩,
.invariance ⟨4,17,0x4101000c000,0x40a140c30d0c185010c20406020c08b202878e182c38a12183070a10100,0x442c184d00180000044288008000000000442c00c0110b003000000c84c00000000008008009830a2002008008009830a20020000000000000000040064184d00190613,0x80100000010200004000200200000080⟩,
.invariance ⟨4,19,0x101000c000,0x8d0a142830a34285140440502142830230392224078e182c10312142870c10100,0xc112221000000400000c112208008000000000c112382245040000040000000ca0c0000000000020008008008000100002000040071038200000000000000000000001080021000000438415,0x80100000010200001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x5df93df69011,0x80100000010200000080200200000080⟩,
.invariance ⟨4,4,0x4081810208100,0x20c0810204100,0x222032000450040040001000000009,0x80100000008200040000200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x810200100,0x3f0bf0051ed1f8028000013,0x80100000008200010000200200000080⟩,
.invariance ⟨4,4,0x4081810208100,0x6041810400100,0xfaa0fa0005f0040050005000000003,0x80100000008200004000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3a43a007e04038028000003,0x80100000008200002000200200000080⟩,
.invariance ⟨4,4,0x60c1010604000,0x208101040c100,0x46067f000809dd0990001000000023,0x80100000008200001000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3a43a005e04038028000003,0x80100000008200020800200200000080⟩,
.invariance ⟨4,4,0x60c1010608100,0x204081000c100,0x220f2200040dd400fd009900000003,0x80100000008200000080200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x10200100,0x4bb7e49ed1c0a00003,0x80100000004200008000200200000080⟩,
.invariance ⟨4,19,0x200101000c000,0x70e10203011c3870606043081018083023c911201420e1e3460b14184870a10100,0x3416b3b07e760f800003416b8f61c0000000003416a682d4d05a9a0b500000c1e4c000000000002040040b1ec380102002040040b1ec38010200000000000000000009d83e0203004064ec1f,0x80100000004200004000200200000080⟩,
.invariance ⟨4,18,0x101000c000,0x21428114142830a1408a0a202850604711203c70d0e3040b12242870c10100,0x983073819ce06400009830404020000000009830420509830660c100000c60300000000001008040201008040201008040265414040200000000000000000004030100c040333819,0x80100000004200001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x10200100,0x5df93df69003,0x80100000004200000080200200000080⟩,
.invariance ⟨3,4,0x10200100,0x60c101060c100,0x44120010010020030000011,0x40100000010200008000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120010010020010000011,0x40100000010200004000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4930c9608013,0x40100000008200001000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x60c101060c100,0x44120010010020031000101,0x40100000004200008000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120010010020011000101,0x40100000004200004000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120100010020010000011,0x40100000002200001000200200000080⟩,
.invariance ⟨4,3,0x60c1010004000,0x810200100,0x3f0b8ffa5d20024ba000825,0x20100000800200000008200200000080⟩,
.invariance ⟨4,4,0x4081810608100,0x60c0810604100,0x203000300050000002003000000005,0x20100000400200000008200200000080⟩
]

private def group16 : List Outcome := [
.invariance ⟨4,4,0x4081810608100,0x204081000c100,0x20f00bf0d9d001000200b000000005,0x20100000200200000008200200000080⟩,
.invariance ⟨5,15,0x204020c0800400100,0x81020450a0a285050204283021c3001c2868c16244070c10100,0x3c9ef93df27a0000093793d024c0003c9ef93df27be4f7c9e8022a3e6008a8f98022000000000930000024c04980931ba7374e6e9c00000000000000000011142229e45488a7915,0x20100000040200000008200200000080⟩,
.invariance ⟨7,4,0x81020c08302183040a10100,0x6081810408100,0xb0a0bb0b00faba0b0a1101001998b8a900010100000000999b9b9,0x20100000008200001000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xffcc3f05,0x10100014000a00000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xfbcc3f05,0x10100002000200000008200200000080⟩,
.invariance ⟨3,13,0x810200100,0x58b0c2050a1628406020c085162c60204144870a10100,0x30f987cc3e2150d3800042a21510a852a3b614a0d3800034e1a70d3869c000000000085442a215,0x10100000100200000008200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120011010202010000011,0x10100000010200004000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120001010202010000011,0x10100000010200001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x4930c96c8013,0x10100000008200001000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120011010202011000101,0x10100000004200004000200200000080⟩,
.invariance ⟨3,4,0x10200100,0x4081810408100,0x88120001010202010000001,0x10100000004200001000200200000080⟩,
.invariance ⟨3,4,0x810200100,0x4081810408100,0x888120001010202010000101,0x10100000002200001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x4081810408100,0x1011002322220010000889,0x4000010000008200010000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x4081810408100,0x1011003323330010000aab,0x4000010000008200001000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x4081810408100,0x1011002322320110000889,0x4000010000008200000400200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x4081810408100,0x1011002332221011000889,0x4000010000008200000100200200000080⟩,
.invariance ⟨5,8,0x183080c0820400100,0x20408106041810c003860a10100,0xf50000ff00f500000000ff00f5d3d300d300f5ffd3f5d3454545454500000000001b1b131b13,0x4000010000008200000080200200000080⟩,
.invariance ⟨4,3,0x4081810608100,0x810200100,0xe17e02010e02004028000001,0x2000010000020200000008200200000080⟩,
.invariance ⟨4,3,0x4081810608100,0x810200100,0xe2fe05010e02004028000001,0x800010000020200000008200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4121a25a009,0x20010000020200000040200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4121a25a001,0x20010000020200000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4969a208013,0x2010001000200040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x494db208013,0x2010000400200040000200200000080⟩,
.invariance ⟨3,8,0x1020200000,0x20408106041810c003860a10100,0xf5ff00f5fffff5d3d3d3f5f5004f4f4f000000373737,0x2010000200200040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4949a248013,0x2010000040200040000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4125a20801b,0x2010000010200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4125a208013,0x2010000004200000800200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x3bee3f05,0x2000810000040200020008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x37ee3f05,0x800810000040200008008200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48120821a009,0x40001008000200000040200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48120821a001,0x40001008000200000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48120805a009,0x10001008000200000040200200000080⟩
]

private def group17 : List Outcome := [
.invariance ⟨2,3,0x204000,0x1020208100,0x48120805a001,0x10001008000200000010200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x2301103054770031,0x8001008000200000040200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c181060c100,0x2301103054770003,0x8001008000200000010200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc7e3827f029,0x8001002000200000040200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc7e3827f005,0x8001002000200000010200200000080⟩,
.invariance ⟨3,4,0x800208100,0x60c181060c100,0x414001010001021012000021,0x4001010000200008000200200000080⟩,
.invariance ⟨5,17,0x204020c0820400100,0x7870a3c78306140870a0c0870a0c08e0c1080e1a3058a12201000c10100,0x21aa90d5486aa435521aaffffc86ab7f7721aa834cefeef7f770699834cc1a677d37be9b8d09efa6e3427ffffffffefa6f7f77be9bfd0ffe87f741ffa1fdd07c000000000000000000001d0ffe87ff41ffa1ffd07f,0x4001010000200000080200200000080⟩,
.invariance ⟨4,4,0x8101000c000,0x60c081060c100,0x5541000030001000320031000000321,0x4001000080200008000200200000080⟩,
.invariance ⟨4,4,0x6041810400100,0x81000c100,0xc000f00f0c0d0d0fdfdb9b900000061,0x4001000080200000080200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c101060c000,0x1113303033760031,0x4001000020200008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c101060c000,0x103323211770031,0x4001000020200002000200200000080⟩,
.invariance ⟨5,7,0x204020c0820400100,0x81020c08302002060a10100,0x3f80ebfc075fe03af5ea03adbb60ad82fffedf5b79f3e5cf94000000001f3e5cf97,0x2001010000200000080200200000080⟩,
.invariance ⟨3,4,0x800200100,0x60c181060c100,0x505001010001030212000003,0x1001010000200008000200200000080⟩,
.invariance ⟨5,17,0x204020c0820400100,0x605183038c06300870a0c0870a0c08f08407861c3458a12201000c10100,0x40aaa055502aa815540aaffffd02abef7740aa814cfdeefef770299814cc0a67ed37f69b8909fda6e2427fffffffffda6fef77f69bfd0ffe87fe41ffa1ff907c000000000000000000001b0ffd87fec1ff61ffb07f,0x1001010000200000080200200000080⟩,
.invariance ⟨4,4,0xc101000c000,0x60c081060c100,0x451000300001000230021000000003,0x1001000080200008000200200000080⟩,
.invariance ⟨4,4,0x6041810400100,0x81000c100,0xc000f00f0c0d0d0fdfdb9b900000007,0x1001000080200000080200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c101060c000,0x1113303033760003,0x1001000020200008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c101060c000,0x103323211770003,0x1001000020200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4920849a009,0x801010000200010000200200000080⟩,
.invariance ⟨5,12,0x204020c0820400100,0x102040302180880c041810e2c58a00242070a10100,0x1a70001a7fff000eb51a7000eb5eb541500041589b89b00a89b00affffff89beb589b1a71a70a51a70a500000000000000055f55f51755f517,0x801010000200000080200200000080⟩,
.invariance ⟨4,4,0x60c081060c100,0x6041810408100,0xfa010800a0001000fa001800000029,0x2000000110000200000200200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x1204203800803a00a000013,0x2000000108000200000200200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3e1c6012088038008000013,0x2000000102000200002000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x3f04702d008038008000013,0x2000000102000200000800200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x3f04203800803a00a000013,0x2000000102000200000200200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x704203f00a038008000013,0x2000000100800200000800200200000080⟩,
.invariance ⟨2,3,0x204000,0x800200100,0xfc7438e2801b,0x1000000110000200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x800200100,0xbc7438e2801b,0x1000000110000200018000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xfc74b8e28013,0x1000000110000200002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810000100,0xff0fa0f0fad800ab,0x1000000110000200000200200200000080⟩,
.invariance ⟨4,4,0x60c0810604100,0x2081810008100,0x29b0909002202900090009000000023,0x1000000108000200002000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x241c6012008038008000013,0x1000000102000200002000200200000080⟩
]

private def group18 : List Outcome := [
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x2d1c702d008038008000013,0x1000000102000200000800200200000080⟩,
.invariance ⟨4,4,0x60c081060c100,0x6041810408100,0xf5010500a0001000fa001800000023,0x800000110000200000200200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x810208100,0x3f1c7012088038008000013,0x800000108000200002000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x3604602d008038008000013,0x800000108000200000800200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x3604403800803a00a000013,0x800000108000200000200200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x2d04502d008038008000013,0x800000102000200000800200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x2d04503800803a00a000013,0x800000102000200000200200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x704503f00a038008000013,0x800000100800200000800200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x1204203800803a008000013,0x400000100080200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x481208209013,0x400000100040200020000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x1204203800803d008000013,0x400000100020200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x48120820801b,0x400000100010200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x481208208013,0x400000100004200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x800200100,0xbc74bbe2801b,0x200000110000200018000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810000100,0xff0faafafad800ab,0x200000110000200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x201489208013,0x100000110000200002000200200000080⟩,
.invariance ⟨3,4,0x820200100,0x2081810408100,0x990001222101292898000203,0x100000110000200000200200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x120421ff00803a01a000013,0x100000100080200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x481048209013,0x100000100040200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5c71ffe2d013,0x100000100020200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc71ffe2d013,0x100000100020200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x5c71ffe28013,0x100010100008200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc71ffe28013,0x100010100008200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x481048208013,0x100000100004200020000200200000080⟩,
.invariance ⟨4,4,0x6041810400100,0x604181060c100,0x20200100445410105000031200002021,0x80000100040200020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xbc727de2d013,0x80000100040200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x24124920801b,0x80000100010200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x241249208013,0x80000100004200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x601488608013,0x40000110000200002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6081810008100,0xba09a090ba9800ab,0x40000110000200000200200200000080⟩,
.invariance ⟨4,3,0x60c0810604100,0x1010208100,0x1a0c2012088018008000013,0x40000108000200002000200200000080⟩,
.invariance ⟨4,4,0x8101000c000,0x60c081060c100,0x5541000032001000300033000000201,0x40000102000200002000200200000080⟩
]

private def group19 : List Outcome := [
.invariance ⟨4,3,0x8101000c000,0x1020208100,0x49200048040040048000081,0x40000102000200000800200200000080⟩,
.invariance ⟨4,4,0x2081810008100,0x6041810408100,0xf00a000100a0100000f0801800002003,0x20000110000200020000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810008100,0xfa09aa98fa9800ab,0x20000110000200002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810008100,0xfa09a090fa9800ab,0x20000110000200000200200200000080⟩,
.invariance ⟨3,2,0x820200100,0x204000,0x8c3ff332e023,0x20000100400200020000200200000080⟩,
.invariance ⟨3,2,0x820200100,0x204000,0x4c3ff332e023,0x20000100400200008000200200000080⟩,
.invariance ⟨4,4,0x60c081060c100,0x60c101060c000,0x1110301001000300032003200000073,0x20000100010200008000200200000080⟩,
.invariance ⟨3,4,0x820200100,0x60c101060c000,0x101003110300030232000707,0x20000100004200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1010208100,0x6c149a6c9013,0x10000110000200002000200200000080⟩,
.invariance ⟨4,2,0x41810400100,0x204000,0x3b30cceef30f0089,0x10000108000200002000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x810208100,0x121c702d02d1ff008000013,0x10000108000200000800200200000080⟩,
.invariance ⟨4,2,0x41810400100,0x204000,0x3730cceec33f0089,0x10000102000200002000200200000080⟩,
.invariance ⟨4,3,0x20c081040c100,0x1020208100,0x249041209208008249000413,0x10000102000200000800200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x800200100,0x1fb1c201003803d02d000019,0x8000110000200020000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x800200100,0x1ed1c101003803902900001b,0x8000110000200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xfc74baf6d013,0x8000110000200002000200200000080⟩,
.invariance ⟨3,4,0x1020200000,0x6041810000100,0xf0f00faa0ff0ffaddd000aab,0x8000110000200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x800200100,0xbc7438f6d01b,0x8000110000200000080200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x10200100,0x1db1c302003803d02d00001b,0x8000100010200020000200200000080⟩,
.invariance ⟨4,3,0x60c081060c100,0x10200100,0x1ed1c102003803902900001b,0x8000100010200008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0x1c71ffe2d013,0x8000100008200001000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x20148820801b,0x4000110000200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4148820801b,0x4000104000200002000200200000080⟩,
.invariance ⟨4,4,0x8101000c000,0x204081000c100,0x444f00002200d000f00009000000221,0x4000102000200002000200200000080⟩,
.invariance ⟨4,3,0x8101000c000,0x1020208100,0x492000480400400480000c9,0x4000102000200000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5501301032320033,0x4000102000200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4149a24801b,0x4000100040200002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810604100,0x505223254540033,0x4000100020200002000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x41488208013,0x1000104000200002000200200000080⟩,
.invariance ⟨4,3,0x208101000c000,0x1020208100,0x249200048040040008000281,0x1000102000200000800200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5501301032320023,0x1000102000200000200200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4149a248013,0x1000100040200002000200200000080⟩
]

private def group20 : List Outcome := [
.invariance ⟨2,4,0x204000,0x6041810604100,0x505223254540023,0x1000100020200002000200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xdcee3f05,0x200040000040800000008200200000080⟩,
.invariance ⟨5,2,0x20406080840608080,0x204080,0x5457014150040500001,0x80040000020800000008200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1020208100,0x241000240491200049,0x20040000002800001000200200000080⟩,
.invariance ⟨13,3,0x30b161860b161c4870a0c08b16285080e185080c10100,0x1020204080,0xc060073ce00123e2301c000000003000400d374000c00c3fc00000001200000000000000000005,0x8040000008800002000200200000080⟩,
.invariance ⟨19,3,0x88e1644611181c70b1c30587101c2830244911143840c203c40d0e284840c10100,0x810208100,0x400072081cf3f803920727f3fffc0000000000000e0a000a510a9aff2390401c0e08ff9048200201041340000000000000000000000000003,0x8040000008800000800200200000080⟩,
.invariance ⟨8,2,0xa182060a101010a18384040c080,0x204080,0x4150157000104154045404500000001,0x8040000002800000800200200000080⟩,
.invariance ⟨9,3,0x3870a1c285060c0860e203040808100,0x810204100,0x3fec0efbfc0e3fff8145b6f0000006000036c0000000000005,0x20004008000800000008200200000080⟩,
.invariance ⟨12,3,0x142448614243050c0c181142c48a0e203840a10100,0x810204100,0x71ff0c07dbeffa07a3dfffa05a2db6f0000000030000030db000000000000000005,0x20004002000800000008200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810204100,0x38620e3aa02002018000005,0x20004000800800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xeedd3f05,0x10004008000800000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xccfe3f05,0x10004000800800000008200200000080⟩,
.invariance ⟨6,2,0xa0c28304042830808080,0x204080,0x5055115115001005000001,0x8004002000800000008200200000080⟩,
.invariance ⟨8,3,0x8102040e1418102100840c10100,0x1020204080,0x6e70000000f80000200000038000028000000000005,0x2004000080800020000200200000080⟩,
.invariance ⟨10,3,0x6102040810385060410412200840c10100,0x820204080,0x80e7000000003a000000200e40000c28000028000000000000005,0x2004000080800008000200200000080⟩,
.invariance ⟨7,3,0x3060c1420302180860810100,0x1020204080,0x30e400001c80002400001c0000a00000000005,0x2004000020800020000200200000080⟩,
.invariance ⟨16,3,0xc2820c1e2018c14305080c101810c2820c142020e1a2c4870a08100,0x810208100,0x70000013f9249e08048001e49a08048001a49048e38208079048618208059000000000000000000000003,0x2004000020800008000200200000080⟩,
.invariance ⟨12,3,0x12144870a0c4870a0c181101048716284060808100,0x810204100,0x36c003befb1c0fc0fff140b40b6d0071c71ff0030c30db000000000000000005,0x804000080800020000200200000080⟩,
.invariance ⟨2,3,0x204000,0x1020208100,0x4824849a009,0x804000080800010000200200000080⟩,
.invariance ⟨14,3,0x182860a101820a101830406046090a2868c16243850a08100,0x810204100,0xc36001dbedba281e81fdf68a05a05b6d000e38e07fc00186180db000000000000000000005,0x804000020800020000200200000080⟩,
.invariance ⟨9,2,0x406080840608080880c101070a0c080,0x204080,0x40155050541415111144445000000001,0x804000020800008000200200000080⟩,
.invariance ⟨9,3,0x4080e183070a0c0880c201020c10100,0x1020204080,0x7c07c38039040000c3004030c0381c7000240240000000024065,0x200000400008800020000200200000080⟩,
.invariance ⟨16,3,0x163c30b161c60516305090e141811c2c406162c70d142c1080c10100,0x1020204080,0x3000003e03e206008e00c400000060001860400440013040401f0181e30000000008008000000000000020001024065,0x200000400008800008000200200000080⟩,
.invariance ⟨2,3,0x204000,0x810200100,0xeba1fff6c013,0x100000400008800020000200200000080⟩,
.invariance ⟨2,4,0x204000,0x6041810600100,0x7272057755540011,0x100000400002800020000200200000080⟩,
.invariance ⟨12,3,0x121830a0e1018704101010c205830e244060a0c000,0x1020208100,0x4800820924100904920100800140305024b001040249048008209000000000291018413,0x80000400008800008000200200000080⟩,
.invariance ⟨9,2,0x307081838208080840e201060a0c080,0x204080,0x411140515000041055041550445000000001,0x80000400002800008000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5510301033320031,0x4000402000800000200200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810208100,0x220003820063a00a000003,0x2000408000800000200200200000080⟩,
.invariance ⟨8,4,0xe143860a101810e1c2020810100,0x204081000c100,0xf0f00f0fd0d000f00ff0d00d0d00f00f0f00009029b0000000000020123,0x2000402000800002000200200000080⟩,
.invariance ⟨12,3,0x61030a0e284070410101162830b0e241860a0c000,0x1020208100,0x20800800120900904920104020904000824904000824961105020b00000000060a088413,0x2000402000800000800200200000080⟩,
.invariance ⟨4,3,0x6081810408100,0x810208100,0x520003820063a00a000003,0x2000402000800000200200200000080⟩
]

private def group21 : List Outcome := [
.invariance ⟨2,4,0x204000,0x60c081060c100,0x5510301033320003,0x1000402000800000200200200000080⟩,
.invariance ⟨3,3,0x1020200000,0x1020208100,0x9012440241200049,0x800404000800002000200200000080⟩,
.invariance ⟨2,4,0x204000,0x60c081060c100,0x311301033330055,0x800404000800000200200200000080⟩,
.invariance ⟨8,2,0x81838604101010e18205040c080,0x204080,0x10115044540554055044500000001,0x800402000800000800200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x77ee3f05,0x200040000040200000008200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x810200100,0x3f17f0021d21f8028000013,0x200040000008200010000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3fa38002e02038028000003,0x20004000000820000a000200200000080⟩,
.invariance ⟨11,4,0x18306103030c18203022850804244070a08100,0x4081810408100,0x333f0300f1f001f01f1fff10100000103aabfabfbfff2233031133b11110100111000000000002222020022b,0x200040000008200001000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3fa38007e02038028000003,0x200040000008200000800200200000080⟩,
.invariance ⟨4,3,0x60c1010004080,0x1010208100,0x1b0480024da61b009000403,0x200040000008200000100200200000080⟩,
.invariance ⟨4,4,0x60c1010608100,0x204081000c100,0xdf0fd000020dd200fd009900000003,0x200040000008200000080200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x810200100,0x3f17f0051ed1f8028000013,0x80040000008200010000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3da3d007e01038028000003,0x80040000008200002000200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x1020208100,0x9049001049048008000013,0x80040000008200001000200200000080⟩,
.invariance ⟨4,3,0x4081810208100,0x810200100,0x3da3d005e01038028000003,0x80040000008200008800200200000080⟩,
.invariance ⟨4,3,0x60c1010604000,0x1010208100,0x90490010490db009000013,0x80040000008200000100200200000080⟩,
.invariance ⟨4,3,0x60c1010608080,0x1020208100,0x9049001049009009000003,0x80040000008200000080200200000080⟩,
.invariance ⟨8,3,0x41c1040a101010c18186060c000,0x1020208100,0x20820f00827f0402010186ff2492492082090000004d2693,0x80040000008200000010200200000080⟩,
.invariance ⟨4,4,0x4081810608100,0x60c181060c100,0x101000100010000002003000000005,0x20040004000200000008200200000080⟩,
.invariance ⟨4,3,0x60c1010004000,0x810200100,0x3f178ffa5d20024ba000825,0x20040000800200000008200200000080⟩,
.invariance ⟨4,4,0x4081810608100,0x60c081060c100,0x101000300010000002003000000005,0x20040000400200000008200200000080⟩,
.invariance ⟨4,4,0x4081810608100,0x204081000c100,0xd0f009f0d9d001000200b000000005,0x20040000200200000008200200000080⟩,
.invariance ⟨4,4,0x60c1010004080,0x6041810600100,0x550570555007700002227700004005,0x20040000040200000008200200000080⟩,
.invariance ⟨8,4,0x2042810a041810e1c3040410100,0x60c1810600100,0x110101110007575f111111112227777772070207776767770000000055454545,0x20040000004200000008200200000080⟩,
.invariance ⟨4,3,0x208101000c000,0x1020208100,0x48240201040492048000249,0x20040000002200001000200200000080⟩,
.invariance ⟨9,3,0x860614305020c0880e203840808100,0x1020208100,0x2080092000493c924924a0812db2402082d34936c0000001201041,0x8040000004200000200200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ce3f05,0x1638811440040200000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0xb3cc3f05,0x10001448000200000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x73cc3f05,0x10001442000200000008200200000080⟩,
.invariance ⟨2,2,0x204000,0x204000,0x33ee3f05,0x10011440800200000008200200000080⟩,
.halting 0xffff80013fffe8000ffff8200200000080 49152 5,
.halting 0xffff80007fffe8000ffff8200200000080 16384 5
]

private def group22 : List Outcome := [
.halting 0x410003fffe8000ffff8200200000080 62208 6,
.halting 0x210003fffe8000ffff8200200000080 61952 6,
.halting 0x110003fffe8000ffff8200200000080 61696 6,
.halting 0x90003fffe8000ffff8200200000080 61440 6,
.halting 0x410003fffe2000ffff8200200000080 45824 7,
.halting 0x210003fffe2000ffff8200200000080 45568 7,
.halting 0x110003fffe2000ffff8200200000080 45312 7,
.halting 0x90003fffe2000ffff8200200000080 45056 7,
.halting 0x204003fffe8000ffff8200200000080 29184 6,
.halting 0x84003fffe8000ffff8200200000080 28672 6,
.halting 0x204003fffe2000ffff8200200000080 12800 7,
.halting 0x84003fffe2000ffff8200200000080 12288 7,
.halting 0xffff8100000108000ffff8200200000080 57392 6,
.halting 0xffff8100000088000ffff8200200000080 57376 6,
.halting 0xffff8100000048000ffff8200200000080 57360 6,
.halting 0xffff8100000028000ffff8200200000080 57344 6,
.halting 0xffff8010000082000ffff8200200000080 36896 7,
.halting 0xffff8010000022000ffff8200200000080 36864 7,
.halting 0xffff8040000088000ffff8200200000080 24608 6,
.halting 0xffff8040000028000ffff8200200000080 24576 6,
.halting 0xffff80103fffe800000040200200000080 53251 6,
.halting 0xffff80103fffe800000020200200000080 53250 6,
.halting 0xffff80103fffe800000010200200000080 53249 6,
.halting 0xffff80103fffe800000008200200000080 53248 6,
.halting 0xffff80013fffe200040000200200000080 32783 8,
.halting 0xffff80013fffe200000020200200000080 32770 7,
.halting 0xffff80013fffe200000008200200000080 32768 7,
.halting 0xffff80043fffe800000020200200000080 20482 6,
.halting 0xffff80043fffe800000008200200000080 20480 6,
.halting 0x4001000000088000ffff8200200000080 64288 7,
.halting 0x4001000000028000ffff8200200000080 64256 7,
.halting 0x2001000000108000ffff8200200000080 64048 7
]

private def group23 : List Outcome := [
.halting 0x2001000000088000ffff8200200000080 64032 7,
.halting 0x2001000000048000ffff8200200000080 64016 7,
.halting 0x2001000000028000ffff8200200000080 64000 7,
.halting 0x801000000088000ffff8200200000080 63520 7,
.halting 0x801000000028000ffff8200200000080 63488 7,
.halting 0x40100080008000ffff8200200000080 58336 7,
.halting 0x40100008008000ffff8200200000080 58272 10,
.halting 0x20100100008000ffff8200200000080 58096 7,
.halting 0x20100080008000ffff8200200000080 58080 7,
.halting 0x20100020008000ffff8200200000080 58048 7,
.halting 0x20100008008000ffff8200200000080 58016 10,
.halting 0x10100080008000ffff8200200000080 57824 7,
.halting 0x10100008008000ffff8200200000080 57760 10,
.halting 0x8100100008000ffff8200200000080 57584 7,
.halting 0x8100080008000ffff8200200000080 57568 7,
.halting 0x8100020008000ffff8200200000080 57536 7,
.halting 0x8100008008000ffff8200200000080 57504 10,
.halting 0x4001000000102000ffff8200200000080 47920 8,
.halting 0x4001000000082000ffff8200200000080 47904 8,
.halting 0x4001000000042000ffff8200200000080 47888 8,
.halting 0x4001000000022000ffff8200200000080 47872 8,
.halting 0x2001000000102000ffff8200200000080 47664 8,
.halting 0x2001000000042000ffff8200200000080 47632 8,
.halting 0x2001000000022000ffff8200200000080 47616 11,
.halting 0x1001000000102000ffff8200200000080 47408 8,
.halting 0x1001000000042000ffff8200200000080 47376 8,
.halting 0x1001000000022000ffff8200200000080 47360 11,
.halting 0x40000100000102000ffff8200200000080 44848 9,
.halting 0x40000100000042000ffff8200200000080 44816 9,
.halting 0x40000100000022000ffff8200200000080 44800 12,
.halting 0x20000100000102000ffff8200200000080 44592 9,
.halting 0x20000100000082000ffff8200200000080 44576 9
]

private def group24 : List Outcome := [
.halting 0x20000100000042000ffff8200200000080 44560 9,
.halting 0x20000100000022000ffff8200200000080 44544 9,
.halting 0x8000100000102000ffff8200200000080 44080 9,
.halting 0x8000100000082000ffff8200200000080 44064 9,
.halting 0x8000100000042000ffff8200200000080 44048 9,
.halting 0x8000100000022000ffff8200200000080 44032 9,
.halting 0x200100000082000ffff8200200000080 42528 9,
.halting 0x200100000022000ffff8200200000080 42496 9,
.halting 0x40010080002000ffff8200200000080 37856 8,
.halting 0x40010008002000ffff8200200000080 37792 12,
.halting 0x20010080002000ffff8200200000080 37600 8,
.halting 0x20010020002000ffff8200200000080 37568 8,
.halting 0x10010080002000ffff8200200000080 37344 8,
.halting 0x10010008002000ffff8200200000080 37280 12,
.halting 0x8010080002000ffff8200200000080 37088 8,
.halting 0x8010020002000ffff8200200000080 37056 8,
.halting 0x2000400000108000ffff8200200000080 31280 7,
.halting 0x2000400000088000ffff8200200000080 31264 7,
.halting 0x2000400000048000ffff8200200000080 31248 7,
.halting 0x2000400000028000ffff8200200000080 31232 7,
.halting 0x800400000088000ffff8200200000080 30752 7,
.halting 0x800400000028000ffff8200200000080 30720 7,
.halting 0x40040080008000ffff8200200000080 25568 7,
.halting 0x40040008008000ffff8200200000080 25504 10,
.halting 0x20040080008000ffff8200200000080 25312 7,
.halting 0x20040020008000ffff8200200000080 25280 7,
.halting 0x20040008008000ffff8200200000080 25248 10,
.halting 0x10040080008000ffff8200200000080 25056 7,
.halting 0x10040008008000ffff8200200000080 24992 10,
.halting 0x8040080008000ffff8200200000080 24800 7,
.halting 0x8040020008000ffff8200200000080 24768 7,
.halting 0x8040008008000ffff8200200000080 24736 10
]

private def group25 : List Outcome := [
.halting 0x2000400000102000ffff8200200000080 14896 8,
.halting 0x2000400000042000ffff8200200000080 14864 8,
.halting 0x2000400000022000ffff8200200000080 14848 11,
.halting 0x4010003fffe800000020200200000080 63234 7,
.halting 0x4010003fffe800000008200200000080 63232 7,
.halting 0x2010003fffe800000040200200000080 62979 7,
.halting 0x2010003fffe800000020200200000080 62978 7,
.halting 0x2010003fffe800000010200200000080 62977 7,
.halting 0x2010003fffe800000008200200000080 62976 7,
.halting 0x1010003fffe800000020200200000080 62722 9,
.halting 0x810003fffe800000020200200000080 62466 7,
.halting 0x810003fffe800000008200200000080 62464 7,
.halting 0x400103fffe800020000200200000080 54030 7,
.halting 0x200103fffe800040000200200000080 53775 7,
.halting 0x200103fffe800020000200200000080 53774 7,
.halting 0x200103fffe800008000200200000080 53772 7,
.halting 0x100103fffe800020000200200000080 53518 7,
.halting 0x80103fffe800040000200200000080 53263 7,
.halting 0x80103fffe800020000200200000080 53262 7,
.halting 0x80103fffe800008000200200000080 53260 7,
.halting 0x4010003fffe200000040200200000080 46851 8,
.halting 0x4010003fffe200000020200200000080 46850 8,
.halting 0x4010003fffe200000010200200000080 46849 8,
.halting 0x4010003fffe200000008200200000080 46848 8,
.halting 0x2010003fffe200000040200200000080 46595 8,
.halting 0x2010003fffe200000020200200000080 46594 10,
.halting 0x2010003fffe200000010200200000080 46593 8,
.halting 0x1010003fffe200000040200200000080 46339 8,
.halting 0x1010003fffe200000020200200000080 46338 10,
.halting 0x1010003fffe200000010200200000080 46337 8,
.halting 0x810003fffe200000040200200000080 46083 10,
.halting 0x810003fffe200000020200200000080 46082 10
]

private def group26 : List Outcome := [
.halting 0x810003fffe200000010200200000080 46081 10,
.halting 0x810003fffe200000008200200000080 46080 21,
.halting 0x201003fffe200020000200200000080 41486 10,
.halting 0x201003fffe200008000200200000080 41484 10,
.halting 0x201003fffe200000020200200000080 41474 9,
.halting 0x201003fffe200000008200200000080 41472 9,
.halting 0x400000013fffe200020000200200000080 36622 10,
.halting 0x400000013fffe200008000200200000080 36620 9,
.halting 0x1000013fffe200020000200200000080 34062 10,
.halting 0x400013fffe200020000200200000080 33550 8,
.halting 0x200013fffe200020000200200000080 33294 8,
.halting 0x200013fffe200008000200200000080 33292 8,
.halting 0x100013fffe200020000200200000080 33038 8,
.halting 0x80013fffe200020000200200000080 32782 8,
.halting 0x80013fffe200008000200200000080 32780 8,
.halting 0x2004003fffe800000040200200000080 30211 7,
.halting 0x2004003fffe800000020200200000080 30210 7,
.halting 0x2004003fffe800000010200200000080 30209 7,
.halting 0x2004003fffe800000008200200000080 30208 7,
.halting 0x804003fffe800000020200200000080 29698 7,
.halting 0x804003fffe800000008200200000080 29696 7,
.halting 0x400043fffe800020000200200000080 21262 7,
.halting 0x200043fffe800020000200200000080 21006 7,
.halting 0x200043fffe800008000200200000080 21004 7,
.halting 0x100043fffe800020000200200000080 20750 7,
.halting 0x80043fffe800020000200200000080 20494 7,
.halting 0x80043fffe800008000200200000080 20492 7,
.halting 0x2004003fffe200000040200200000080 13827 8,
.halting 0x2004003fffe200000020200200000080 13826 10,
.halting 0x2004003fffe200000010200200000080 13825 8,
.halting 0x804003fffe200000020200200000080 13314 10,
.halting 0xffff810000100800000020200200000080 57458 7
]

private def group27 : List Outcome := [
.halting 0xffff810000100800000008200200000080 57456 7,
.halting 0xffff810000080800000040200200000080 57443 7,
.halting 0xffff810000080800000020200200000080 57442 7,
.halting 0xffff810000080800000010200200000080 57441 7,
.halting 0xffff810000080800000008200200000080 57440 7,
.halting 0xffff810000040800000020200200000080 57426 9,
.halting 0xffff810000020800000020200200000080 57410 7,
.halting 0xffff810000020800000008200200000080 57408 7,
.halting 0xffff801000010800002000200200000080 53306 7,
.halting 0xffff801000010800000200200200000080 53302 10,
.halting 0xffff801000008800004000200200000080 53291 7,
.halting 0xffff801000008800002000200200000080 53290 7,
.halting 0xffff801000008800000800200200000080 53288 7,
.halting 0xffff801000008800000200200200000080 53286 10,
.halting 0xffff801000004800002000200200000080 53274 7,
.halting 0xffff801000004800000200200200000080 53270 10,
.halting 0xffff801000002800004000200200000080 53259 7,
.halting 0xffff801000002800002000200200000080 53258 7,
.halting 0xffff801000002800000800200200000080 53256 7,
.halting 0xffff801000002800000200200200000080 53254 10,
.halting 0xffff801010000200000040200200000080 37107 9,
.halting 0xffff801010000200000020200200000080 37106 9,
.halting 0xffff801010000200000010200200000080 37105 9,
.halting 0xffff801010000200000008200200000080 37104 9,
.halting 0xffff801000080200000040200200000080 36963 8,
.halting 0xffff801000080200000020200200000080 36962 8,
.halting 0xffff801000080200000010200200000080 36961 8,
.halting 0xffff801000080200000008200200000080 36960 8,
.halting 0xffff801000020200000020200200000080 36930 8,
.halting 0xffff801000020200000008200200000080 36928 8,
.halting 0xffff800110000200000800200200000080 33016 9,
.halting 0xffff800100010200002000200200000080 32826 8
]

private def group28 : List Outcome := [
.halting 0xffff800100010200000200200200000080 32822 12,
.halting 0xffff800100008200002000200200000080 32810 8,
.halting 0xffff800100008200000800200200000080 32808 8,
.halting 0xffff800100008200000200200200000080 32806 12,
.halting 0xffff800100004200002000200200000080 32794 8,
.halting 0xffff800100004200000200200200000080 32790 12,
.halting 0xffff800100002200002000200200000080 32778 8,
.halting 0xffff800100002200000800200200000080 32776 8,
.halting 0xffff800100002200000200200200000080 32774 12,
.halting 0xffff804000080800000040200200000080 24675 7,
.halting 0xffff804000080800000020200200000080 24674 7,
.halting 0xffff804000080800000010200200000080 24673 7,
.halting 0xffff804000080800000008200200000080 24672 7,
.halting 0xffff804000020800000020200200000080 24642 7,
.halting 0xffff804000020800000008200200000080 24640 7,
.halting 0xffff800400010800002000200200000080 20538 7,
.halting 0xffff800400010800000200200200000080 20534 10,
.halting 0xffff800400008800002000200200000080 20522 7,
.halting 0xffff800400008800000800200200000080 20520 7,
.halting 0xffff800400008800000200200200000080 20518 10,
.halting 0xffff800400004800002000200200000080 20506 7,
.halting 0xffff800400004800000200200200000080 20502 10,
.halting 0xffff800400002800002000200200000080 20490 7,
.halting 0xffff800400002800000800200200000080 20488 7,
.halting 0xffff800400002800000200200200000080 20486 10,
.halting 0x400100000080800000040200200000080 64355 8,
.halting 0x400100000080800000020200200000080 64354 8,
.halting 0x400100000080800000010200200000080 64353 8,
.halting 0x400100000080800000008200200000080 64352 8,
.halting 0x400100000020800000020200200000080 64322 8,
.halting 0x400100000020800000008200200000080 64320 8,
.halting 0x200100000100800000040200200000080 64115 8
]

private def group29 : List Outcome := [
.halting 0x200100000100800000020200200000080 64114 8,
.halting 0x200100000100800000010200200000080 64113 8,
.halting 0x200100000100800000008200200000080 64112 8,
.halting 0x200100000080800000040200200000080 64099 8,
.halting 0x200100000080800000020200200000080 64098 10,
.halting 0x200100000080800000010200200000080 64097 8,
.halting 0x200100000080800000008200200000080 64096 12,
.halting 0x200100000040800000040200200000080 64083 8,
.halting 0x200100000040800000020200200000080 64082 10,
.halting 0x200100000040800000010200200000080 64081 8,
.halting 0x200100000020800000040200200000080 64067 10,
.halting 0x200100000020800000020200200000080 64066 10,
.halting 0x200100000020800000010200200000080 64065 10,
.halting 0x200100000020800000008200200000080 64064 14,
.halting 0x100100000080800000040200200000080 63843 10,
.halting 0x100100000080800000020200200000080 63842 10,
.halting 0x100100000080800000010200200000080 63841 10,
.halting 0x100100000080800000008200200000080 63840 10,
.halting 0x100100000008800002000200200000080 63786 10,
.halting 0x100100000008800000800200200000080 63784 10,
.halting 0x100100000008800000200200200000080 63782 14,
.halting 0x100100000008800000020200200000080 63778 9,
.halting 0x100100000008800000008200200000080 63776 9,
.halting 0x80100000080800000040200200000080 63587 8,
.halting 0x80100000080800000020200200000080 63586 10,
.halting 0x80100000080800000010200200000080 63585 8,
.halting 0x80100000080800000008200200000080 63584 12,
.halting 0x80100000020800000020200200000080 63554 10,
.halting 0x80100000010800002000200200000080 63546 10,
.halting 0x80100000010800000200200200000080 63542 14,
.halting 0x80100000010800000020200200000080 63538 9,
.halting 0x80100000010800000008200200000080 63536 9
]

private def group30 : List Outcome := [
.halting 0x80100000004800002000200200000080 63514 10,
.halting 0x80100000004800000200200200000080 63510 12,
.halting 0x80100000004800000020200200000080 63506 9,
.halting 0x80100000004800000008200200000080 63504 9,
.halting 0x40100000010800002000200200000080 63290 8,
.halting 0x40100000010800000200200200000080 63286 12,
.halting 0x40100000008800002000200200000080 63274 8,
.halting 0x40100000008800000800200200000080 63272 8,
.halting 0x40100000008800000200200200000080 63270 12,
.halting 0x40100000004800002000200200000080 63258 8,
.halting 0x40100000004800000200200200000080 63254 12,
.halting 0x40100000002800002000200200000080 63242 8,
.halting 0x40100000002800000800200200000080 63240 8,
.halting 0x40100000002800000200200200000080 63238 12,
.halting 0x20100000010800020000200200000080 63038 10,
.halting 0x20100000010800010000200200000080 63037 10,
.halting 0x20100000010800004000200200000080 63035 8,
.halting 0x20100000010800002000200200000080 63034 8,
.halting 0x20100000010800001000200200000080 63033 8,
.halting 0x20100000010800000200200200000080 63030 10,
.halting 0x20100000008800020000200200000080 63022 10,
.halting 0x20100000008800010000200200000080 63021 10,
.halting 0x20100000008800008000200200000080 63020 10,
.halting 0x20100000008800004000200200000080 63019 8,
.halting 0x20100000008800001000200200000080 63017 18,
.halting 0x20100000008800000200200200000080 63014 10,
.halting 0x20100000004800020000200200000080 63006 10,
.halting 0x20100000004800010000200200000080 63005 10,
.halting 0x20100000004800004000200200000080 63003 8,
.halting 0x20100000004800002000200200000080 63002 8,
.halting 0x20100000004800001000200200000080 63001 8,
.halting 0x20100000004800000200200200000080 62998 10
]

private def group31 : List Outcome := [
.halting 0x20100000002800020000200200000080 62990 10,
.halting 0x20100000002800010000200200000080 62989 10,
.halting 0x20100000002800008000200200000080 62988 10,
.halting 0x20100000002800004000200200000080 62987 8,
.halting 0x20100000002800002000200200000080 62986 11,
.halting 0x20100000002800001000200200000080 62985 11,
.halting 0x20100000002800000800200200000080 62984 14,
.halting 0x20100000002800000200200200000080 62982 10,
.halting 0x10100000008800000200200200000080 62758 9,
.halting 0x10100000002800000200200200000080 62726 9,
.halting 0x8100000010800002000200200000080 62522 8,
.halting 0x8100000010800000200200200000080 62518 10,
.halting 0x8100000008800000400200200000080 62503 9,
.halting 0x8100000008800000200200200000080 62502 10,
.halting 0x8100000008800000100200200000080 62501 9,
.halting 0x8100000004800002000200200000080 62490 8,
.halting 0x8100000004800000200200200000080 62486 10,
.halting 0x8100000002800002000200200000080 62474 11,
.halting 0x8100000002800000400200200000080 62471 9,
.halting 0x8100000002800000200200200000080 62470 10,
.halting 0x8100000002800000100200200000080 62469 9,
.halting 0x40010008000800000040200200000080 59363 8,
.halting 0x40010008000800000020200200000080 59362 8,
.halting 0x40010008000800000010200200000080 59361 8,
.halting 0x40010008000800000008200200000080 59360 8,
.halting 0x40010000800800000040200200000080 59299 11,
.halting 0x40010000800800000020200200000080 59298 11,
.halting 0x40010000800800000010200200000080 59297 11,
.halting 0x40010000800800000008200200000080 59296 11,
.halting 0x20010010000800000040200200000080 59123 8,
.halting 0x20010010000800000020200200000080 59122 8,
.halting 0x20010010000800000010200200000080 59121 8
]

private def group32 : List Outcome := [
.halting 0x20010010000800000008200200000080 59120 8,
.halting 0x20010008000800000040200200000080 59107 8,
.halting 0x20010008000800000020200200000080 59106 10,
.halting 0x20010008000800000010200200000080 59105 8,
.halting 0x20010004000800000040200200000080 59091 13,
.halting 0x20010004000800000020200200000080 59090 13,
.halting 0x20010004000800000010200200000080 59089 13,
.halting 0x20010004000800000008200200000080 59088 13,
.halting 0x20010002000800000040200200000080 59075 8,
.halting 0x20010002000800000020200200000080 59074 10,
.halting 0x20010002000800000010200200000080 59073 8,
.halting 0x20010000800800000040200200000080 59043 11,
.halting 0x20010000800800000020200200000080 59042 13,
.halting 0x20010000800800000010200200000080 59041 11,
.halting 0x10010008000800000040200200000080 58851 8,
.halting 0x10010008000800000020200200000080 58850 10,
.halting 0x10010008000800000010200200000080 58849 8,
.halting 0x10010000800800000040200200000080 58787 11,
.halting 0x10010000800800000020200200000080 58786 13,
.halting 0x10010000800800000010200200000080 58785 11,
.halting 0x8010010000800000020200200000080 58610 8,
.halting 0x8010010000800000008200200000080 58608 8,
.halting 0x8010008000800000040200200000080 58595 10,
.halting 0x8010008000800000020200200000080 58594 10,
.halting 0x8010008000800000010200200000080 58593 10,
.halting 0x8010008000800000008200200000080 58592 13,
.halting 0x8010002000800000020200200000080 58562 10,
.halting 0x8010000800800000040200200000080 58531 13,
.halting 0x8010000800800000020200200000080 58530 13,
.halting 0x8010000800800000010200200000080 58529 13,
.halting 0x8010000800800000008200200000080 58528 16,
.halting 0x4010002000800020000200200000080 58318 10
]

private def group33 : List Outcome := [
.halting 0x4010002000800000020200200000080 58306 9,
.halting 0x4010002000800000008200200000080 58304 9,
.halting 0x4010000100800020000200200000080 58238 8,
.halting 0x4010000080800040000200200000080 58223 8,
.halting 0x4010000080800020000200200000080 58222 8,
.halting 0x4010000080800010000200200000080 58221 8,
.halting 0x4010000080800002000200200000080 58218 13,
.halting 0x4010000080800000080200200000080 58212 16,
.halting 0x4010000040800020000200200000080 58206 16,
.halting 0x4010000020800040000200200000080 58191 15,
.halting 0x4010000020800020000200200000080 58190 8,
.halting 0x4010000020800010000200200000080 58189 10,
.halting 0x2010004000800020000200200000080 58078 10,
.halting 0x2010004000800010000200200000080 58077 12,
.halting 0x2010004000800008000200200000080 58076 10,
.halting 0x2010004000800000800200200000080 58072 13,
.halting 0x2010004000800000020200200000080 58066 9,
.halting 0x2010004000800000008200200000080 58064 9,
.halting 0x2010000100800020000200200000080 57982 8,
.halting 0x2010000100800010000200200000080 57981 10,
.halting 0x2010000100800008000200200000080 57980 8,
.halting 0x2010000080800040000200200000080 57967 8,
.halting 0x2010000080800010000200200000080 57965 16,
.halting 0x2010000080800002000200200000080 57962 13,
.halting 0x2010000080800000080200200000080 57956 16,
.halting 0x2010000040800020000200200000080 57950 16,
.halting 0x2010000040800010000200200000080 57949 10,
.halting 0x2010000040800008000200200000080 57948 16,
.halting 0x2010000040800002000200200000080 57946 9,
.halting 0x2010000020800040000200200000080 57935 15,
.halting 0x2010000020800010000200200000080 57933 10,
.halting 0x2010000020800004000200200000080 57931 9
]

private def group34 : List Outcome := [
.halting 0x2010000020800002000200200000080 57930 11,
.halting 0x2010000020800001000200200000080 57929 9,
.halting 0x2010000020800000800200200000080 57928 19,
.halting 0x1010002000800020000200200000080 57806 10,
.halting 0x1010002000800000020200200000080 57794 9,
.halting 0x1010002000800000008200200000080 57792 9,
.halting 0x1010000100800020000200200000080 57726 8,
.halting 0x1010000080800040000200200000080 57711 8,
.halting 0x1010000080800020000200200000080 57710 8,
.halting 0x1010000080800010000200200000080 57709 8,
.halting 0x1010000080800002000200200000080 57706 13,
.halting 0x1010000080800000080200200000080 57700 16,
.halting 0x1010000040800020000200200000080 57694 16,
.halting 0x1010000020800040000200200000080 57679 15,
.halting 0x1010000020800020000200200000080 57678 8,
.halting 0x1010000020800010000200200000080 57677 10,
.halting 0x810000100800020000200200000080 57470 8,
.halting 0x810000100800010000200200000080 57469 10,
.halting 0x810000100800008000200200000080 57468 8,
.halting 0x810000080800040000200200000080 57455 8,
.halting 0x810000080800008000200200000080 57452 12,
.halting 0x810000080800002000200200000080 57450 13,
.halting 0x810000080800000080200200000080 57444 16,
.halting 0x810000040800020000200200000080 57438 16,
.halting 0x810000040800010000200200000080 57437 10,
.halting 0x810000040800008000200200000080 57436 16,
.halting 0x810000040800002000200200000080 57434 9,
.halting 0x810000020800040000200200000080 57423 15,
.halting 0x810000020800010000200200000080 57421 10,
.halting 0x810000020800004000200200000080 57419 9,
.halting 0x810000020800002000200200000080 57418 11,
.halting 0x810000020800001000200200000080 57417 9
]

private def group35 : List Outcome := [
.halting 0x810000020800000800200200000080 57416 19,
.halting 0x4000001000008800008000200200000080 57132 15,
.halting 0x4000001000002800008000200200000080 57100 15,
.halting 0x2000001000010800040000200200000080 56895 13,
.halting 0x2000001000010800020000200200000080 56894 11,
.halting 0x2000001000010800010000200200000080 56893 16,
.halting 0x2000001000010800008000200200000080 56892 11,
.halting 0x2000001000008800040000200200000080 56879 13,
.halting 0x2000001000008800020000200200000080 56878 11,
.halting 0x2000001000008800010000200200000080 56877 16,
.halting 0x2000001000008800008000200200000080 56876 11,
.halting 0x2000001000004800040000200200000080 56863 13,
.halting 0x2000001000004800020000200200000080 56862 11,
.halting 0x2000001000004800010000200200000080 56861 16,
.halting 0x2000001000004800008000200200000080 56860 11,
.halting 0x2000001000002800040000200200000080 56847 13,
.halting 0x2000001000002800020000200200000080 56846 11,
.halting 0x2000001000002800010000200200000080 56845 16,
.halting 0x2000001000002800008000200200000080 56844 11,
.halting 0x1000001000010800008000200200000080 56636 10,
.halting 0x1000001000008800040000200200000080 56623 10,
.halting 0x1000001000008800020000200200000080 56622 12,
.halting 0x1000001000008800010000200200000080 56621 10,
.halting 0x1000001000008800008000200200000080 56620 10,
.halting 0x1000001000004800008000200200000080 56604 10,
.halting 0x1000001000002800040000200200000080 56591 10,
.halting 0x1000001000002800020000200200000080 56590 12,
.halting 0x1000001000002800010000200200000080 56589 10,
.halting 0x1000001000002800008000200200000080 56588 10,
.halting 0x800001000010800020000200200000080 56382 14,
.halting 0x800001000008800040000200200000080 56367 13,
.halting 0x800001000008800020000200200000080 56366 11
]

private def group36 : List Outcome := [
.halting 0x800001000008800010000200200000080 56365 16,
.halting 0x800001000008800008000200200000080 56364 11,
.halting 0x800001000004800020000200200000080 56350 14,
.halting 0x800001000002800040000200200000080 56335 13,
.halting 0x800001000002800020000200200000080 56334 11,
.halting 0x800001000002800010000200200000080 56333 16,
.halting 0x800001000002800008000200200000080 56332 11,
.halting 0x400001000010800020000200200000080 56126 8,
.halting 0x400001000008800020000200200000080 56110 8,
.halting 0x400001000004800020000200200000080 56094 8,
.halting 0x400001000002800020000200200000080 56078 8,
.halting 0x200001000010800040000200200000080 55871 8,
.halting 0x200001000010800020000200200000080 55870 8,
.halting 0x200001000010800010000200200000080 55869 10,
.halting 0x200001000010800008000200200000080 55868 8,
.halting 0x200001000008800040000200200000080 55855 8,
.halting 0x200001000008800010000200200000080 55853 10,
.halting 0x200001000004800040000200200000080 55839 8,
.halting 0x200001000004800020000200200000080 55838 8,
.halting 0x200001000004800010000200200000080 55837 10,
.halting 0x200001000004800008000200200000080 55836 8,
.halting 0x200001000002800040000200200000080 55823 8,
.halting 0x200001000002800020000200200000080 55822 11,
.halting 0x200001000002800010000200200000080 55821 10,
.halting 0x200001000002800008000200200000080 55820 11,
.halting 0x100001000010800020000200200000080 55614 8,
.halting 0x100001000008800008000200200000080 55596 19,
.halting 0x100001000004800020000200200000080 55582 8,
.halting 0x100001000002800020000200200000080 55566 11,
.halting 0x100001000002800008000200200000080 55564 19,
.halting 0x80001000008800040000200200000080 55343 8,
.halting 0x80001000008800020000200200000080 55342 17
]

private def group37 : List Outcome := [
.halting 0x80001000008800008000200200000080 55340 17,
.halting 0x80001000004800020000200200000080 55326 17,
.halting 0x80001000002800040000200200000080 55311 8,
.halting 0x80001000002800020000200200000080 55310 13,
.halting 0x40001000008800008000200200000080 55084 9,
.halting 0x40001000002800008000200200000080 55052 9,
.halting 0x20001000010800020000200200000080 54846 11,
.halting 0x20001000008800020000200200000080 54830 11,
.halting 0x20001000008800010000200200000080 54829 9,
.halting 0x20001000008800008000200200000080 54828 11,
.halting 0x20001000004800020000200200000080 54814 11,
.halting 0x20001000002800020000200200000080 54798 11,
.halting 0x20001000002800010000200200000080 54797 9,
.halting 0x20001000002800008000200200000080 54796 11,
.halting 0x10001000010800020000200200000080 54590 13,
.halting 0x10001000008800020000200200000080 54574 13,
.halting 0x10001000008800008000200200000080 54572 9,
.halting 0x10001000004800020000200200000080 54558 13,
.halting 0x10001000002800020000200200000080 54542 13,
.halting 0x10001000002800008000200200000080 54540 9,
.halting 0x8001000010800020000200200000080 54334 11,
.halting 0x8001000008800020000200200000080 54318 11,
.halting 0x8001000008800008000200200000080 54316 11,
.halting 0x8001000004800020000200200000080 54302 11,
.halting 0x8001000002800020000200200000080 54286 11,
.halting 0x8001000002800008000200200000080 54284 11,
.halting 0x4001010000800002000200200000080 54266 8,
.halting 0x4001010000800000200200200000080 54262 11,
.halting 0x4001008000800004000200200000080 54251 8,
.halting 0x4001008000800002000200200000080 54250 8,
.halting 0x4001008000800001000200200000080 54249 17,
.halting 0x4001008000800000800200200000080 54248 8
]

private def group38 : List Outcome := [
.halting 0x4001008000800000200200200000080 54246 11,
.halting 0x4001004000800002000200200000080 54234 8,
.halting 0x4001004000800000200200200000080 54230 11,
.halting 0x4001000800800004000200200000080 54187 12,
.halting 0x4001000800800002000200200000080 54186 10,
.halting 0x4001000800800000800200200000080 54184 10,
.halting 0x4001000800800000200200200000080 54182 13,
.halting 0x4001000400800002000200200000080 54170 14,
.halting 0x4001000200800002000200200000080 54154 13,
.halting 0x4001000080800002000200200000080 54122 10,
.halting 0x4001000040800002000200200000080 54106 10,
.halting 0x2001010000800002000200200000080 54010 8,
.halting 0x2001010000800000200200200000080 54006 11,
.halting 0x2001008000800010000200200000080 53997 13,
.halting 0x2001008000800004000200200000080 53995 8,
.halting 0x2001002000800010000200200000080 53965 13,
.halting 0x2001002000800004000200200000080 53963 8,
.halting 0x2001002000800001000200200000080 53961 27,
.halting 0x2001001000800000800200200000080 53944 9,
.halting 0x2001000800800010000200200000080 53933 18,
.halting 0x2001000800800004000200200000080 53931 12,
.halting 0x2001000800800002000200200000080 53930 10,
.halting 0x2001000800800001000200200000080 53929 9,
.halting 0x2001000800800000800200200000080 53928 10,
.halting 0x2001000800800000200200200000080 53926 13,
.halting 0x2001000400800002000200200000080 53914 14,
.halting 0x2001000400800000800200200000080 53912 9,
.halting 0x2001000200800002000200200000080 53898 13,
.halting 0x2001000080800002000200200000080 53866 10,
.halting 0x2001000040800002000200200000080 53850 10,
.halting 0x2001000020800002000200200000080 53834 10,
.halting 0x2001000008800010000200200000080 53805 12
]

private def group39 : List Outcome := [
.halting 0x2001000002800010000200200000080 53773 12,
.halting 0x1001010000800002000200200000080 53754 8,
.halting 0x1001010000800000200200200000080 53750 11,
.halting 0x1001008000800004000200200000080 53739 8,
.halting 0x1001008000800002000200200000080 53738 8,
.halting 0x1001008000800001000200200000080 53737 17,
.halting 0x1001008000800000800200200000080 53736 8,
.halting 0x1001008000800000200200200000080 53734 11,
.halting 0x1001004000800002000200200000080 53722 8,
.halting 0x1001004000800000200200200000080 53718 11,
.halting 0x1001002000800002000200200000080 53706 26,
.halting 0x1001000800800004000200200000080 53675 12,
.halting 0x1001000800800002000200200000080 53674 10,
.halting 0x1001000800800000800200200000080 53672 10,
.halting 0x1001000800800000200200200000080 53670 13,
.halting 0x1001000400800002000200200000080 53658 14,
.halting 0x1001000200800002000200200000080 53642 13,
.halting 0x1001000080800002000200200000080 53610 10,
.halting 0x1001000040800002000200200000080 53594 10,
.halting 0x1001000020800002000200200000080 53578 16,
.halting 0x801010000800002000200200000080 53498 8,
.halting 0x801010000800000200200200000080 53494 11,
.halting 0x801008000800004000200200000080 53483 8,
.halting 0x801008000800002000200200000080 53482 12,
.halting 0x801008000800001000200200000080 53481 21,
.halting 0x801008000800000800200200000080 53480 12,
.halting 0x801008000800000200200200000080 53478 15,
.halting 0x801002000800004000200200000080 53451 8,
.halting 0x801002000800002000200200000080 53450 12,
.halting 0x801002000800000200200200000080 53446 15,
.halting 0x801001000800000800200200000080 53432 9,
.halting 0x801000800800004000200200000080 53419 12
]

private def group40 : List Outcome := [
.halting 0x801000800800002000200200000080 53418 10,
.halting 0x801000800800001000200200000080 53417 9,
.halting 0x801000800800000800200200000080 53416 10,
.halting 0x801000800800000200200200000080 53414 13,
.halting 0x801000400800002000200200000080 53402 14,
.halting 0x801000400800000800200200000080 53400 9,
.halting 0x801000200800002000200200000080 53386 13,
.halting 0x801000080800002000200200000080 53354 10,
.halting 0x801000040800002000200200000080 53338 10,
.halting 0x801000020800002000200200000080 53322 10,
.halting 0x400100000100200000020200200000080 47986 9,
.halting 0x400100000100200000008200200000080 47984 9,
.halting 0x400100000080200000040200200000080 47971 9,
.halting 0x400100000080200000020200200000080 47970 9,
.halting 0x400100000080200000010200200000080 47969 9,
.halting 0x400100000080200000008200200000080 47968 9,
.halting 0x400100000040200000020200200000080 47954 11,
.halting 0x400100000020200000020200200000080 47938 9,
.halting 0x400100000020200000008200200000080 47936 9,
.halting 0x200100000100200000040200200000080 47731 9,
.halting 0x200100000100200000020200200000080 47730 9,
.halting 0x200100000100200000010200200000080 47729 9,
.halting 0x200100000100200000008200200000080 47728 9,
.halting 0x200100000080200000040200200000080 47715 11,
.halting 0x200100000080200000020200200000080 47714 13,
.halting 0x200100000080200000010200200000080 47713 11,
.halting 0x200100000080200000008200200000080 47712 15,
.halting 0x200100000040200000040200200000080 47699 9,
.halting 0x200100000040200000020200200000080 47698 11,
.halting 0x200100000040200000010200200000080 47697 9,
.halting 0x200100000008200040000200200000080 47663 12,
.halting 0x200100000008200004000200200000080 47659 11
]

private def group41 : List Outcome := [
.halting 0x200100000008200001000200200000080 47657 25,
.halting 0x200100000008200000400200200000080 47655 19,
.halting 0x200100000008200000200200200000080 47654 13,
.halting 0x200100000008200000040200200000080 47651 10,
.halting 0x200100000008200000020200200000080 47650 10,
.halting 0x200100000008200000010200200000080 47649 10,
.halting 0x200100000008200000008200200000080 47648 10,
.halting 0x100100000100200000020200200000080 47474 9,
.halting 0x100100000100200000008200200000080 47472 9,
.halting 0x100100000080200000040200200000080 47459 11,
.halting 0x100100000080200000020200200000080 47458 11,
.halting 0x100100000080200000010200200000080 47457 11,
.halting 0x100100000080200000008200200000080 47456 11,
.halting 0x100100000040200000020200200000080 47442 11,
.halting 0x100100000008200004000200200000080 47403 11,
.halting 0x100100000008200002000200200000080 47402 11,
.halting 0x100100000008200000800200200000080 47400 11,
.halting 0x100100000008200000200200200000080 47398 14,
.halting 0x100100000008200000040200200000080 47395 10,
.halting 0x100100000008200000020200200000080 47394 10,
.halting 0x100100000008200000010200200000080 47393 10,
.halting 0x100100000008200000008200200000080 47392 10,
.halting 0x80100000100200000020200200000080 47218 11,
.halting 0x80100000100200000008200200000080 47216 11,
.halting 0x80100000080200000040200200000080 47203 11,
.halting 0x80100000080200000020200200000080 47202 13,
.halting 0x80100000080200000010200200000080 47201 11,
.halting 0x80100000080200000008200200000080 47200 15,
.halting 0x80100000040200000020200200000080 47186 13,
.halting 0x80100000010200002000200200000080 47162 11,
.halting 0x80100000010200000200200200000080 47158 14,
.halting 0x80100000010200000040200200000080 47155 10
]

private def group42 : List Outcome := [
.halting 0x80100000010200000020200200000080 47154 10,
.halting 0x80100000010200000010200200000080 47153 10,
.halting 0x80100000010200000008200200000080 47152 10,
.halting 0x80100000008200000400200200000080 47143 12,
.halting 0x80100000008200000200200200000080 47142 13,
.halting 0x80100000008200000100200200000080 47141 12,
.halting 0x80100000008200000040200200000080 47139 12,
.halting 0x80100000008200000020200200000080 47138 10,
.halting 0x80100000008200000010200200000080 47137 12,
.halting 0x80100000008200000008200200000080 47136 10,
.halting 0x80100000004200002000200200000080 47130 11,
.halting 0x80100000004200000200200200000080 47126 13,
.halting 0x80100000004200000040200200000080 47123 10,
.halting 0x80100000004200000020200200000080 47122 10,
.halting 0x80100000004200000010200200000080 47121 10,
.halting 0x80100000004200000008200200000080 47120 10,
.halting 0x40100000010200002000200200000080 46906 9,
.halting 0x40100000010200000200200200000080 46902 12,
.halting 0x40100000008200008000200200000080 46892 11,
.halting 0x40100000008200004000200200000080 46891 9,
.halting 0x40100000008200002000200200000080 46890 9,
.halting 0x40100000008200000800200200000080 46888 9,
.halting 0x40100000008200000200200200000080 46886 12,
.halting 0x40100000004200002000200200000080 46874 9,
.halting 0x40100000004200000200200200000080 46870 12,
.halting 0x40100000002200008000200200000080 46860 11,
.halting 0x40100000002200004000200200000080 46859 9,
.halting 0x40100000002200002000200200000080 46858 9,
.halting 0x40100000002200000800200200000080 46856 9,
.halting 0x40100000002200000200200200000080 46854 12,
.halting 0x20100010000200000008200200000080 46832 13,
.halting 0x20100004000200000008200200000080 46800 21
]

private def group43 : List Outcome := [
.halting 0x20100001000200000008200200000080 46768 18,
.halting 0x20100000100200000008200200000080 46704 12,
.halting 0x20100000080200000008200200000080 46688 12,
.halting 0x20100000020200000008200200000080 46656 12,
.halting 0x20100000010200010000200200000080 46653 11,
.halting 0x20100000010200004000200200000080 46651 9,
.halting 0x20100000010200002000200200000080 46650 12,
.halting 0x20100000010200001000200200000080 46649 9,
.halting 0x20100000010200000200200200000080 46646 10,
.halting 0x20100000010200000100200200000080 46645 18,
.halting 0x20100000010200000080200200000080 46644 13,
.halting 0x20100000010200000008200200000080 46640 11,
.halting 0x20100000008200010000200200000080 46637 11,
.halting 0x20100000008200004000200200000080 46635 9,
.halting 0x20100000008200002000200200000080 46634 12,
.halting 0x20100000008200000200200200000080 46630 10,
.halting 0x20100000008200000100200200000080 46629 18,
.halting 0x20100000008200000080200200000080 46628 13,
.halting 0x20100000008200000008200200000080 46624 11,
.halting 0x20100000004200010000200200000080 46621 11,
.halting 0x20100000004200004000200200000080 46619 9,
.halting 0x20100000004200002000200200000080 46618 12,
.halting 0x20100000004200001000200200000080 46617 9,
.halting 0x20100000004200000200200200000080 46614 10,
.halting 0x20100000004200000100200200000080 46613 18,
.halting 0x20100000004200000080200200000080 46612 13,
.halting 0x20100000004200000008200200000080 46608 11,
.halting 0x20100000002200010000200200000080 46605 11,
.halting 0x20100000002200004000200200000080 46603 9,
.halting 0x20100000002200002000200200000080 46602 12,
.halting 0x20100000002200001000200200000080 46601 12,
.halting 0x20100000002200000200200200000080 46598 10
]

private def group44 : List Outcome := [
.halting 0x20100000002200000100200200000080 46597 18,
.halting 0x20100000002200000080200200000080 46596 13,
.halting 0x20100000002200000008200200000080 46592 11,
.halting 0x10100000080200000008200200000080 46432 12,
.halting 0x10100000020200000008200200000080 46400 12,
.halting 0x10100000010200000200200200000080 46390 10,
.halting 0x10100000008200004000200200000080 46379 9,
.halting 0x10100000008200000200200200000080 46374 10,
.halting 0x10100000008200000008200200000080 46368 11,
.halting 0x10100000004200000200200200000080 46358 10,
.halting 0x10100000002200004000200200000080 46347 9,
.halting 0x10100000002200000200200200000080 46342 10,
.halting 0x10100000002200000008200200000080 46336 11,
.halting 0x8100000010200002000200200000080 46138 34,
.halting 0x8100000010200000400200200000080 46135 10,
.halting 0x8100000010200000200200200000080 46134 17,
.halting 0x8100000010200000100200200000080 46133 10,
.halting 0x8100000008200002000200200000080 46122 34,
.halting 0x8100000008200000400200200000080 46119 10,
.halting 0x8100000008200000200200200000080 46118 10,
.halting 0x8100000008200000100200200000080 46117 10,
.halting 0x8100000004200002000200200000080 46106 34,
.halting 0x8100000004200000400200200000080 46103 10,
.halting 0x8100000004200000200200200000080 46102 15,
.halting 0x8100000004200000100200200000080 46101 10,
.halting 0x8100000002200002000200200000080 46090 34,
.halting 0x8100000002200000400200200000080 46087 10,
.halting 0x8100000002200000200200200000080 46086 10,
.halting 0x8100000002200000100200200000080 46085 10,
.halting 0x4000010000100200000020200200000080 44914 10,
.halting 0x4000010000100200000008200200000080 44912 10,
.halting 0x4000010000080200000040200200000080 44899 12
]

private def group45 : List Outcome := [
.halting 0x4000010000080200000020200200000080 44898 12,
.halting 0x4000010000080200000010200200000080 44897 12,
.halting 0x4000010000080200000008200200000080 44896 12,
.halting 0x4000010000040200000020200200000080 44882 12,
.halting 0x4000010000008200040000200200000080 44847 14,
.halting 0x4000010000008200020000200200000080 44846 16,
.halting 0x4000010000008200008000200200000080 44844 14,
.halting 0x4000010000008200004000200200000080 44843 12,
.halting 0x4000010000008200002000200200000080 44842 12,
.halting 0x4000010000008200000800200200000080 44840 12,
.halting 0x4000010000008200000200200200000080 44838 16,
.halting 0x4000010000008200000040200200000080 44835 11,
.halting 0x4000010000008200000020200200000080 44834 11,
.halting 0x4000010000008200000010200200000080 44833 11,
.halting 0x4000010000008200000008200200000080 44832 11,
.halting 0x2000010000100200000040200200000080 44659 10,
.halting 0x2000010000100200000020200200000080 44658 10,
.halting 0x2000010000100200000010200200000080 44657 10,
.halting 0x2000010000100200000008200200000080 44656 10,
.halting 0x2000010000080200000040200200000080 44643 10,
.halting 0x2000010000080200000020200200000080 44642 12,
.halting 0x2000010000080200000010200200000080 44641 10,
.halting 0x2000010000080200000008200200000080 44640 14,
.halting 0x2000010000040200000040200200000080 44627 10,
.halting 0x2000010000040200000020200200000080 44626 12,
.halting 0x2000010000040200000010200200000080 44625 10,
.halting 0x2000010000020200000040200200000080 44611 12,
.halting 0x2000010000020200000020200200000080 44610 12,
.halting 0x2000010000020200000010200200000080 44609 12,
.halting 0x800010000100200000020200200000080 44146 10,
.halting 0x800010000100200000008200200000080 44144 10,
.halting 0x800010000080200000040200200000080 44131 10
]

private def group46 : List Outcome := [
.halting 0x800010000080200000020200200000080 44130 12,
.halting 0x800010000080200000010200200000080 44129 10,
.halting 0x800010000080200000008200200000080 44128 14,
.halting 0x800010000040200000020200200000080 44114 12,
.halting 0x800010000020200000020200200000080 44098 12,
.halting 0x20010010000200000040200200000080 42739 13,
.halting 0x20010010000200000020200200000080 42738 13,
.halting 0x20010010000200000010200200000080 42737 13,
.halting 0x20010010000200000008200200000080 42736 13,
.halting 0x20010008000200000040200200000080 42723 11,
.halting 0x20010008000200000020200200000080 42722 11,
.halting 0x20010008000200000010200200000080 42721 11,
.halting 0x20010008000200000008200200000080 42720 11,
.halting 0x20010002000200000040200200000080 42691 11,
.halting 0x20010002000200000020200200000080 42690 11,
.halting 0x20010002000200000010200200000080 42689 11,
.halting 0x20010002000200000008200200000080 42688 11,
.halting 0x20010000080200000040200200000080 42595 10,
.halting 0x20010000080200000020200200000080 42594 10,
.halting 0x20010000080200000010200200000080 42593 10,
.halting 0x20010000080200000008200200000080 42592 10,
.halting 0x20010000020200000020200200000080 42562 10,
.halting 0x20010000020200000008200200000080 42560 10,
.halting 0x2010010000200040000200200000080 41727 12,
.halting 0x2010010000200002000200200000080 41722 11,
.halting 0x2010010000200000800200200000080 41720 13,
.halting 0x2010010000200000200200200000080 41718 15,
.halting 0x2010008000200040000200200000080 41711 12,
.halting 0x2010008000200002000200200000080 41706 11,
.halting 0x2010008000200000800200200000080 41704 11,
.halting 0x2010002000200040000200200000080 41679 12,
.halting 0x2010002000200002000200200000080 41674 11
]

private def group47 : List Outcome := [
.halting 0x2010002000200000800200200000080 41672 11,
.halting 0x2010000800200040000200200000080 41647 19,
.halting 0x2010000080200040000200200000080 41583 13,
.halting 0x2010000020200040000200200000080 41551 26,
.halting 0x2010000010200040000200200000080 41535 11,
.halting 0x2010000010200002000200200000080 41530 10,
.halting 0x2010000010200000200200200000080 41526 14,
.halting 0x2010000008200040000200200000080 41519 11,
.halting 0x2010000008200002000200200000080 41514 10,
.halting 0x2010000008200000800200200000080 41512 10,
.halting 0x2010000008200000200200200000080 41510 14,
.halting 0x2010000004200040000200200000080 41503 11,
.halting 0x2010000004200002000200200000080 41498 10,
.halting 0x2010000004200000200200200000080 41494 14,
.halting 0x2010000002200040000200200000080 41487 11,
.halting 0x2010000002200002000200200000080 41482 10,
.halting 0x2010000002200000800200200000080 41480 10,
.halting 0x2010000002200000200200200000080 41478 14,
.halting 0x4000001008000200000040200200000080 40931 11,
.halting 0x4000001008000200000020200200000080 40930 11,
.halting 0x4000001008000200000010200200000080 40929 11,
.halting 0x4000001008000200000008200200000080 40928 11,
.halting 0x4000001002000200000040200200000080 40899 10,
.halting 0x4000001002000200000020200200000080 40898 10,
.halting 0x4000001002000200000010200200000080 40897 10,
.halting 0x4000001002000200000008200200000080 40896 10,
.halting 0x4000001000800200000040200200000080 40867 17,
.halting 0x4000001000800200000020200200000080 40866 17,
.halting 0x4000001000800200000010200200000080 40865 17,
.halting 0x4000001000800200000008200200000080 40864 17,
.halting 0x100001008000200000040200200000080 39395 11,
.halting 0x100001008000200000020200200000080 39394 11
]

private def group48 : List Outcome := [
.halting 0x100001008000200000010200200000080 39393 11,
.halting 0x100001008000200000008200200000080 39392 11,
.halting 0x40001008000200000020200200000080 38882 9,
.halting 0x40001008000200000008200200000080 38880 9,
.halting 0x40001000800200000040200200000080 38819 13,
.halting 0x40001000800200000020200200000080 38818 13,
.halting 0x40001000800200000010200200000080 38817 13,
.halting 0x40001000800200000008200200000080 38816 13,
.halting 0x20001008000200000040200200000080 38627 9,
.halting 0x20001008000200000020200200000080 38626 9,
.halting 0x20001008000200000010200200000080 38625 9,
.halting 0x20001008000200000008200200000080 38624 9,
.halting 0x20001002000200000040200200000080 38595 9,
.halting 0x20001002000200000020200200000080 38594 9,
.halting 0x20001002000200000010200200000080 38593 9,
.halting 0x20001002000200000008200200000080 38592 9,
.halting 0x10001008000200000020200200000080 38370 11,
.halting 0x10001000800200000040200200000080 38307 13,
.halting 0x10001000800200000020200200000080 38306 15,
.halting 0x10001000800200000010200200000080 38305 13,
.halting 0x8001008000200000020200200000080 38114 9,
.halting 0x8001008000200000008200200000080 38112 9,
.halting 0x8001002000200000020200200000080 38082 9,
.halting 0x8001002000200000008200200000080 38080 9,
.halting 0x4001010000200020000200200000080 37886 10,
.halting 0x4001010000200002000200200000080 37882 11,
.halting 0x4001010000200000800200200000080 37880 23,
.halting 0x4001010000200000200200200000080 37878 15,
.halting 0x4001000080200020000200200000080 37742 9,
.halting 0x4001000080200002000200200000080 37738 12,
.halting 0x4001000020200020000200200000080 37710 9,
.halting 0x2001010000200040000200200000080 37631 10
]

private def group49 : List Outcome := [
.halting 0x2001010000200020000200200000080 37630 10,
.halting 0x2001010000200008000200200000080 37628 10,
.halting 0x2001010000200002000200200000080 37626 11,
.halting 0x2001010000200000800200200000080 37624 23,
.halting 0x2001010000200000200200200000080 37622 15,
.halting 0x2001000800200040000200200000080 37551 15,
.halting 0x2001000800200000040200200000080 37539 14,
.halting 0x2001000800200000020200200000080 37538 14,
.halting 0x2001000800200000010200200000080 37537 14,
.halting 0x2001000800200000008200200000080 37536 14,
.halting 0x2001000080200040000200200000080 37487 9,
.halting 0x2001000080200020000200200000080 37486 9,
.halting 0x2001000080200008000200200000080 37484 9,
.halting 0x2001000020200040000200200000080 37455 11,
.halting 0x2001000020200020000200200000080 37454 9,
.halting 0x2001000020200008000200200000080 37452 9,
.halting 0x1001010000200020000200200000080 37374 10,
.halting 0x1001010000200002000200200000080 37370 11,
.halting 0x1001010000200000800200200000080 37368 23,
.halting 0x1001010000200000200200200000080 37366 15,
.halting 0x1001000080200020000200200000080 37230 9,
.halting 0x1001000080200002000200200000080 37226 12,
.halting 0x1001000020200020000200200000080 37198 9,
.halting 0x801010000200040000200200000080 37119 10,
.halting 0x801010000200020000200200000080 37118 10,
.halting 0x801010000200008000200200000080 37116 10,
.halting 0x801010000200002000200200000080 37114 11,
.halting 0x801010000200000800200200000080 37112 23,
.halting 0x801010000200000200200200000080 37110 15,
.halting 0x801000080200040000200200000080 36975 9,
.halting 0x801000080200020000200200000080 36974 9,
.halting 0x801000080200008000200200000080 36972 9
]

private def group50 : List Outcome := [
.halting 0x801000020200040000200200000080 36943 11,
.halting 0x801000020200020000200200000080 36942 9,
.halting 0x801000020200008000200200000080 36940 9,
.halting 0x4000000110000200002000200200000080 36858 10,
.halting 0x4000000110000200000200200200000080 36854 16,
.halting 0x4000000108000200002000200200000080 36842 12,
.halting 0x4000000108000200000800200200000080 36840 11,
.halting 0x4000000108000200000200200200000080 36838 18,
.halting 0x4000000104000200002000200200000080 36826 10,
.halting 0x4000000104000200000200200200000080 36822 16,
.halting 0x4000000102000200002000200200000080 36810 10,
.halting 0x4000000102000200000800200200000080 36808 10,
.halting 0x4000000102000200000200200200000080 36806 14,
.halting 0x4000000100800200002000200200000080 36778 16,
.halting 0x4000000100800200000800200200000080 36776 15,
.halting 0x4000000100800200000200200200000080 36774 20,
.halting 0x4000000100080200002000200200000080 36714 20,
.halting 0x4000000100040200002000200200000080 36698 12,
.halting 0x4000000100020200002000200200000080 36682 14,
.halting 0x2000000104000200002000200200000080 36570 10,
.halting 0x2000000104000200000200200200000080 36566 14,
.halting 0x2000000100040200002000200200000080 36442 12,
.halting 0x2000000100020200002000200200000080 36426 14,
.halting 0x1000000108000200000800200200000080 36328 15,
.halting 0x800000104000200002000200200000080 36058 10,
.halting 0x800000104000200000200200200000080 36054 14,
.halting 0x800000100040200002000200200000080 35930 12,
.halting 0x800000100020200002000200200000080 35914 14,
.halting 0x400000110000200020000200200000080 35838 10,
.halting 0x400000110000200000200200200000080 35830 34,
.halting 0x400000100008200020000200200000080 35630 9,
.halting 0x400000100002200020000200200000080 35598 9
]

private def group51 : List Outcome := [
.halting 0x200000100040200020000200200000080 35422 11,
.halting 0x200000100040200008000200200000080 35420 11,
.halting 0x200000100010200020000200200000080 35390 9,
.halting 0x200000100010200008000200200000080 35388 9,
.halting 0x200000100008200020000200200000080 35374 9,
.halting 0x200000100008200008000200200000080 35372 9,
.halting 0x200000100004200020000200200000080 35358 9,
.halting 0x200000100004200008000200200000080 35356 9,
.halting 0x200000100002200020000200200000080 35342 9,
.halting 0x200000100002200008000200200000080 35340 9,
.halting 0x100000110000200020000200200000080 35326 10,
.halting 0x100000108000200020000200200000080 35310 10,
.halting 0x100000108000200002000200200000080 35306 11,
.halting 0x100000108000200000800200200000080 35304 11,
.halting 0x100000102000200020000200200000080 35278 10,
.halting 0x100000102000200002000200200000080 35274 21,
.halting 0x100000102000200000800200200000080 35272 15,
.halting 0x80000110000200020000200200000080 35070 10,
.halting 0x80000110000200008000200200000080 35068 10,
.halting 0x80000110000200002000200200000080 35066 11,
.halting 0x80000110000200000200200200000080 35062 15,
.halting 0x80000100008200020000200200000080 34862 9,
.halting 0x80000100008200008000200200000080 34860 9,
.halting 0x80000100002200020000200200000080 34830 9,
.halting 0x80000100002200008000200200000080 34828 9,
.halting 0x20000110000200008000200200000080 34556 13,
.halting 0x20000100040200020000200200000080 34398 14,
.halting 0x20000100040200008000200200000080 34396 22,
.halting 0x20000100010200020000200200000080 34366 12,
.halting 0x20000100008200020000200200000080 34350 12,
.halting 0x20000100008200008000200200000080 34348 12,
.halting 0x20000100004200020000200200000080 34334 12
]

private def group52 : List Outcome := [
.halting 0x20000100002200020000200200000080 34318 12,
.halting 0x20000100002200008000200200000080 34316 12,
.halting 0x10000110000200000200200200000080 34294 31,
.halting 0x4000110000200000200200200000080 33782 13,
.halting 0x4000108000200002000200200000080 33770 9,
.halting 0x4000108000200000800200200000080 33768 9,
.halting 0x4000108000200000200200200000080 33766 13,
.halting 0x4000104000200000200200200000080 33750 13,
.halting 0x4000100800200002000200200000080 33706 12,
.halting 0x4000100800200000800200200000080 33704 12,
.halting 0x4000100800200000200200200000080 33702 15,
.halting 0x4000100080200002000200200000080 33642 15,
.halting 0x2000110000200002000200200000080 33530 9,
.halting 0x2000110000200000200200200000080 33526 13,
.halting 0x2000108000200002000200200000080 33514 9,
.halting 0x2000108000200000800200200000080 33512 9,
.halting 0x2000102000200002000200200000080 33482 9,
.halting 0x2000102000200000800200200000080 33480 9,
.halting 0x1000110000200000200200200000080 33270 13,
.halting 0x1000108000200002000200200000080 33258 9,
.halting 0x1000108000200000800200200000080 33256 9,
.halting 0x1000108000200000200200200000080 33254 13,
.halting 0x1000104000200000200200200000080 33238 13,
.halting 0x1000102000200002000200200000080 33226 13,
.halting 0x1000100800200002000200200000080 33194 12,
.halting 0x1000100800200000800200200000080 33192 12,
.halting 0x1000100800200000200200200000080 33190 15,
.halting 0x1000100080200002000200200000080 33130 15,
.halting 0x800110000200002000200200000080 33018 9,
.halting 0x800110000200000200200200000080 33014 13,
.halting 0x800108000200002000200200000080 33002 9,
.halting 0x800108000200000800200200000080 33000 9
]

private def group53 : List Outcome := [
.halting 0x800108000200000200200200000080 32998 17,
.halting 0x800102000200002000200200000080 32970 9,
.halting 0x800102000200000800200200000080 32968 9,
.halting 0x800102000200000200200200000080 32966 21,
.halting 0x200040000100800000020200200000080 31346 8,
.halting 0x200040000100800000008200200000080 31344 8,
.halting 0x200040000080800000040200200000080 31331 8,
.halting 0x200040000080800000020200200000080 31330 10,
.halting 0x200040000080800000010200200000080 31329 8,
.halting 0x200040000080800000008200200000080 31328 12,
.halting 0x200040000040800000020200200000080 31314 10,
.halting 0x200040000020800000020200200000080 31298 10,
.halting 0x200040000020800000008200200000080 31296 14,
.halting 0x80040000080800000040200200000080 30819 8,
.halting 0x80040000080800000020200200000080 30818 10,
.halting 0x80040000080800000010200200000080 30817 8,
.halting 0x80040000080800000008200200000080 30816 12,
.halting 0x80040000020800000020200200000080 30786 10,
.halting 0x20040000010800020000200200000080 30270 10,
.halting 0x20040000010800002000200200000080 30266 8,
.halting 0x20040000010800000200200200000080 30262 10,
.halting 0x20040000008800020000200200000080 30254 10,
.halting 0x20040000008800010000200200000080 30253 10,
.halting 0x20040000008800008000200200000080 30252 10,
.halting 0x20040000008800004000200200000080 30251 8,
.halting 0x20040000008800001000200200000080 30249 15,
.halting 0x20040000008800000200200200000080 30246 10,
.halting 0x20040000004800020000200200000080 30238 10,
.halting 0x20040000004800002000200200000080 30234 8,
.halting 0x20040000004800000200200200000080 30230 10,
.halting 0x20040000002800020000200200000080 30222 10,
.halting 0x20040000002800010000200200000080 30221 10
]

private def group54 : List Outcome := [
.halting 0x20040000002800008000200200000080 30220 10,
.halting 0x20040000002800004000200200000080 30219 8,
.halting 0x20040000002800002000200200000080 30218 11,
.halting 0x20040000002800000800200200000080 30216 14,
.halting 0x20040000002800000200200200000080 30214 10,
.halting 0x8040000010800002000200200000080 29754 8,
.halting 0x8040000010800000200200200000080 29750 10,
.halting 0x8040000008800000200200200000080 29734 10,
.halting 0x8040000004800002000200200000080 29722 8,
.halting 0x8040000004800000200200200000080 29718 10,
.halting 0x8040000002800002000200200000080 29706 11,
.halting 0x8040000002800000200200200000080 29702 10,
.halting 0x40004008000800000020200200000080 26594 8,
.halting 0x40004008000800000008200200000080 26592 8,
.halting 0x40004000800800000040200200000080 26531 11,
.halting 0x40004000800800000020200200000080 26530 11,
.halting 0x40004000800800000010200200000080 26529 11,
.halting 0x40004000800800000008200200000080 26528 11,
.halting 0x20004008000800000040200200000080 26339 8,
.halting 0x20004008000800000020200200000080 26338 10,
.halting 0x20004008000800000010200200000080 26337 8,
.halting 0x20004002000800000040200200000080 26307 8,
.halting 0x20004002000800000020200200000080 26306 10,
.halting 0x20004002000800000010200200000080 26305 8,
.halting 0x20004000800800000040200200000080 26275 11,
.halting 0x20004000800800000020200200000080 26274 13,
.halting 0x20004000800800000010200200000080 26273 11,
.halting 0x10004008000800000020200200000080 26082 10,
.halting 0x10004000800800000040200200000080 26019 11,
.halting 0x10004000800800000020200200000080 26018 13,
.halting 0x10004000800800000010200200000080 26017 11,
.halting 0x8004008000800000020200200000080 25826 10
]

private def group55 : List Outcome := [
.halting 0x8004008000800000008200200000080 25824 13,
.halting 0x8004002000800000020200200000080 25794 10,
.halting 0x8004000800800000040200200000080 25763 13,
.halting 0x8004000800800000020200200000080 25762 13,
.halting 0x8004000800800000010200200000080 25761 13,
.halting 0x8004000800800000008200200000080 25760 16,
.halting 0x4004000080800020000200200000080 25454 8,
.halting 0x4004000080800002000200200000080 25450 13,
.halting 0x4004000020800020000200200000080 25422 8,
.halting 0x2004000080800040000200200000080 25199 8,
.halting 0x2004000080800002000200200000080 25194 13,
.halting 0x2004000080800000080200200000080 25188 16,
.halting 0x2004000020800002000200200000080 25162 11,
.halting 0x1004000080800020000200200000080 24942 8,
.halting 0x1004000080800002000200200000080 24938 13,
.halting 0x1004000020800020000200200000080 24910 8,
.halting 0x804000080800040000200200000080 24687 8,
.halting 0x804000080800008000200200000080 24684 12,
.halting 0x804000080800002000200200000080 24682 13,
.halting 0x804000080800000080200200000080 24676 16,
.halting 0x804000020800002000200200000080 24650 11,
.halting 0x400000400008800020000200200000080 23342 8,
.halting 0x400000400002800020000200200000080 23310 8,
.halting 0x200000400010800020000200200000080 23102 8,
.halting 0x200000400010800008000200200000080 23100 8,
.halting 0x200000400004800020000200200000080 23070 8,
.halting 0x200000400004800008000200200000080 23068 8,
.halting 0x200000400002800020000200200000080 23054 11,
.halting 0x200000400002800008000200200000080 23052 11,
.halting 0x80000400008800020000200200000080 22574 19,
.halting 0x80000400002800020000200200000080 22542 13,
.halting 0x20000400010800020000200200000080 22078 16
]

private def group56 : List Outcome := [
.halting 0x20000400008800020000200200000080 22062 16,
.halting 0x20000400008800008000200200000080 22060 16,
.halting 0x20000400004800020000200200000080 22046 16,
.halting 0x20000400002800020000200200000080 22030 16,
.halting 0x20000400002800008000200200000080 22028 16,
.halting 0x10000400008800020000200200000080 21806 16,
.halting 0x10000400002800020000200200000080 21774 16,
.halting 0x4000410000800000200200200000080 21494 11,
.halting 0x4000408000800002000200200000080 21482 8,
.halting 0x4000408000800000800200200000080 21480 8,
.halting 0x4000408000800000200200200000080 21478 11,
.halting 0x4000404000800000200200200000080 21462 11,
.halting 0x4000400800800002000200200000080 21418 10,
.halting 0x4000400800800000800200200000080 21416 10,
.halting 0x4000400800800000200200200000080 21414 13,
.halting 0x4000400080800002000200200000080 21354 10,
.halting 0x2000410000800002000200200000080 21242 8,
.halting 0x2000410000800000200200200000080 21238 11,
.halting 0x2000408000800002000200200000080 21226 15,
.halting 0x2000408000800000800200200000080 21224 15,
.halting 0x2000400800800002000200200000080 21162 10,
.halting 0x2000400800800000800200200000080 21160 10,
.halting 0x2000400800800000200200200000080 21158 13,
.halting 0x2000400400800002000200200000080 21146 13,
.halting 0x2000400200800002000200200000080 21130 13,
.halting 0x2000400080800002000200200000080 21098 10,
.halting 0x2000400040800002000200200000080 21082 10,
.halting 0x2000400020800002000200200000080 21066 10,
.halting 0x1000410000800000200200200000080 20982 11,
.halting 0x1000408000800002000200200000080 20970 8,
.halting 0x1000408000800000800200200000080 20968 8,
.halting 0x1000408000800000200200200000080 20966 11
]

private def group57 : List Outcome := [
.halting 0x1000404000800000200200200000080 20950 11,
.halting 0x1000400800800002000200200000080 20906 10,
.halting 0x1000400800800000800200200000080 20904 10,
.halting 0x1000400800800000200200200000080 20902 13,
.halting 0x1000400080800002000200200000080 20842 10,
.halting 0x800410000800002000200200000080 20730 8,
.halting 0x800410000800000200200200000080 20726 11,
.halting 0x800408000800002000200200000080 20714 12,
.halting 0x800408000800000800200200000080 20712 12,
.halting 0x800408000800000200200200000080 20710 15,
.halting 0x800402000800002000200200000080 20682 12,
.halting 0x800402000800000200200200000080 20678 15,
.halting 0x800400800800002000200200000080 20650 10,
.halting 0x800400800800000800200200000080 20648 10,
.halting 0x800400800800000200200200000080 20646 13,
.halting 0x800400400800002000200200000080 20634 13,
.halting 0x800400200800002000200200000080 20618 13,
.halting 0x800400080800002000200200000080 20586 10,
.halting 0x800400040800002000200200000080 20570 10,
.halting 0x800400020800002000200200000080 20554 10,
.halting 0x200040000100200000020200200000080 14962 9,
.halting 0x200040000100200000008200200000080 14960 9,
.halting 0x200040000080200000040200200000080 14947 11,
.halting 0x200040000080200000020200200000080 14946 13,
.halting 0x200040000080200000010200200000080 14945 11,
.halting 0x200040000080200000008200200000080 14944 15,
.halting 0x200040000040200000020200200000080 14930 11,
.halting 0x200040000008200040000200200000080 14895 12,
.halting 0x200040000008200004000200200000080 14891 11,
.halting 0x200040000008200000400200200000080 14887 17,
.halting 0x200040000008200000200200200000080 14886 13,
.halting 0x200040000008200000040200200000080 14883 10
]

private def group58 : List Outcome := [
.halting 0x200040000008200000020200200000080 14882 10,
.halting 0x200040000008200000010200200000080 14881 10,
.halting 0x200040000008200000008200200000080 14880 10,
.halting 0x80040000080200000040200200000080 14435 11,
.halting 0x80040000080200000020200200000080 14434 13,
.halting 0x80040000080200000010200200000080 14433 11,
.halting 0x80040000080200000008200200000080 14432 15,
.halting 0x80040000008200000400200200000080 14375 16,
.halting 0x80040000008200000200200200000080 14374 13,
.halting 0x80040000008200000040200200000080 14371 17,
.halting 0x80040000008200000020200200000080 14370 10,
.halting 0x80040000008200000008200200000080 14368 10,
.halting 0x20040010000200000008200200000080 14064 14,
.halting 0x20040001000200000008200200000080 14000 16,
.halting 0x20040000100200000008200200000080 13936 17,
.halting 0x20040000080200000008200200000080 13920 12,
.halting 0x20040000020200000008200200000080 13888 12,
.halting 0x20040000010200002000200200000080 13882 12,
.halting 0x20040000010200000200200200000080 13878 10,
.halting 0x20040000010200000008200200000080 13872 18,
.halting 0x20040000008200010000200200000080 13869 11,
.halting 0x20040000008200004000200200000080 13867 9,
.halting 0x20040000008200002000200200000080 13866 12,
.halting 0x20040000008200001000200200000080 13865 18,
.halting 0x20040000008200000200200200000080 13862 10,
.halting 0x20040000008200000100200200000080 13861 16,
.halting 0x20040000008200000080200200000080 13860 13,
.halting 0x20040000008200000008200200000080 13856 11,
.halting 0x20040000004200002000200200000080 13850 12,
.halting 0x20040000004200000200200200000080 13846 10,
.halting 0x20040000002200010000200200000080 13837 11,
.halting 0x20040000002200004000200200000080 13835 9
]

private def group59 : List Outcome := [
.halting 0x20040000002200002000200200000080 13834 12,
.halting 0x20040000002200000200200200000080 13830 10,
.halting 0x20040000002200000100200200000080 13829 16,
.halting 0x20040000002200000080200200000080 13828 13,
.halting 0x20040000002200000008200200000080 13824 11,
.halting 0x8040000010200000200200200000080 13366 21,
.halting 0x8040000008200000200200200000080 13350 10,
.halting 0x8040000002200000200200200000080 13318 10
]

def rows : List (List Outcome) := [
  group0,group1,group2,group3,group4,group5,group6,group7,
  group8,group9,group10,group11,group12,group13,group14,group15,
  group16,group17,group18,group19,group20,group21,group22,group23,
  group24,group25,group26,group27,group28,group29,group30,group31,
  group32,group33,group34,group35,group36,group37,group38,group39,
  group40,group41,group42,group43,group44,group45,group46,group47,
  group48,group49,group50,group51,group52,group53,group54,group55,
  group56,group57,group58,group59
]

private def bytePage0 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 15 then (bif Nat.ble h 7 then (bif Nat.ble h 3 then (bif Nat.ble h 1 then (bif Nat.ble h 0 then [1] else [1]) else (bif Nat.ble h 2 then [1] else [1])) else (bif Nat.ble h 5 then (bif Nat.ble h 4 then [1] else [1]) else (bif Nat.ble h 6 then [1] else [1]))) else (bif Nat.ble h 11 then (bif Nat.ble h 9 then (bif Nat.ble h 8 then [1] else [1]) else (bif Nat.ble h 10 then [1] else [1])) else (bif Nat.ble h 13 then (bif Nat.ble h 12 then [1] else [1]) else (bif Nat.ble h 14 then [1] else [1])))) else (bif Nat.ble h 23 then (bif Nat.ble h 19 then (bif Nat.ble h 17 then (bif Nat.ble h 16 then [7,6] else [2,6]) else (bif Nat.ble h 18 then [7,6] else [2,6])) else (bif Nat.ble h 21 then (bif Nat.ble h 20 then [2,6] else [2,6]) else (bif Nat.ble h 22 then [7,6] else [2,6]))) else (bif Nat.ble h 27 then (bif Nat.ble h 25 then (bif Nat.ble h 24 then [7,6] else [2,6]) else (bif Nat.ble h 26 then [7,6] else [2,6])) else (bif Nat.ble h 29 then (bif Nat.ble h 28 then [2,6] else [2,6]) else (bif Nat.ble h 30 then [7,6] else [2,6])))))

private def bytePage1 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 47 then (bif Nat.ble h 39 then (bif Nat.ble h 35 then (bif Nat.ble h 33 then (bif Nat.ble h 32 then [3,8] else [3,8]) else (bif Nat.ble h 34 then [3,8] else [3,8])) else (bif Nat.ble h 37 then (bif Nat.ble h 36 then [3,8] else [3,8]) else (bif Nat.ble h 38 then [3,8] else [3,8]))) else (bif Nat.ble h 43 then (bif Nat.ble h 41 then (bif Nat.ble h 40 then [3,8] else [3,8]) else (bif Nat.ble h 42 then [3,8] else [3,8])) else (bif Nat.ble h 45 then (bif Nat.ble h 44 then [3,8] else [3,8]) else (bif Nat.ble h 46 then [3,8] else [3,8])))) else (bif Nat.ble h 55 then (bif Nat.ble h 51 then (bif Nat.ble h 49 then (bif Nat.ble h 48 then [715] else [9]) else (bif Nat.ble h 50 then [714] else [9])) else (bif Nat.ble h 53 then (bif Nat.ble h 52 then [2,0,862,89,218,32,325,91,1895,1894,1893,697] else [9]) else (bif Nat.ble h 54 then [0,42,861,860,859,141,324,323,322,217,1892,1891,1890,1889,1888,1887,1886,1885,1884,1883,1882,1881,1880,1879,1878,1877,1876,1875,1874,1873,1872,1871,1870,1869,1868,696,695,694,693,692,691,690] else [9]))) else (bif Nat.ble h 59 then (bif Nat.ble h 57 then (bif Nat.ble h 56 then [0,27,4,88,686,321,320,91,1867,1866,1865,1864,1863,1862,1861,1860,1859,689,688,687,685,684,683,216] else [9]) else (bif Nat.ble h 58 then [0,4,802,801,800,57,678,319,1858,1857,1856,1855,1854,1853,1852,1851,1850,1849,1848,1847,1846,1845,1844,682,681,680,679,677,676,215] else [9])) else (bif Nat.ble h 61 then (bif Nat.ble h 60 then [9] else [9]) else (bif Nat.ble h 62 then [0,10,4] else [9])))))

private def bytePage2 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 79 then (bif Nat.ble h 71 then (bif Nat.ble h 67 then (bif Nat.ble h 65 then (bif Nat.ble h 64 then [703] else [703]) else (bif Nat.ble h 66 then [703] else [703])) else (bif Nat.ble h 69 then (bif Nat.ble h 68 then [703] else [703]) else (bif Nat.ble h 70 then [703] else [703]))) else (bif Nat.ble h 75 then (bif Nat.ble h 73 then (bif Nat.ble h 72 then [703] else [703]) else (bif Nat.ble h 74 then [703] else [703])) else (bif Nat.ble h 77 then (bif Nat.ble h 76 then [703] else [703]) else (bif Nat.ble h 78 then [703] else [703])))) else (bif Nat.ble h 87 then (bif Nat.ble h 83 then (bif Nat.ble h 81 then (bif Nat.ble h 80 then [7,858,857,732,731,25,19,140,1843,1842,1841,1840,1839,1838,1837,1836,1835,1834,1833,1832,1831,1830,1829,920,919,918,917,916,915,914,913,912,911,675,674,673,318,139,122] else [2,856,732,731,25,57,19,140,1828,1827,1826,1825,1824,1823,1822,1821,1820,920,919,918,917,916,915,914,913,912,911,672,122,91]) else (bif Nat.ble h 82 then [7,855,854,732,731,25,19,140,1819,1818,1817,1816,1815,1814,1813,1812,1811,1810,1809,1808,920,919,918,917,916,915,914,913,912,911,671,670,669,668,318,317,214,139,122] else [2,853,732,731,25,57,19,140,1807,1806,1805,1804,1803,1802,1801,1800,1799,920,919,918,917,916,915,914,913,912,911,667,122,91])) else (bif Nat.ble h 85 then (bif Nat.ble h 84 then [2,0,732,731,32,91,920,919,918,917,916,915,914,913,912,911] else [2,0,732,731,90,25,1798,1797,920,919,918,917,916,915,914,913,912,911]) else (bif Nat.ble h 86 then [7,0,732,731,42,1796,1795,1794,1793,1792,1791,920,919,918,917,916,915,914,913,912,911] else [2,0,732,731,316,90,25,920,919,918,917,916,915,914,913,912,911]))) else (bif Nat.ble h 91 then (bif Nat.ble h 89 then (bif Nat.ble h 88 then [7,0,732,731,91,90,1790,1789,920,919,918,917,916,915,914,913,912,911,666,665] else [2,0,732,731,90,25,920,919,918,917,916,915,914,913,912,911,664,663]) else (bif Nat.ble h 90 then [7,0,732,731,25,1788,1787,1786,1785,1784,1783,920,919,918,917,916,915,914,913,912,911,662,661] else [2,0,732,731,90,25,1782,1781,920,919,918,917,916,915,914,913,912,911])) else (bif Nat.ble h 93 then (bif Nat.ble h 92 then [2,0,732,731,32,25,920,919,918,917,916,915,914,913,912,911] else [2,0,732,731,32,25,920,919,918,917,916,915,914,913,912,911]) else (bif Nat.ble h 94 then [7,0,732,731,32,25,920,919,918,917,916,915,914,913,912,911] else [2,0,732,731,32,25,920,919,918,917,916,915,914,913,912,911])))))

private def bytePage3 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 111 then (bif Nat.ble h 103 then (bif Nat.ble h 99 then (bif Nat.ble h 97 then (bif Nat.ble h 96 then [3,799,798,797,723,722,25,19,1780,1779,1778,1777,1776,910,909,908,907,906,905,660,659,658,657,213,123] else [3,796,795,723,722,27,25,42,1775,1774,1773,910,909,908,907,906,905,213,123,91,57]) else (bif Nat.ble h 98 then [3,794,793,792,723,722,25,19,1772,1771,1770,1769,910,909,908,907,906,905,656,655,654,653,239,213,123] else [3,791,790,723,722,27,25,42,1768,1767,1766,910,909,908,907,906,905,213,123,91,57])) else (bif Nat.ble h 101 then (bif Nat.ble h 100 then [3,0,723,722,91,90,1765,1764,1763,1762,1761,1760,1759,910,909,908,907,906,905,652] else [3,0,723,722,27,90,25,1758,1757,1756,1755,910,909,908,907,906,905,651,650]) else (bif Nat.ble h 102 then [3,0,723,722,25,1754,1753,1752,1751,1750,1749,1748,1747,1746,910,909,908,907,906,905,649,648,647] else [3,0,723,722,27,90,25,1745,1744,1743,1742,1741,1740,910,909,908,907,906,905]))) else (bif Nat.ble h 107 then (bif Nat.ble h 105 then (bif Nat.ble h 104 then [3,0,723,722,4,91,910,909,908,907,906,905] else [3,0,723,722,4,25,910,909,908,907,906,905]) else (bif Nat.ble h 106 then [3,0,723,722,4,57,910,909,908,907,906,905] else [3,0,723,722,4,25,910,909,908,907,906,905])) else (bif Nat.ble h 109 then (bif Nat.ble h 108 then [3,0,723,722,4,25,910,909,908,907,906,905] else [3,0,723,722,4,25,910,909,908,907,906,905]) else (bif Nat.ble h 110 then [3,0,723,722,4,25,910,909,908,907,906,905] else [3,0,723,722,4,25,910,909,908,907,906,905])))) else (bif Nat.ble h 119 then (bif Nat.ble h 115 then (bif Nat.ble h 113 then (bif Nat.ble h 112 then [713] else [9]) else (bif Nat.ble h 114 then [712] else [9])) else (bif Nat.ble h 117 then (bif Nat.ble h 116 then [2,0,852,851,32,91,1739,1738,1737,1736,1735,1734,1733,646,645,644] else [9]) else (bif Nat.ble h 118 then [0,42,850,849,848,847,315,314,313,312,1732,1731,1730,1729,1728,1727,1726,1725,1724,1723,1722,1721,1720,1719,1718,1717,1716,1715,1714,643,311,310] else [9]))) else (bif Nat.ble h 123 then (bif Nat.ble h 121 then (bif Nat.ble h 120 then [0,27,4,789,788,91,1713,1712,1711,1710,1709,642] else [9]) else (bif Nat.ble h 122 then [0,4,787,786,785,784,57,1708,1707,1706,1705,1704,1703,1702,1701,1700,641] else [9])) else (bif Nat.ble h 125 then (bif Nat.ble h 124 then [9] else [9]) else (bif Nat.ble h 126 then [0,10,4] else [9])))))

private def bytePage4 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 143 then (bif Nat.ble h 135 then (bif Nat.ble h 131 then (bif Nat.ble h 129 then (bif Nat.ble h 128 then [5,11,846,845,730,729,728,16,26,23,22,30,1699,1698,1697,1696,1695,1694,1693,1692,904,903,902,901,900,899,898,897,896,895,894,93,87,59] else [11,844,730,729,728,51,26,23,22,16,30,65,59,110,93,1691,1690,1689,1688,1687,1686,1685,1684,1683,1682,904,903,902,901,900,899,898,897,896,895,894,640,639,638,637,636,309,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,87]) else (bif Nat.ble h 130 then [5,11,843,842,730,729,728,16,23,22,30,238,308,212,1681,1680,1679,1678,1677,1676,904,903,902,901,900,899,898,897,896,895,894,127,87,59] else [11,841,730,729,728,86,26,23,22,16,30,65,59,110,93,1675,1674,1673,1672,1671,1670,1669,1668,1667,904,903,902,901,900,899,898,897,896,895,894,635,634,633,632,631,630,629,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,87])) else (bif Nat.ble h 133 then (bif Nat.ble h 132 then [5,11,39,730,729,728,16,23,22,104,30,145,144,307,306,105,904,903,902,901,900,899,898,897,896,895,894,628,627,626,625,624,623,622,621,87,59] else [5,11,840,730,729,728,85,16,105,30,26,23,22,1666,904,903,902,901,900,899,898,897,896,895,894,620,619,618,617,616,93,87,59]) else (bif Nat.ble h 134 then [5,11,39,730,729,728,16,26,23,22,104,30,1665,1664,1663,1662,1661,1660,1659,1658,1657,904,903,902,901,900,899,898,897,896,895,894,615,614,613,612,611,610,609,93,87,59] else [5,11,730,729,728,51,16,105,138,40,30,26,23,22,137,124,904,903,902,901,900,899,898,897,896,895,894,608,607,606,605,604,305,93,87,59]))) else (bif Nat.ble h 139 then (bif Nat.ble h 137 then (bif Nat.ble h 136 then [5,11,39,730,729,728,16,40,23,22,30,143,304,303,1656,1655,1654,1653,1652,1651,1650,1649,904,903,902,901,900,899,898,897,896,895,894,603,602,601,600,127,87,59] else [5,11,730,729,728,16,40,121,26,23,22,30,302,212,1648,1647,1646,1645,1644,1643,1642,904,903,902,901,900,899,898,897,896,895,894,599,598,597,596,595,594,593,592,591,127,87,59]) else (bif Nat.ble h 138 then [5,11,39,730,729,728,16,40,23,22,30,92,300,136,1641,1640,1639,1638,1637,1636,1635,1634,1633,1632,904,903,902,901,900,899,898,897,896,895,894,590,589,127,87,59] else [5,11,730,729,728,51,16,105,40,30,26,23,22,210,124,1631,1630,1629,1628,904,903,902,901,900,899,898,897,896,895,894,588,587,586,585,584,309,93,87,59])) else (bif Nat.ble h 141 then (bif Nat.ble h 140 then [11,730,729,728,84,83,26,23,22,16,30,237,93,59,299,110,65,1627,1626,1625,1624,904,903,902,901,900,899,898,897,896,895,894,583,582,581,580,579,578,577,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,87] else [5,11,730,729,728,16,124,23,40,30,238,22,137,236,235,308,298,297,105,1623,904,903,902,901,900,899,898,897,896,895,894,576,575,574,573,572,571,570,127,87,59]) else (bif Nat.ble h 142 then [11,730,729,728,82,81,26,23,22,16,30,234,93,59,296,110,65,1622,1621,1620,1619,904,903,902,901,900,899,898,897,896,895,894,569,568,567,566,565,564,305,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,87] else [11,839,838,730,729,728,26,23,22,16,30,65,59,110,93,1618,1617,1616,1615,1614,1613,1612,1611,1610,1609,1608,1607,1606,1605,1604,1603,904,903,902,901,900,899,898,897,896,895,894,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,87])))) else (bif Nat.ble h 151 then (bif Nat.ble h 147 then (bif Nat.ble h 145 then (bif Nat.ble h 144 then [5,13,783,782,721,720,18,15,131,130,129,128,36,1602,1601,1600,1599,1598,1597,1596,1595,1594,1593,1592,1591,893,892,891,890,889,888,887,886,885,884,563,562,80,79] else [29,13,781,780,721,720,19,15,95,18,46,45,36,47,78,103,1590,1589,1588,1587,1586,1585,1584,893,892,891,890,889,888,887,886,885,884,561,560,559,558,557,556,295,294,293,292,291,290,123,109,80,79]) else (bif Nat.ble h 146 then [5,13,779,778,721,720,18,15,47,46,45,36,289,1583,1582,1581,1580,1579,1578,1577,1576,1575,1574,1573,1572,1571,1570,1569,1568,1567,893,892,891,890,889,888,887,886,885,884,555,233,80,79] else [29,13,777,776,721,720,19,15,108,18,46,45,36,47,78,103,1566,1565,1564,1563,1562,1561,1560,893,892,891,890,889,888,887,886,885,884,554,553,552,551,550,549,295,294,293,292,291,290,123,109,80,79])) else (bif Nat.ble h 149 then (bif Nat.ble h 148 then [0,13,721,720,18,15,222,221,220,219,36,1559,1558,1557,1556,893,892,891,890,889,888,887,886,885,884,548,547,546,545,80,79] else [0,13,721,720,18,15,47,46,45,36,232,1555,1554,1553,1552,893,892,891,890,889,888,887,886,885,884,701,700,699,544,543,80,79]) else (bif Nat.ble h 150 then [0,28,721,720,13,18,15,36,1551,1550,1549,1548,1547,1546,1545,1544,893,892,891,890,889,888,887,886,885,884,80,79] else [0,13,721,720,18,15,95,47,46,45,36,1543,1542,1541,1540,1539,1538,893,892,891,890,889,888,887,886,885,884,542,541,80,79]))) else (bif Nat.ble h 155 then (bif Nat.ble h 153 then (bif Nat.ble h 152 then [0,28,721,720,13,18,15,209,208,36,893,892,891,890,889,888,887,886,885,884,80,79] else [0,28,721,720,13,18,15,207,36,1537,1536,1535,1534,893,892,891,890,889,888,887,886,885,884,80,79]) else (bif Nat.ble h 154 then [0,28,721,720,13,18,120,15,36,893,892,891,890,889,888,887,886,885,884,80,79] else [0,28,721,720,13,18,15,119,118,36,893,892,891,890,889,888,887,886,885,884,80,79])) else (bif Nat.ble h 157 then (bif Nat.ble h 156 then [0,13,721,720,18,15,206,205,204,47,46,45,36,893,892,891,890,889,888,887,886,885,884,80,79] else [0,28,721,720,13,18,15,119,118,36,893,892,891,890,889,888,887,886,885,884,80,79]) else (bif Nat.ble h 158 then [0,13,721,720,18,15,203,202,201,47,46,45,36,893,892,891,890,889,888,887,886,885,884,80,79] else [0,13,721,720,18,15,47,46,45,36,1533,1532,1531,1530,1529,1528,1527,1526,1525,1524,1523,1522,893,892,891,890,889,888,887,886,885,884,80,79])))))

private def bytePage5 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 175 then (bif Nat.ble h 167 then (bif Nat.ble h 163 then (bif Nat.ble h 161 then (bif Nat.ble h 160 then [14,5,61] else [12,41,21]) else (bif Nat.ble h 162 then [5,60,837,836,835,834,77,126,125,133,211,92,301,288,287,136,1521,1520,1519,1518,1517,1516,1515,1514,1513,1512,1511,1510,1509,1508,1507,1506,1505,1504,1503,1502,1501,1500,1499,1498,1497,1496,1495,538,537,536,535,534,533,127] else [14,21,41])) else (bif Nat.ble h 165 then (bif Nat.ble h 164 then [33,0,111,102,327,326,17] else [37,0,101,41,21,197]) else (bif Nat.ble h 166 then [0,64,28,775,774,75,231,1494,1493,1492,1491,1490,1489,1488,1487,1486,1485,1484,1483,1482,1481,1480,1479,1478,1477,698,532,531] else [12,0,41,21]))) else (bif Nat.ble h 171 then (bif Nat.ble h 169 then (bif Nat.ble h 168 then [0,35,4] else [0,38,4,286,58]) else (bif Nat.ble h 170 then [0,24,4] else [12,0,4])) else (bif Nat.ble h 173 then (bif Nat.ble h 172 then [0,4,773,772,771,770,17,76,1476,1475,1474,1473,1472,1471,1470,1469,540,530] else [0,24,4]) else (bif Nat.ble h 174 then [0,4,769,768,767,766,1468,1467,1466,1465,1464,1463,1462,1461,1460,1459,1458,1457,1456,1455,539,529] else [0,4,765,764,763,17,285,76,1454,1453,1452,1451,1450,1449,1448,1447,1446,1445,1444,1443,1442,1441,1440,1439,1438,1437,528,527,526,525,524,284])))) else (bif Nat.ble h 183 then (bif Nat.ble h 179 then (bif Nat.ble h 177 then (bif Nat.ble h 176 then [711] else [710]) else (bif Nat.ble h 178 then [709] else [708])) else (bif Nat.ble h 181 then (bif Nat.ble h 180 then [0,32,833,832,831,830,196,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1423,1422,1421] else [0,829,828,827,56,55,195,194,142,117,74,283,282,100,1420,1419,1418,1417,1416,1415,1414,1413,1412,1411,523,522,521,520,519,518,517,516,515,281,280,279]) else (bif Nat.ble h 182 then [0,826,825,824,116,193,192,191,217,1410,1409,1408,1407,1406,1405,1404,1403,1402,1401,1400,1399,1398,1397,1396,1395,1394,1393,1392,1391,1390,1389,1388,1387,1386,1385,1384,1383,1382,1381,1380,1379,1378,1377,1376,1375,1374,514,513,512,511,510] else [0,823,822,821,820,56,55,190,74,278,100,1373,1372,1371,1370,1369,1368,1367,1366,1365,1364,1363,1362,1361,1360,509,508,507,506,505,504]))) else (bif Nat.ble h 187 then (bif Nat.ble h 185 then (bif Nat.ble h 184 then [0,4,73,188,115,114,498,189,100,1359,1358,1357,1356,1355,1354,1353,1352,1351,1350,1349,1348,1347,1346,1345,1344,1343,1342,1341,1340,1339,1338,1337,1336,1335,1334,503,502,501,500,499,497,496,495,494,493,492,491,490,489,488,487,486,485,281,216] else [0,4,762,761,760,186,277,1333,1332,1331,1330,1329,1328,1327,1326,1325,1324,1323,1322,1321,1320,1319,484,483,482,481,480,479,478,477,280,187]) else (bif Nat.ble h 186 then [0,4,759,758,757,185,473,1318,1317,1316,1315,1314,1313,1312,1311,1310,1309,1308,1307,1306,1305,1304,1303,1302,1301,1300,1299,476,475,474,472,279,215] else [0,4,756,755,754,753,276,1298,1297,1296,1295,1294,1293,1292,1291,1290,471,470,469,468,142])) else (bif Nat.ble h 189 then (bif Nat.ble h 188 then [0,20,4] else [0,10,4]) else (bif Nat.ble h 190 then [0,20,4] else [0,10,4])))))

private def bytePage6 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 207 then (bif Nat.ble h 199 then (bif Nat.ble h 195 then (bif Nat.ble h 193 then (bif Nat.ble h 192 then [702] else [702]) else (bif Nat.ble h 194 then [702] else [702])) else (bif Nat.ble h 197 then (bif Nat.ble h 196 then [702] else [702]) else (bif Nat.ble h 198 then [702] else [702]))) else (bif Nat.ble h 203 then (bif Nat.ble h 201 then (bif Nat.ble h 200 then [702] else [702]) else (bif Nat.ble h 202 then [702] else [702])) else (bif Nat.ble h 205 then (bif Nat.ble h 204 then [702] else [702]) else (bif Nat.ble h 206 then [702] else [702])))) else (bif Nat.ble h 215 then (bif Nat.ble h 211 then (bif Nat.ble h 209 then (bif Nat.ble h 208 then [19,15,819,818,817,727,726,725,724,31,66,44,43,109,103,1289,1288,1287,1286,1285,1284,1283,1282,1281,1280,1279,1278,1277,1276,1275,1274,1273,1272,1271,1270,1269,1268,883,882,881,880,879,878,877,876,875,874,873,872,467,466,465,464,463,462,275,184,183,139,123,122,99,72,71,70] else [29,816,727,726,725,724,31,19,15,96,44,43,107,98,274,109,103,78,1267,1266,1265,1264,1263,1262,1261,1260,1259,1258,1257,1256,1255,1254,1253,1252,1251,1250,1249,883,882,881,880,879,878,877,876,875,874,873,872,461,460,459,458,457,456,455,454,184,183,139,123,122,99,72,71,70]) else (bif Nat.ble h 210 then [19,15,815,814,813,727,726,725,724,31,44,43,214,273,239,233,109,103,1248,1247,1246,1245,1244,1243,1242,1241,1240,1239,1238,1237,1236,1235,1234,1233,1232,1231,1230,1229,1228,1227,883,882,881,880,879,878,877,876,875,874,873,872,453,452,451,450,449,448,447,446,445,444,443,317,275,184,183,139,123,122,99,72,71,70] else [29,812,727,726,725,724,31,19,94,15,44,43,98,66,272,109,103,78,1226,1225,1224,1223,1222,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1211,1210,883,882,881,880,879,878,877,876,875,874,873,872,442,441,440,439,438,437,436,435,434,184,183,139,123,122,99,72,71,70])) else (bif Nat.ble h 213 then (bif Nat.ble h 212 then [0,727,726,725,724,78,15,271,182,132,44,43,1209,1208,1207,1206,1205,1204,883,882,881,880,879,878,877,876,875,874,873,872,433,432,431,230,229,72,71,70] else [0,727,726,725,724,29,31,15,270,182,44,43,1203,1202,1201,1200,1199,1198,883,882,881,880,879,878,877,876,875,874,873,872,430,429,99,72,71,70]) else (bif Nat.ble h 214 then [0,727,726,725,724,29,15,269,132,44,43,1197,1196,1195,1194,1193,1192,1191,1190,883,882,881,880,879,878,877,876,875,874,873,872,428,427,230,229,228,72,71,70] else [0,727,726,725,724,29,181,31,15,268,107,44,43,1189,1188,883,882,881,880,879,878,877,876,875,874,873,872,426,425,99,72,71,70]))) else (bif Nat.ble h 219 then (bif Nat.ble h 217 then (bif Nat.ble h 216 then [0,727,726,725,724,29,31,15,267,44,43,1187,1186,1185,1184,1183,1182,883,882,881,880,879,878,877,876,875,874,873,872,424,423,422,421,99,72,71,70] else [0,727,726,725,724,29,31,15,107,98,44,43,1181,1180,1179,1178,1177,883,882,881,880,879,878,877,876,875,874,873,872,420,419,418,228,72,71,70]) else (bif Nat.ble h 218 then [0,727,726,725,724,15,31,44,43,1176,1175,1174,1173,1172,1171,1170,1169,1168,1167,1166,1165,1164,1163,883,882,881,880,879,878,877,876,875,874,873,872,417,416,99,72,71,70] else [0,727,726,725,724,29,180,31,15,266,98,44,43,1162,1161,1160,1159,883,882,881,880,879,878,877,876,875,874,873,872,99,72,71,70])) else (bif Nat.ble h 221 then (bif Nat.ble h 220 then [0,727,726,725,724,29,31,15,44,43,1158,1157,1156,1155,1154,1153,1152,1151,1150,1149,883,882,881,880,879,878,877,876,875,874,873,872,415,414,99,72,71,70] else [0,727,726,725,724,29,31,15,44,43,1148,1147,1146,1145,1144,1143,1142,1141,1140,1139,883,882,881,880,879,878,877,876,875,874,873,872,413,412,99,72,71,70]) else (bif Nat.ble h 222 then [0,727,726,725,724,15,31,44,43,1138,1137,1136,1135,1134,1133,1132,1131,1130,1129,1128,1127,1126,1125,1124,1123,883,882,881,880,879,878,877,876,875,874,873,872,99,72,71,70] else [0,727,726,725,724,29,179,15,265,132,107,44,43,1122,1121,883,882,881,880,879,878,877,876,875,874,873,872,411,410,230,229,228,72,71,70])))))

private def bytePage7 (h : ℕ) : List ℕ :=
  (bif Nat.ble h 239 then (bif Nat.ble h 231 then (bif Nat.ble h 227 then (bif Nat.ble h 225 then (bif Nat.ble h 224 then [752,751,750,749,719,718,717,716,69,50,49,34,113,106,176,174,112,97,1120,1119,1118,1117,1116,1115,1114,1113,1112,1111,1110,1109,1108,1107,1106,1105,1104,871,870,869,868,867,866,865,864,863,409,408,407,406,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,178,177,175] else [17,21,748,747,719,718,717,716,34,58,41,134,249,200,199,198,135,102,1103,1102,1101,1100,1099,1098,1097,1096,1095,1094,1093,1092,1091,871,870,869,868,867,866,865,864,863,405,404,403,402,401,400,399,398,397,175,97]) else (bif Nat.ble h 226 then [746,745,744,743,719,718,717,716,50,49,34,113,106,227,176,174,112,97,1090,1089,1088,1087,1086,1085,1084,1083,1082,1081,1080,1079,1078,1077,1076,1075,1074,1073,1072,1071,1070,1069,1068,871,870,869,868,867,866,865,864,863,396,395,394,393,392,391,390,389,388,387,386,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,178,177,175] else [17,21,742,741,719,718,717,716,34,58,41,134,200,199,198,135,102,1067,1066,1065,1064,1063,1062,1061,1060,1059,1058,1057,1056,1055,871,870,869,868,867,866,865,864,863,385,384,383,382,381,380,379,378,377,376,375,175,97])) else (bif Nat.ble h 229 then (bif Nat.ble h 228 then [0,719,718,717,716,102,34,17,248,247,76,50,49,1054,1053,1052,1051,1050,1049,1048,1047,1046,1045,1044,871,870,869,868,867,866,865,864,863,374,97] else [0,719,718,717,716,41,21,34,17,226,372,76,1043,1042,1041,1040,1039,1038,871,870,869,868,867,866,865,864,863,373,246]) else (bif Nat.ble h 230 then [0,719,718,717,716,50,49,34,245,112,97,1037,1036,1035,1034,1033,1032,1031,1030,1029,1028,1027,1026,1025,1024,1023,1022,1021,871,870,869,868,867,866,865,864,863,371,178,177,106] else [0,719,718,717,716,41,21,172,34,17,76,1020,1019,1018,1017,1016,1015,1014,1013,871,870,869,868,867,866,865,864,863,97]))) else (bif Nat.ble h 235 then (bif Nat.ble h 233 then (bif Nat.ble h 232 then [0,4,719,718,717,716,102,135,871,870,869,868,867,866,865,864,863,370] else [0,4,719,718,717,716,17,58,871,870,869,868,867,866,865,864,863,369]) else (bif Nat.ble h 234 then [0,4,719,718,717,716,17,58,871,870,869,868,867,866,865,864,863,173] else [0,4,719,718,717,716,17,58,871,870,869,868,867,866,865,864,863,173])) else (bif Nat.ble h 237 then (bif Nat.ble h 236 then [0,4,719,718,717,716,17,76,871,870,869,868,867,866,865,864,863,246] else [0,4,719,718,717,716,17,76,871,870,869,868,867,866,865,864,863,284]) else (bif Nat.ble h 238 then [0,4,719,718,717,716,112,97,871,870,869,868,867,866,865,864,863,178,177,106] else [0,4,719,718,717,716,17,76,871,870,869,868,867,866,865,864,863,284])))) else (bif Nat.ble h 247 then (bif Nat.ble h 243 then (bif Nat.ble h 241 then (bif Nat.ble h 240 then [707] else [706]) else (bif Nat.ble h 242 then [705] else [704])) else (bif Nat.ble h 245 then (bif Nat.ble h 244 then [0,32,811,810,68,67,244,1012,1011,1010,1009,1008,1007,1006,1005,1004,1003,1002,368,367,366,365,364,363,362] else [0,54,63,809,56,55,171,170,169,117,74,243,100,1001,1000,361,360]) else (bif Nat.ble h 246 then [0,808,807,806,805,168,167,166,242,999,998,997,996,995,994,993,992,991,990,989,988,987,986,985,984,983,982,981,980,979,978,977,976,975,974,355,354,353,352,351,350,311,310] else [0,48,804,803,56,55,165,164,74,100,973,972,971,970,969,968,967,966,965,964]))) else (bif Nat.ble h 251 then (bif Nat.ble h 249 then (bif Nat.ble h 248 then [0,4,740,739,163,115,114,225,189,100,963,962,961,960,959,958,957,956,955,954,953,952,951,358,349,348,347,346,345,344,343,342,341,340,339,338,337,336,335] else [0,53,4,62,162,240,224,241,950,949,948,947,946,945,944,943,942,357,334,333,332,331,330,187]) else (bif Nat.ble h 250 then [0,4,738,737,736,735,941,940,939,938,937,936,935,934,933,932,931,930,929,928,927,356] else [0,52,4,734,733,161,223,926,925,924,923,922,921,359,329,328])) else (bif Nat.ble h 253 then (bif Nat.ble h 252 then [0,20,4] else [0,10,4]) else (bif Nat.ble h 254 then [0,20,4] else [0,10,4])))))

def byteRows (h : ℕ) : List ℕ :=
  (bif Nat.ble h 31 then bytePage0 h else (bif Nat.ble h 63 then bytePage1 h else (bif Nat.ble h 95 then bytePage2 h else (bif Nat.ble h 127 then bytePage3 h else (bif Nat.ble h 159 then bytePage4 h else (bif Nat.ble h 191 then bytePage5 h else (bif Nat.ble h 223 then bytePage6 h else (bif Nat.ble h 255 then bytePage7 h else []))))))))

private def byteOk (h : ℕ) : Bool := byteCover rows h (byteRows h) == 2^256-1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid0 : group0.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid1 : group1.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid2 : group2.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid3 : group3.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid4 : group4.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid5 : group5.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid6 : group6.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid7 : group7.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid8 : group8.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid9 : group9.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid10 : group10.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid11 : group11.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid12 : group12.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid13 : group13.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid14 : group14.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid15 : group15.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid16 : group16.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid17 : group17.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid18 : group18.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid19 : group19.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid20 : group20.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid21 : group21.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid22 : group22.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid23 : group23.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid24 : group24.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid25 : group25.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid26 : group26.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid27 : group27.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid28 : group28.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid29 : group29.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid30 : group30.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid31 : group31.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid32 : group32.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid33 : group33.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid34 : group34.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid35 : group35.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid36 : group36.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid37 : group37.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid38 : group38.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid39 : group39.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid40 : group40.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid41 : group41.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid42 : group42.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid43 : group43.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid44 : group44.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid45 : group45.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid46 : group46.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid47 : group47.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid48 : group48.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid49 : group49.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid50 : group50.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid51 : group51.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid52 : group52.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid53 : group53.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid54 : group54.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid55 : group55.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid56 : group56.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid57 : group57.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid58 : group58.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem valid59 : group59.all Outcome.valid = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem allRowsValid : rows.all (·.all Outcome.valid) = true := by
  simp only [rows, List.all_cons, List.all_nil, valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,valid12,valid13,valid14,valid15,valid16,valid17,valid18,valid19,valid20,valid21,valid22,valid23,valid24,valid25,valid26,valid27,valid28,valid29,valid30,valid31,valid32,valid33,valid34,valid35,valid36,valid37,valid38,valid39,valid40,valid41,valid42,valid43,valid44,valid45,valid46,valid47,valid48,valid49,valid50,valid51,valid52,valid53,valid54,valid55,valid56,valid57,valid58,valid59, Bool.and_self]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass0 : each 8 (fun j => byteOk (0+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass1 : each 8 (fun j => byteOk (8+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass2 : each 8 (fun j => byteOk (16+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass3 : each 8 (fun j => byteOk (24+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass4 : each 8 (fun j => byteOk (32+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass5 : each 8 (fun j => byteOk (40+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass6 : each 8 (fun j => byteOk (48+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass7 : each 8 (fun j => byteOk (56+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass8 : each 8 (fun j => byteOk (64+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass9 : each 8 (fun j => byteOk (72+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass10 : each 8 (fun j => byteOk (80+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass11 : each 8 (fun j => byteOk (88+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass12 : each 8 (fun j => byteOk (96+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass13 : each 8 (fun j => byteOk (104+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass14 : each 8 (fun j => byteOk (112+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass15 : each 8 (fun j => byteOk (120+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass16 : each 8 (fun j => byteOk (128+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass17 : each 8 (fun j => byteOk (136+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass18 : each 8 (fun j => byteOk (144+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass19 : each 8 (fun j => byteOk (152+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass20 : each 8 (fun j => byteOk (160+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass21 : each 8 (fun j => byteOk (168+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass22 : each 8 (fun j => byteOk (176+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass23 : each 8 (fun j => byteOk (184+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass24 : each 8 (fun j => byteOk (192+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass25 : each 8 (fun j => byteOk (200+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass26 : each 8 (fun j => byteOk (208+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass27 : each 8 (fun j => byteOk (216+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass28 : each 8 (fun j => byteOk (224+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass29 : each 8 (fun j => byteOk (232+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass30 : each 8 (fun j => byteOk (240+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem bytePass31 : each 8 (fun j => byteOk (248+j)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem everyByte (h : ℕ) (hb : h < 256) : byteCover rows h (byteRows h) = 2^256-1 := by
  let q := h/8
  let r := h%8
  have hq : q<32 := by dsimp [q]; omega
  have hr : r<8 := Nat.mod_lt _ (by decide)
  have eq : h = 8*q+r := by dsimp [q,r]; omega
  have packet : each 8 (fun j => byteOk (8*q+j)) = true := by
    interval_cases q
    · exact bytePass0
    · exact bytePass1
    · exact bytePass2
    · exact bytePass3
    · exact bytePass4
    · exact bytePass5
    · exact bytePass6
    · exact bytePass7
    · exact bytePass8
    · exact bytePass9
    · exact bytePass10
    · exact bytePass11
    · exact bytePass12
    · exact bytePass13
    · exact bytePass14
    · exact bytePass15
    · exact bytePass16
    · exact bytePass17
    · exact bytePass18
    · exact bytePass19
    · exact bytePass20
    · exact bytePass21
    · exact bytePass22
    · exact bytePass23
    · exact bytePass24
    · exact bytePass25
    · exact bytePass26
    · exact bytePass27
    · exact bytePass28
    · exact bytePass29
    · exact bytePass30
    · exact bytePass31
  have bit := each_of (p := fun j => byteOk (8*q+j)) packet hr
  rw [eq]
  exact beq_iff_eq.mp bit

end BlankTapeEncoding

lemma step_H2 : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro b c q u
  change
    let N : Turing.BusyBeaver.Machine (Fin 2) (Fin 4) := fun r s =>
      let v : Fin 4 → Fin 4 × Turing.BusyBeaver.Stmt (Fin 2) :=
        ![(1,.write 1 .right),(2,.write 1 .right),(3,.write b .right),(q,.write c .left)]
      if s = 0 then some (some (v r).1, (v r).2)
      else if r = 0 then none else some (some (u r).1, (u r).2)
    (∃ s T, N.multiStep (Turing.BusyBeaver.Machine.init []) 107 = some ⟨some s,T⟩) →
      BlankTapeEncoding.Certifies N
  dsimp only
  rw [← BlankTapeEncoding.machine_eq b c q u]
  exact BlankTapeEncoding.byteCertificate BlankTapeEncoding.rows BlankTapeEncoding.byteRows _
    (BlankTapeEncoding.machineCode_lt b c q u)
    BlankTapeEncoding.everyByte BlankTapeEncoding.allRowsValid

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.main step_H1 step_H2
