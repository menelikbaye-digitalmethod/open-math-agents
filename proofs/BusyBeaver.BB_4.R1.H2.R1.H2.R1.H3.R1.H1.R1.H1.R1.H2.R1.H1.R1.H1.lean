import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Write-1 a=1 state-0 residual FAR leaf (away from special0): certificates from
@hyprspacecoyote `BusyBeaver.BB_4.R2.H2.R1.H1` (`tv_b3`).
-/
-- Credit: @pageman (adaptation); certificates from @hyprspacecoyote
namespace OMA.BB4H2

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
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
  deriving DecidableEq

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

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

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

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
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h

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
  let extra := val / 2 % 32
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 64 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 64 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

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

-- ============================================================
-- Symmetry: swapping states 2 and 3
-- ============================================================

def swap23 : Equiv.Perm State := Equiv.swap (2 : State) (3 : State)

theorem swap23_0 : swap23 0 = 0 := by decide
theorem swap23_1 : swap23 1 = 1 := by decide
theorem swap23_2 : swap23 2 = 3 := by decide
theorem swap23_3 : swap23 3 = 2 := by decide
theorem swap23_inv (q : State) : swap23.symm q = swap23 q := by fin_cases q <;> decide

def reindex23 (M : Machine4) : Machine4 :=
  fun q a => (M (swap23 q) a).map fun (s, b) => (s.map swap23, b)

def mapCfg23 (c : Cfg Symbol State) : Cfg Symbol State :=
  ⟨c.q.map swap23, c.tape⟩

theorem reindex23_step (M : Machine4) (c : Cfg Symbol State) :
    (reindex23 M).step (mapCfg23 c) = (M.step c).map mapCfg23 := by
  obtain ⟨q, t⟩ := c
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step, mapCfg23, Option.map_some, reindex23]
    have hinv : swap23 (swap23 q) = q := by fin_cases q <;> decide
    rw [hinv]
    cases M q t.head with
    | none => rfl
    | some entry => rfl

theorem reindex23_multi (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    (reindex23 M).multiStep (mapCfg23 c) k = (M.multiStep c k).map mapCfg23 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => exact reindex23_step M c'

theorem mapCfg23_init : mapCfg23 (Machine.init []) = Machine.init [] := by
  simp [mapCfg23, Machine.init, swap23_0]


def sp0Table : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, some ⟨2, 0, false⟩,
   some ⟨3, 1, true⟩, some ⟨2, 1, false⟩, none, some ⟨0, 0, true⟩⟩

def sp1Table : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩,
   none, some ⟨3, 0, true⟩, some ⟨0, 1, false⟩, some ⟨3, 1, true⟩⟩

def m0Table : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, false⟩, some ⟨3, 1, false⟩,
   some ⟨0, 1, true⟩, some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, none⟩

def tblOfList (entries : List ℕ) : Machine4 := fun q a =>
  let v := entries[2*q.val+a.val]?.getD 16
  if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
    Stmt.write ⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩ (if v % 2 = 0 then Dir.right else Dir.left))

theorem eq_sp0_of_matches {M : Machine4} (hm : Matches M sp0Table) (hMiss : ∃ q a, M q a = none) :
    M = tblOfList [6,3,3,8,15,10,16,1] := by
  obtain ⟨qm, am, hMmiss⟩ := hMiss
  have hqm : qm = 3 ∧ am = 0 := by
    fin_cases qm <;> fin_cases am
    · exfalso; change M 0 0 = none at hMmiss; rw [hm 0 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 0 1 = none at hMmiss; rw [hm 0 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 1 0 = none at hMmiss; rw [hm 1 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 1 1 = none at hMmiss; rw [hm 1 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 2 0 = none at hMmiss; rw [hm 2 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 2 1 = none at hMmiss; rw [hm 2 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exact ⟨rfl, rfl⟩
    · exfalso; change M 3 1 = none at hMmiss; rw [hm 3 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
  rcases hqm with ⟨rfl, rfl⟩
  funext q a
  fin_cases q <;> fin_cases a
  · exact hm 0 0 _ rfl
  · exact hm 0 1 _ rfl
  · exact hm 1 0 _ rfl
  · exact hm 1 1 _ rfl
  · exact hm 2 0 _ rfl
  · exact hm 2 1 _ rfl
  · exact hMmiss
  · exact hm 3 1 _ rfl

theorem eq_sp1_of_matches {M : Machine4} (hm : Matches M sp1Table) (hMiss : ∃ q a, M q a = none) :
    M = tblOfList [6,4,11,6,16,13,2,15] := by
  obtain ⟨qm, am, hMmiss⟩ := hMiss
  have hqm : qm = 2 ∧ am = 0 := by
    fin_cases qm <;> fin_cases am
    · exfalso; change M 0 0 = none at hMmiss; rw [hm 0 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 0 1 = none at hMmiss; rw [hm 0 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 1 0 = none at hMmiss; rw [hm 1 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 1 1 = none at hMmiss; rw [hm 1 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exact ⟨rfl, rfl⟩
    · exfalso; change M 2 1 = none at hMmiss; rw [hm 2 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 3 0 = none at hMmiss; rw [hm 3 0 _ rfl] at hMmiss; simp [Move.command] at hMmiss
    · exfalso; change M 3 1 = none at hMmiss; rw [hm 3 1 _ rfl] at hMmiss; simp [Move.command] at hMmiss
  rcases hqm with ⟨rfl, rfl⟩
  funext q a
  fin_cases q <;> fin_cases a
  · exact hm 0 0 _ rfl
  · exact hm 0 1 _ rfl
  · exact hm 1 0 _ rfl
  · exact hm 1 1 _ rfl
  · exact hMmiss
  · exact hm 2 1 _ rfl
  · exact hm 3 0 _ rfl
  · exact hm 3 1 _ rfl

def runPos (tb : Table) : ℕ → Position → Option Position
  | 0, c => some c
  | k + 1, c =>
    match tb.get c.state c.head with
    | none => none
    | some m => runPos tb k (c.move m)

theorem runPos_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (k : ℕ) (c : Position) {c' : Position} (h : runPos tb k c = some c') :
    M.multiStep c.view k = some c'.view := by
  induction k generalizing c with
  | zero =>
    simp only [runPos, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    simp only [runPos] at h
    cases ht : tb.get c.state c.head with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [multi_succ_front, step_move hm c m ht, Option.bind_some]
      exact ih (c.move m) h

theorem run_add (M : Machine4) (x : Cfg Symbol State) (m n : ℕ) :
    M.multiStep x (m + n) = (M.multiStep x m).bind (fun y => M.multiStep y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Machine.multiStep_succ, ih]
    cases M.multiStep x m <;> simp

theorem m0_not_halting {M : Machine4} (hm : Matches M m0Table) (hHalts : M.IsHalting) : False := by
  have h85 : ∃ c85, runPos m0Table 85 startPos = some c85 ∧
      checkGuardedLeft m0Table.flip 29 c85.state c85.head [] c85.ls = true := by
    refine ⟨(runPos m0Table 85 startPos).getD startPos, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨c85, hrun, hcyc⟩ := h85
  have hM85 : M.multiStep (Machine.init []) 85 = some c85.view := runPos_sound hm 85 startPos hrun
  let cfg (tail : ListBlank Symbol) : Cfg Symbol State :=
    ⟨some c85.state, ⟨c85.head, ListBlank.mk c85.ls, tail⟩⟩
  have hEnter : ∃ tail, M.multiStep (Machine.init []) 85 = some (cfg tail) :=
    ⟨ListBlank.mk c85.rs, hM85⟩
  have hStep : ∀ tail, ∃ tail', M.multiStep (cfg tail) 29 = some (cfg tail') := by
    intro tail
    simpa [cfg] using checkGuardedRight_sound hm hcyc tail
  have hRec (m : ℕ) : ∃ tail, M.multiStep (Machine.init []) (85 + 29 * m) = some (cfg tail) := by
    induction m with
    | zero => simpa using hEnter
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := hStep t
      refine ⟨t', ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, run_add M _ (85 + 29 * m) 29, ht]
      exact ht'
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
  obtain ⟨t, ht⟩ := hRec (k + 1)
  have hnone := Machine.multiStep_eq_none_mono hk (by omega : k + 1 ≤ 85 + 29 * (k + 1))
  rw [ht] at hnone
  contradiction

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  (∃ q a, M q a = none) ∧
  NoRepeatHyp M ∧
  M.IsHalting ∧
  (M ≠ tblOfList [6,3,3,8,15,10,16,1] ∧ reindex23 M ≠ tblOfList [6,3,3,8,15,10,16,1]) ∧
  (M ≠ tblOfList [6,4,11,6,16,13,2,15] ∧ reindex23 M ≠ tblOfList [6,4,11,6,16,13,2,15])

theorem reindex23_invol (M : Machine4) : reindex23 (reindex23 M) = M := by
  funext q a
  have hinv : swap23 (swap23 q) = q := by fin_cases q <;> decide
  simp only [reindex23, hinv]
  cases M q a with
  | none => rfl
  | some p =>
    rcases p with ⟨s, b⟩
    cases s with
    | none => rfl
    | some s =>
      have hs : swap23 (swap23 s) = s := by fin_cases s <;> decide
      simp [hs]

theorem goodMachine_reindex23 {M : Machine4} (hG : GoodMachine M) :
    GoodMachine (reindex23 M) := by
  obtain ⟨⟨q0, t0, hRun⟩, hForm, ⟨qm, am, hMiss⟩, hLoop, hHalts, ⟨hsp0, hsp0'⟩, ⟨hsp1, hsp1'⟩⟩ := hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hsp0', by rwa [reindex23_invol]⟩, ⟨hsp1', by rwa [reindex23_invol]⟩⟩
  · refine ⟨swap23 q0, t0, ?_⟩
    rw [← mapCfg23_init, reindex23_multi, hRun]; rfl
  · intro q a
    rcases hForm (swap23 q) a with h | ⟨q', z, h⟩
    · left; simp [reindex23, h]
    · right; exact ⟨swap23 q', z, by simp [reindex23, h]⟩
  · exact ⟨swap23 qm, am, by
      have : swap23 (swap23 qm) = qm := by fin_cases qm <;> decide
      simp [reindex23, this, hMiss]⟩
  · intro i p q a side near fixed hp hle cfg hEnter hCycle
    let cfgM : ListBlank Symbol → Cfg Symbol State := fun tail =>
      let free := near.foldr ListBlank.cons tail
      ⟨some (swap23 q), if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩
    have hmap : ∀ tail, mapCfg23 (cfgM tail) = cfg tail := by
      intro tail
      have : swap23 (swap23 q) = q := by fin_cases q <;> decide
      simp [mapCfg23, cfgM, cfg, this]
    apply hLoop i p (swap23 q) a side near fixed hp hle
    · obtain ⟨tail, ht⟩ := hEnter
      rw [← mapCfg23_init, reindex23_multi] at ht
      cases hMi : M.multiStep (Machine.init []) i with
      | none => simp [hMi] at ht
      | some c' =>
        simp only [hMi, Option.map_some, Option.some.injEq] at ht
        refine ⟨tail, ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [mapCfg23, cfg, Cfg.mk.injEq] at ht
        rcases ht with ⟨hq', ht'⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = swap23 q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht']
    · intro tail
      obtain ⟨tail', ht'⟩ := hCycle tail
      rw [← hmap tail, reindex23_multi] at ht'
      cases hMp : M.multiStep (cfgM tail) p with
      | none => simp [hMp] at ht'
      | some c' =>
        simp only [hMp, Option.map_some, Option.some.injEq] at ht'
        refine ⟨tail', ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [mapCfg23, cfg, Cfg.mk.injEq] at ht'
        rcases ht' with ⟨hq', ht''⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = swap23 q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht'']
  · obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
    refine (Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k, ?_⟩
    unfold Machine.HaltsAfter
    rw [← mapCfg23_init, reindex23_multi, hk]; rfl

def UsesOnly01 (tb : Table) : Prop :=
  tb.t20 = none ∧ tb.t21 = none ∧ tb.t30 = none ∧ tb.t31 = none ∧
  (∀ q a m, tb.get q a = some m → m.state = 0 ∨ m.state = 1)

theorem matches_reindex23 {M : Machine4} {tb : Table}
    (hm : Matches M tb) (h01 : UsesOnly01 tb) : Matches (reindex23 M) tb := by
  intro q a m hget
  have hms := h01.2.2.2.2 q a m hget
  have hq : q = 0 ∨ q = 1 := by
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · fin_cases a <;> simp [Table.get, h01.1, h01.2.1] at hget
    · fin_cases a <;> simp [Table.get, h01.2.2.1, h01.2.2.2.1] at hget
  have hsq : swap23 q = q := by rcases hq with rfl | rfl <;> decide
  have hsm : swap23 m.state = m.state := by rcases hms with h | h <;> rw [h] <;> decide
  simp only [reindex23, hsq, hm q a m hget, Move.command, Option.map_some, hsm]

theorem histValid_reindex23 {M : Machine4} {hist : List HistItem}
    (hv : HistValid M hist)
    (h01 : ∀ h ∈ hist, h.c.state = 0 ∨ h.c.state = 1) :
    HistValid (reindex23 M) hist := by
  intro h hh
  have ⟨hle, hrun⟩ := hv h hh
  refine ⟨hle, ?_⟩
  rw [← mapCfg23_init, reindex23_multi, hrun]
  have hs : swap23 h.c.state = h.c.state := by
    rcases h01 h hh with hs | hs <;> rw [hs] <;> decide
  simp [mapCfg23, Position.view, hs]

-- ============================================================
-- Stateful DFS Tree Verifier
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : Table) (q : State) (a : Symbol) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

def moves12 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩]

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

def movesAllowed (used2 : Bool) : List Move :=
  if used2 then moves16 else moves12

theorem mem_movesAllowed (used2 : Bool) (m : Move) (h : used2 = false → m.state ≠ 3) :
    m ∈ movesAllowed used2 := by
  obtain ⟨q, a, d⟩ := m
  cases used2
  · have h3 := h rfl
    fin_cases q <;> fin_cases a <;> cases d <;> simp_all [movesAllowed, moves12]
  · fin_cases q <;> fin_cases a <;> cases d <;> simp [movesAllowed, moves16]

inductive StepResult where
  | rep
  | done
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

def stepLoop (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, _, _ => .done
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      let nc := cur.c.move m
      let nstep := cur.step + 1
      let npos := if m.left then cur.pos - 1 else cur.pos + 1
      let ncur : HistItem := ⟨nstep, npos, nc⟩
      let nprev := cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 || Nat.beq nstep 107) &&
          findRep tb ncur nprev then
        .rep
      else
        stepLoop tb rem ncur nprev

def checkMoves (f : Move → List ℕ → Option (List ℕ)) : List Move → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

def checkTree : ℕ → Bool → Table → ℕ → HistItem → List HistItem → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | holesLeft + 1, used2, tb, rem, cur, prev, certs =>
    match stepLoop tb rem cur prev with
    | .rep => some certs
    | .done =>
      match certs with
      | [] => none
      | v :: rest =>
        if Nat.beq v 0 then
          if tb == sp0Table || tb == sp1Table || tb == m0Table then some rest else none
        else if checkCertificate tb v then some rest else none
    | .missing q a rem' cur' prev' =>
      if Nat.beq holesLeft 0 then some certs
      else
        checkMoves (fun m rest =>
          checkTree holesLeft (used2 || Nat.beq m.state.val 2) (tb.set q a m) rem' cur' prev' rest)
          (movesAllowed used2) certs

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

theorem stepLoop_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M)
    {used2 : Bool} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107)
    (hv : HistValid M (cur :: prev))
    (h01 : used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) :
    match stepLoop tb rem cur prev with
    | .rep => False
    | .done => True
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      HistValid M (cur' :: prev') ∧
      (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur' :: prev', h.c.state = 0 ∨ h.c.state = 1) := by
  induction rem generalizing cur prev with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv, h01⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      have hn01 : used2 = false → UsesOnly01 tb ∧ ∀ h ∈ ncur :: cur :: prev, h.c.state = 0 ∨ h.c.state = 1 := by
        intro hu
        have ⟨u, hprev01⟩ := h01 hu
        refine ⟨u, fun h hh => ?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms := u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd : m.left <;> simpa [ncur, Position.move, hd] using hms
        · exact hprev01 h hh'
      by_cases hrep : ((Nat.beq (cur.step + 1) 6 || Nat.beq (cur.step + 1) 12 || Nat.beq (cur.step + 1) 24 ||
          Nat.beq (cur.step + 1) 48 || Nat.beq (cur.step + 1) 107) && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv hn01

theorem usesOnly01_set {tb : Table} (h01 : UsesOnly01 tb) {q : State} {a : Symbol} {m : Move}
    (hq : q = 0 ∨ q = 1) (hm : m.state = 0 ∨ m.state = 1) :
    UsesOnly01 (tb.set q a m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.2.1
  · intro q' a' m' hh
    by_cases e : (q', a') = (q, a)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      rw [Table.get_set_self] at hh
      exact (Option.some.inj hh) ▸ hm
    · rw [Table.get_set_ne tb m e] at hh
      exact h01.2.2.2.2 q' a' m' hh

theorem checkTree_sound {holesLeft : ℕ} {used2 : Bool} {tb : Table}
    {rem : ℕ} {cur : HistItem} {prev : List HistItem} {a b : List ℕ}
    (hCount : (holes tb).card ≤ holesLeft)
    (hCheck : checkTree holesLeft used2 tb rem cur prev a = some b) :
    ∀ M : Machine4, GoodMachine M → Matches M tb →
      cur.step + rem = 107 →
      HistValid M (cur :: prev) →
      (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
      False := by
  induction holesLeft generalizing used2 tb rem cur prev a b with
  | zero => simp [checkTree] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv hu
    unfold checkTree at hCheck
    have hstep := stepLoop_sound hm hG hsum hv hu
    cases hsl : stepLoop tb rem cur prev with
    | rep => rw [hsl] at hstep; exact hstep
    | done =>
      simp only [hsl] at hCheck
      cases a with
      | nil => simp at hCheck
      | cons v rest =>
        simp only at hCheck
        by_cases hv0 : Nat.beq v 0 = true
        · simp only [hv0, ↓reduceIte] at hCheck
          split at hCheck
          · rename_i hsp
            simp only [Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (rfl | rfl) | rfl
            · exact hG.2.2.2.2.2.1.1 (eq_sp0_of_matches hm hG.2.2.1)
            · exact hG.2.2.2.2.2.2.1 (eq_sp1_of_matches hm hG.2.2.1)
            · exact m0_not_halting hm hG.2.2.2.2.1
          · simp at hCheck
        · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hCheck
          split at hCheck
          · rename_i hcert
            have hns := certificate_sound hcert
            obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hG.2.2.2.2.1
            exact cannot_stop_run hm startPos hns (k + 1) hk
          · simp at hCheck
    | missing q a rem' cur' prev' =>
      simp only [hsl] at hCheck hstep
      obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hu'⟩ := hstep
      have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
      -- M must define (q, a) as some (some q', z) since cur'.step < 107 and M runs past 107
      have hM_def : ∃ q' z, M q a = some (some q', z) := by
        rcases hG.2.1 q a with hMnone | hMsome
        · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
            rw [Machine.multiStep_succ, hcur'_run]
            simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
          have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
          obtain ⟨q0, t0, hrun107⟩ := hG.1
          rw [h107] at hrun107
          contradiction
        · exact hMsome
      obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
      split at hCheck
      · -- holesLeft == 0: (holes tb).card ≤ 1 and (q, a) ∈ holes tb, so M has no none!
        rename_i h0
        have h0' : holesLeft = 0 := Nat.eq_of_beq_eq_true h0
        have hmem : (q, a) ∈ holes tb := by simp [holes, hnone]
        have hcard1 : (holes tb).card = 1 :=
          le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hmem⟩)
        obtain ⟨qm, am, hMmiss⟩ := hG.2.2.1
        have hqm_mem : (qm, am) ∈ holes tb := by
          simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hget : tb.get qm am with
          | none => rfl
          | some m =>
            have := hm qm am m hget
            rw [hMmiss] at this
            simp [Move.command] at this
        have heq_key : (qm, am) = (q, a) := by
          have hsub : ({(q, a)} : Finset Key) ⊆ holes tb := Finset.singleton_subset_iff.mpr hmem
          have hEq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          rw [← hEq, Finset.mem_singleton] at hqm_mem
          exact hqm_mem
        rcases Prod.mk.inj heq_key with ⟨rfl, rfl⟩
        rw [hMmiss] at hMqa
        contradiction
      · -- Branch on movesAllowed used2
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : M q a = m.command := by
          cases d <;> simpa [m, Move.command] using hMqa
        have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
        have hcard_next : (holes (tb.set q a m)).card ≤ holesLeft := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        by_cases hswap : used2 = false ∧ q' = 3
        · rcases hswap with ⟨hu2, rfl⟩
          have ⟨h01, hprev01⟩ := hu' hu2
          let m2 : Move := ⟨2, w, match d with | .left => true | .right => false⟩
          have hmem_m2 : m2 ∈ movesAllowed used2 := mem_movesAllowed used2 m2 (by simp [m2])
          obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m2
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hsq : swap23 q = q := by rcases hq01 with rfl | rfl <;> decide
          have hM2qa : (reindex23 M) q a = m2.command := by
            cases d <;> simp [reindex23, hsq, hm_cmd, m, m2, Move.command, swap23_3]
          have hcard2 : (holes (tb.set q a m2)).card ≤ holesLeft := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact ih hcard2 hxy (reindex23 M) (goodMachine_reindex23 hG)
            (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
            (histValid_reindex23 hv' hprev01) (by simp [m2])
        · have hmem_m : m ∈ movesAllowed used2 :=
            mem_movesAllowed used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
          obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m
          refine ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv' ?_
          intro hnext_u2
          simp only [Bool.or_eq_false_iff] at hnext_u2
          have ⟨h01, hprev01⟩ := hu' hnext_u2.1
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hm01 : m.state = 0 ∨ m.state = 1 := by
            have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
            have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
            fin_cases q' <;> simp_all [m]
          exact ⟨usesOnly01_set h01 hq01 hm01, hprev01⟩

def TreeValid (tb : Table) (used2 : Bool) (rem : ℕ) (cur : HistItem) (prev : List HistItem) : Prop :=
  ∀ M : Machine4, GoodMachine M → Matches M tb →
    cur.step + rem = 107 →
    HistValid M (cur :: prev) →
    (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
    False

theorem branch_one {tb : Table} {used2 : Bool} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {q : State} {a : Symbol} {rem' : ℕ} {cur' : HistItem} {prev' : List HistItem}
    (hsl : stepLoop tb rem cur prev = .missing q a rem' cur' prev')
    (hChildren : ∀ m ∈ movesAllowed used2,
      TreeValid (tb.set q a m) (used2 || Nat.beq m.state.val 2) rem' cur' prev') :
    TreeValid tb used2 rem cur prev := by
  intro M hG hm hsum hv hu
  have hstep := stepLoop_sound hm hG hsum hv hu
  simp only [hsl] at hstep
  obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hu'⟩ := hstep
  have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
  have hM_def : ∃ q' z, M q a = some (some q', z) := by
    rcases hG.2.1 q a with hMnone | hMsome
    · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
        rw [Machine.multiStep_succ, hcur'_run]
        simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
      have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
      obtain ⟨q0, t0, hrun107⟩ := hG.1
      rw [h107] at hrun107
      contradiction
    · exact hMsome
  obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
  let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
  have hm_cmd : M q a = m.command := by cases d <;> simpa [m, Move.command] using hMqa
  by_cases hswap : used2 = false ∧ q' = 3
  · rcases hswap with ⟨hu2, rfl⟩
    have ⟨h01, hprev01⟩ := hu' hu2
    let m2 : Move := ⟨2, w, match d with | .left => true | .right => false⟩
    have hmem_m2 : m2 ∈ movesAllowed used2 := mem_movesAllowed used2 m2 (by simp [m2])
    have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hsq : swap23 q = q := by rcases hq01 with rfl | rfl <;> decide
    have hM2qa : (reindex23 M) q a = m2.command := by
      cases d <;> simp [reindex23, hsq, hm_cmd, m, m2, Move.command, swap23_3]
    exact hChildren m2 hmem_m2 (reindex23 M) (goodMachine_reindex23 hG)
      (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
      (histValid_reindex23 hv' hprev01) (by simp [m2])
  · have hmem_m : m ∈ movesAllowed used2 :=
      mem_movesAllowed used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
    refine hChildren m hmem_m M hG (matches_set hm hm_cmd) hsum' hv' ?_
    intro hnext_u2
    simp only [Bool.or_eq_false_iff] at hnext_u2
    have ⟨h01, hprev01⟩ := hu' hnext_u2.1
    have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hm01 : m.state = 0 ∨ m.state = 1 := by
      have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
      have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
      fin_cases q' <;> simp_all [m]
    exact ⟨usesOnly01_set h01 hq01 hm01, hprev01⟩



def baseTable : Table := Table.empty.set 0 0 ⟨1, 1, false⟩
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move ⟨1, 1, false⟩⟩

private theorem mk_good_ne_sp1 (M : Machine4) (h : M 1 0 ≠ some (some 2, Stmt.write 1 Dir.left))
    (h2 : M 1 0 ≠ some (some 3, Stmt.write 1 Dir.left)) :
    M ≠ tblOfList [6,4,11,6,16,13,2,15] ∧ reindex23 M ≠ tblOfList [6,4,11,6,16,13,2,15] := by
  refine ⟨fun heq => h (by rw [heq]; rfl), fun heq => h2 ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have hrhs : tblOfList [6,4,11,6,16,13,2,15] 1 0 = some (some 2, Stmt.write 1 Dir.left) := rfl
  rw [hrhs] at h10
  simp only [reindex23, swap23_1] at h10
  cases hM : M 1 0 with
  | none => simp [hM] at h10
  | some p =>
    rcases p with ⟨s, z⟩
    cases s with
    | none => simp [hM] at h10
    | some s =>
      simp only [hM, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h10
      rcases h10 with ⟨hs, hz⟩
      have hs3 : s = 3 := by revert hs; fin_cases s <;> decide
      subst hs3; subst hz; rfl

private theorem mk_base_hm_hv {M : Machine4}
    (hFirst : M 0 0 = some (some 1, Stmt.write 1 Dir.right)) :
    Matches M baseTable ∧ HistValid M [h1, h0] := by
  have hm0 : Matches M baseTable := by
    intro q a m hget
    fin_cases q <;> fin_cases a <;> simp [baseTable, Table.set, Table.empty, Table.get] at hget
    subst hget; exact hFirst
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm0 startPos ⟨1, 1, false⟩ rfl
  refine ⟨hm0, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

set_option maxRecDepth 200000 in

private theorem tv_b3_0 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨0, 0, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_1 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨0, 0, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_2 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨0, 1, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_3 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x42108084210c0, 0x42042108411c0, 0x42040108411c0, 0x42042108411c0, 0x42042108411c0, 0x4021404210841, 
    0x4021404210841, 0x4021404210841, 0x4081414210841, 0x4021404210841, 0x4021404210841, 0x20020800802100080402010080402008080203342, 
    0x4081414210841, 0x404340c2118c1, 0x42040108411c0, 0x4021404210841, 0x4021404210841, 0x404340c2118c1, 
    0x4207090e711c0, 0x20008800213080042002018080403008080213342, 0x42042108411c0, 0x42040908411c0, 0x42040108411c0, 0x42041108411c0, 
    0x41844108413c0, 0x40844108413c0, 0x500014004008104002020080404008080205342, 0x4100104004000104002020080404008080205342, 0x40244108413c0, 0x40844108413c0, 
    0x40444108413c0, 0, 0x3cdc7a0f307980005b200f379b5373003d39f983cda947981e60b640003cc445b5285b20001e607987485, 0x100024000881002040020c0080418008080219742, 0x3cc1e6a710000b6400044587981e61e601e67983cd2fc7981e60b652fc3cc445ad905b2b641e607987485, 0x4028084210841, 
    0x4028104210841, 0x4028104210841, 0x20020800820008040202018080403008080203342, 0x7735940ee6d04d6503b9b4135940773770d6500773d0759401dce536b409059349932f735a2e6b281dcd73e6b2f73594ee6b45cd71482c92d97ba23d59400ee7a0eb2801dd20d17c801ddc4bb28007735b350d40f6b2f7acc994000ee6b38c388df5de8140003b9acbecab8b6e9809, 0x2001100088100404002080080410004080211242, 0x8001400088100404002080081410004280211242, 
    0x10008400210100404002080080410008080211342, 0x10000400008100404002080082410004480211242, 0x4028084210841, 0x4028104210841, 0x4028104210841, 0x4028084210841, 
    0x4028104210841, 0x4028084210841, 0x4028104210841, 0x4028104210841, 0x4028404210841, 0x3cc007a730079bcc0079bcc0798f307983cc1e603cc003db3000f6cc003cc1e60f308118001e610608e85, 
    0x3cdc7ae3d0000f305b207987980799e603cc7983cda947981e60b640003cc445b5285b20001e607987485, 0x4201810210841, 0x4021410210841, 0x42041084210c0, 0x601410210841, 0x7b660008118003ea600f33cc00f33cc0799e65b235740e6007e3f03cdab9f8f303cc0f4e60079844084, 
    0x40480884210c0, 0x773597cc4d1ced65ee6b2f735940ee6d04d6500ee729b59403b9ca7195e251d4d859400773594773597c11ff94003b9aca773597b9ca6d65003ba23d59400ee88f5650007753616500773770d65007735b2bbf314b263735a2e6b283b9ad8e6b2bf54fcbc4683b9ad1735b6755ee09, 0x40480884210c0, 0x20008800210100404001008800201008040201342, 79268187015233, 88064280037441, 
    72671117248577, 0x4202310c611c0, 0x601404210841, 0x601404210841, 0x4206110c611c0, 0x602404210841, 
    0x3cc1e60f307983cc1e6001ed98002046000fa9803cc324f3cc0799e607999278f303cc0f33cc079844084, 0x42042108411c0, 0x42040908411c0, 0x42042108411c0, 0x42041108411c0, 0x41844108413c0, 
    0x41044108413c0, 0x40844108413c0, 0x601404210841, 0x601404210841, 0x601404210841, 0x41844108413c0, 
    0x40244108413c0, 0x40844108413c0, 0x40444108413c0, 0x601404210841, 0x601404210841, 0x54a011088100204004042100808408100209742, 
    0x24150e29e679800f33cc7987981e61e601e679803cd20903ccf301e607a10480f379800f33cc079fdc084, 0x1e6387a9e67980f303cc7987981e61e601e679803cd20903ccf301e681210480f379800f708c079fdc084, 0x100024000881002040040c0100818008100219742, 0x440011088100204004042100808408100209742, 0x24132829e63cc00f33cc7987981e61e601e679803cd20903ccf301e607a10480f379800f33cc079fdc084, 0x408011288100204004042100808408100209742, 
    0x442011088100204004042100808408100209742, 0x102300010230008119a9a2b83cc1e601e76c83cd2fc7981e60b640003cc445ad905b20001e607987485, 0x608084210841, 0x3cd4e200016c800097e07987981e61e601e67983cd2fc7981e60b652fc3cc445ad905b2b641e607987485, 0x608084210841, 0x608084210841, 
    0x608084210841, 0x608084210841, 0xa0818c2118c1, 0x2100084004020800804020100804008100205342, 0x608084210841, 0x1e6003cde6003db3001e7dee18002046000fa9803cc3bcd3cc0799e60799de68f303cc0f33cc079844084, 
    0x4081000013feca0004800000004204010008000100020000800080000800200000100000081001ce08080008000080010000001000839c1000801000004002000004010212ae46, 0x10080000103ffe00080800000080200010008000100020000800080000800200000100001001001cfa0080008000080010000020000839f4000801000004002000004010212ae46, 0x1e600007987981e60f307987981e61e603cc79803ccf300f33cc01e61e679800f4e6003ccf3007b6a3604, 0x1e600007987980f30f307987981e61e603cc79803ccf300f33cc01e61e679800f4e6003ccf3007b6a3604, 0x100008001000080004000400004000410008000100020000800080000800200000100000081000ca0808004800008001400000100081941000809000004002800004090a30ae46, 0x1000008010000080080000400080000410008000100020000800080000800200000100001001001cfa0080008000080010000020000839f4000801000004002000004010a32ae46, 
    0x10002400090100404004080100810008100211742, 0x3cc0079bcc007b660044587980799e603cc79803cd5d503cde601e607a2ea80f3f3000f33cc07a774084, 0x10002400090100404004080100810008100211742, 0x10080400810100404004080100810008100211342, 0x3cd5d503cde601e6079f987980799e603cc79803cd5d503cde601e607a2ea80f3f3000f33cc07a774084, 0x10080400810100404004080100810008100211342, 
    0x800400002000200001002000004004080008000040020000400080000800200000800650400400000204001800008000a00ca080040000040020300000200140000403061f3846, 0x800040000400020004000200008000408000800004002000040008000080020000080065480040000c004001800008000a00ca900040001800020300000200140000403061f3846, 0x10008400210100404004080100810008100211342, 0x77447ab2f73594773597b9ad173597b9acaee6b2f7acc994000ef599336e6b287735cf9aca7735a2e6b28ee6b639aca1dcd73e6b281dcdda48e893466b36e6b36e6b280ee6d04da09aca03b9acdb9e744744949cd6c735940ee6b2f735a2e88f565001dcd82cd6503bb899508e9208, 0x10008400210100404004080100810008100211342, 0x800804003c080100000400000200401000080004003e00000001800000006000000020000c003c0008000200044000000040001000400012001e0008800000008001000092ae47, 
    0x608084210841, 0x608084210841, 0x608084210841, 0x608084210841, 0x608084210841, 0xa0818c2118c1, 
    0x608084210841, 0x608084210841, 0x608084210841, 0x608084210841, 0x608404210841, 0x1e600007987980f30f307987981e61e616c879803ccf300f33cc01e61e679800f4e6003ccf3007b6a3604, 
    0x10002400090100404004080100810008100211742, 0x10080400810100404004080100810008100211342, 0x10008400210100104004080100810008100211342, 0xa024084210c0, 0x42042108411c0, 0x42040908411c0, 
    0x42042108411c0, 0x42041108411c0, 0x2004080080404010100402080080400810020d342, 0x2014080100404010100402080080400810020d342, 0x2012080080404010100402080080400810020d342, 0x601410210841, 
    0x601410210841, 0x601410210841, 0x20080800804080102004020800804008100215342, 0x20002800084080102004020800804008100215742, 0x20020800804080102004020800804008100215342, 0x20008800204080102004020800804008100215342, 
    0x601410210841, 0x601410210841, 0xa024084210c0, 0x20100044008002200081008040201008040201342, 565252326492225, 72671117248577, 
    72671117248577, 72671117248577, 0x1100044010100404001008800201008040201342, 283777349781569, 0x3cc0079bcc007b660044587980799e603cc798408f43503cde63ea607b21a80f3f3000f33cc07a774084, 0x3cf43503cde601e6079f987980799e603cc798408f43503cde63ea607b21a80f3f3000f33cc07a774084, 
    0x8100200010100404008040801008008200209342, 72671117248577, 72671117248577, 72671117248577, 72671117248577]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_4 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨1, 0, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x40281042210c0, 0x40884108213c0, 0x40281042210c0, 0x40884108213c0, 0x40414084210c0, 0x42020884210c0, 
    0x42020884210c0, 0x42020884210c0, 0xa080884210c0, 0x100d080004004200010010800000102000100d0000440000001000100000c0100000500d080680004000810010002000102002000800040002000100004000080004000400061ff246, 0x100d080000004200010000800000102000100d0000440000001000100000c0000000500d080680004000810000002000102002000800040002000100004000080004000400061ff246, 0x42042108211c0, 
    0xa081084210c0, 0x6081042210c0, 0x6081042210c0, 0xa024084210c0, 0xa024084210c0, 0xa024084210c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_5 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨1, 0, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x42108042210c0, 0x42101108211c0, 0x100000004400000005000000024000000028000d656080000040800002020800000000800d65600800100004000200004000801acac0040000800041acac00400008000400421f5e46, 0x4201210a611c0, 0x40482118613c0, 0x4202310c611c0, 
    0x40282142252c1, 291388038583232, 286989992072128, 0x20001800060100800202010080401008040203342, 0x404340c2218c1, 80268920754624, 
    0xafb2bb0000002becaec00000059335b0000002becaec0000001853d30000000206fc40567f60159fd8159fd800567f6567f60159fd8159fd80159fd8567f60159fd8159fd800567f600acfec08c97c51affb0159fd80567f600acfec2b3fb0159fd80159fd80002b3fc59fd82b3fe8c72339715a0033fb0000056aa9fb0000159fd800acfec15a2b73ab00015a0033fb00000567f6031530a0da4a, 284790968816576, 291388038583232, 291388038583232, 291388038583232, 568464985691072, 
    0x40224042210c1, 0x40824142210c1, 0x1040041020010800202010080401008040203342, 0x402140c6310c0, 0x40414084210c0, 0x402140c6310c0, 
    0x40414084210c0, 0x420408c6310c0, 0x1000000404000000410000002040000004008004000008010000040020000080020008080e04020083014040002000000808001c0a00040000800040408000200008000404021f7a46, 0x402808c6310c0, 0x40281042210c0, 0x40881108211c0, 
    0x41badc88282e33a5602b3fb0159fd8adabbec0000002b4517f60000b7ceaeb3fb0002b3fb002b3fb02b3fb00acfec0acfec0159fd82b3fb002b3fb0acfec00567f62b3fb000567f6acfec000acfec0000568213fb000015a02e7f6000056800cfec000015a131fd8000567f759fd800015a0034160927fd80acfec0567f60159fd802b3fb02b3fb0567f600568adceac0000567f60ad15ba2d595cae64b, 0x200028000a0100024002002080080804020100f43, 0x40480884210c0, 0x40881108211c0, 79336906559681, 0x6081042210c1, 
    0x4201390e711c0, 0x20008800208008200a04020100801008040205342, 0x1100044008008201a04020100801008040205342, 300184131605440, 286989992072128, 581659125093312, 
    0x30000c020008804004020100801008040205342, 0xa014082210c1, 284778083520960, 0x8008200220008800804020100801008040205342, 284790968816576, 291388038583232, 
    0xe0340c2218c1, 0xa034082210c1, 0x2100084001008044004020100801008040205342, 0x6024042210c0, 0x420409ce711c0, 0xeea6c2ca0007823ff2800eea6c2ca000ef599328001e08ffca077360b359403b9ca6d6507735cf9aca0773770d6500ee6b9f3595ebbd15a67b66f7396b7a22cd653b9acbdcd6503b9acbdcda09c3933f9b51cf41d65000eee25d9401dcd651dcd66dd4d8594003b9acbeb8f0f08, 
    0x1caca80000000a0000000a80000000a0001caca40000080900000040200000008200008000004008000004040000020080000040080e565002000504004000200004000800043f7a47, 0xa024084210c0, 0x6081042210c0, 0x500014000900804004002100080804020100f43, 317213676540352, 283846069326017, 
    0x8008000004020000010080000080200008000000404000001010000002080000003bbbdddde80080040201000000808040241bbbd0040000800020002400080000400400021f3246, 0x800000402000000404000002004000004080008000080020000400080000800200018000e0006000300004000200040000800100a00040000800041008000200008000404021f7a46]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_6 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x40884108213c0, 0xa024084210c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_7 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨1, 1, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x42020108211c0, 0x40224042210c1, 0x40224042210c1, 0x42020108211c0, 0x42021108211c0, 0x42021108211c0, 
    0x42022108211c0, 0x42023108211c0, 0x40824108213c0, 0x40224042210c1, 0x40224042210c1, 0x40224042210c1, 
    0x40824142210c1, 0x40224108213c0, 0x40824108213c0, 0x40824108213c0, 0x40824108213c0, 0x40224042210c1, 
    0x40224042210c1, 0x40224042210c1, 0x40224042210c1, 0x40224042210c1, 0x40824142210c1, 0x40824142210c1, 
    0x42040108411c0, 0x402340c2218c1, 0x402340c2218c1, 0x404340c2218c1, 0x42042108411c0, 0x42040108411c0, 
    0x3cde600f379800f4e6007980003cde60079f9800f31e603cc7980f307987980799e603cc798079c0e1c4, 0x4100104004000104002020080404008100205342, 317209381966272, 317213676933568, 317209381966272, 317211529449920, 
    317209381966272, 317213676933568, 0x40281042210c1, 0x40281042210c1, 0x40281042210c1, 0x40282142252c1, 
    0x40282142252c1, 0x40284042210c1, 0x20001800060080042002010080401008040213342, 0x40284042210c1, 0x404818c2218c1, 0x40281042210c1, 
    0x40885142253c1, 0x10000402408100404002080082410004400211242, 0x10000400008100404002080082410004400211242, 317209381966272, 317213676933568, 317209381966272, 
    0x10000402010100404002080080410008400211342, 0x406810c2218c1, 0x42020908211c0, 0x42022108211c0, 0x41024108213c0, 0x40424108213c0, 
    0xa034082210c1, 0xa034082210c1, 0x6024042210c1, 317211529449920, 317217971900864, 0x6081042210c1, 
    0x6084042210c1, 0x6084042210c1, 0xa080882210c1, 317213676933568, 0xe0808c2218c1, 0xa014084210c0, 
    0xa024084210c0, 0x6081042010c0, 0x80080000040200000400800000802000080000004200000010100000008400000029a004d00008003000020001000600004009a000040040000020820000200400000400221f3846, 0x80080000040200000400800000802000080004d00200003000100001000400004009a004d00008003000020001000600004009a000040040000020820000200400000400221f3846, 317209381966272, 317213676933568, 
    0x798f31e60f300798f379f98007b660079f9801e6003db3001e7e6003ccf344587983cc0f30f30868c5]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_8 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ true 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x4021404210841, 316730754998593, 0x8828084410c0, 0x4022404210841, 0x404240c2318c1, 0x4022404210841, 
    0x404240c2318c1, 0x4022404210841, 0x42028084410c0, 0x500014000412090488012201002008080203742, 0x8100201008100204008040201002008080209342, 563534622888640, 
    581126808933056, 581126808933056, 0x1d0b0800000082000000208000500420001d0b00004100000011401000008008000048000e8582000020004000001004000800008000040020000100040000080040000400021ff246, 0x2100104004000100008020201802004080205242, 563534622888640, 0x9402040081100244008048201002008080209742, 
    565733646144192, 563534622888640, 567932669399744, 0x10000404010100404008080201002008080211342, 0x500014021100044001008800202008080201342, 0x4100104021008040201008800202008080201342, 
    567519937302720, 708807600902848, 0x80800000202000000108000000820000a090800004002000000108000000820000800050482000040001000001008000200008000040020000100040000080040000400021ff246, 0x4100104004020100810020402002008080205342, 0x4100104004002100090020402002008080205742, 0x4100104004020102010020402002008080205342, 
    0x4100104004008100210020402002008080205342, 565733646144192, 581126808933056, 567932669399744, 0x10002400090100404010080082002008080211742, 581126808933056, 
    567932669399744, 0x2010080802000080020010804402004080203242, 0x40424084410c0, 0x8040402008040401020080806002004080219242, 0x4000100804000100020020804002008080205342, 0x6010180802000100020020804802004080205242, 
    0x4020100804020100820020804002008080205342, 0x420010804010100820020804002008080207342, 0x4008100204020104020020804002008080205342, 0x2010100402010100820020804802004080207242, 0x10020400804080100820020804002008080215342, 0x4020100804020100820020804002008080205342, 
    0x2010100402010100820020804802004080207242, 0x6010180802030100c20020804802004080207242, 0x42021084410c0, 0x6040a0210841, 0x80800000202000000108000000820000b0b0585804000400010000010000802000800058582000040001000001008000200008000040020000100040000080040000400021ff246, 0x4205104a411c0, 
    0x20008800220008200208040201002008080209342, 0xa024084410c0, 0x8040402008040401020080806002004080219242, 0x100000004400000005000000024000000040800400000801000004002000008002001c00a0004000080004400800020000800048008e0042000b0014400020000000880004003f7a47, 0xa024084410c0, 0x8000200008040202020040805002004080209242, 
    0x80004000180406020200c0807002004080219242, 0x80c04030180406020200c0807002004080219242, 0x773597cc4d1ced65ee6b2f735940ee6d04d6500ee729b59403b9ca7195e251d4d859400773594773597c11ff94003b9aca773597b9ca6d65003ba23d59400ee88f5650007753616500773770d6500950326a2a59c25b54000ee6b29ebbd0280003f54fcbc468ee6b2f735b6755ee09, 0x401010080804020102004080500200408020d242, 0x40480842210c1, 0x404810c2318c1, 
    0x40480842210c1, 0x8488210412c0, 0x4028104210841, 0x567f602ba0ff619fd80acfec0567f60000ad0019fd800159fdd67f60000ad0019fd80002b40067f6d83e7057d95d80000015f65760000002b3fb00acfec05be756000000567f600acfec01b07ce02b3fb6d793580000005be75602b3fb6d793580acfec0567f600000016f9d580acfec000acfec00159fdab3fb000567f6159fd800acfeeb3fb000159fd959fd80159fd8159fd800567f61889e2551a4a, 0x4088084242141, 0x2010080410040402020080806002004080213242, 
    0x40a0102010080402820080804002008080215342, 0x10080402010080402020080804002008080211342, 0x8488210412c0, 0x801020040804040102008080600200408021b242, 0x8040201008040401020080806002004080219242, 0x8040201008040401020080806002004080219242, 
    0x2001080082010080420010804402004080203242, 0x2001080082010080420010804402004080203242, 0x20008800220100044001008040202008080201342, 0x10080400810100404004080100802008080211342, 0x408010202100044001008040202008080201342, 0x94a8214412c0, 
    581126808933056, 581126808933056, 0x2000880022010000c000201008042008080201342, 0x40480842210c1, 0x404818c2318c1, 0x8488210412c0, 
    0x4088404242341, 0x4088084242141, 0x6000180c00010000820000804002004080201242, 0x8828084410c0, 0x8818042410c0, 0x2010080800010000420000804002004080201242, 
    0x6010180800010000820000804002004080201242, 0x9028084410c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_0 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42010842210c0, 0x42010842210c0, 0x42030846310c0, 0x42030846310c0, 0x40480842210c0, 317209643852097, 
    317209643852097, 317209643852097, 0x40680846310c0, 317209643852097, 317209643852097, 0x42020884210c0, 
    0x42020884210c0, 0x42020884210c0, 0x40480884210c0, 0x40480884210c0, 0x40480884210c0, 0x40480884210c0, 
    0x40480884210c0, 0x40210a10212c0, 316934765945153, 316934765945153, 316934765945153, 0x3cc0002d9000222c0003cc0f3097e0001e6f3008119e607983cc0f31ab2600f33ea6003cc0f307b6a0d84, 
    0x40480a10212c0, 0x40480a10212c0, 0x20004800208001040048040407008004040209242, 316934765945153]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_1 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_2 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42010842210c0, 0x40480842210c0, 0x42020884210c0, 0x40480884210c0, 0x40480884210c0, 0x40480884210c0, 
    0x40480884210c0, 0x42010908211c0, 0x4028404242341, 0x4202090c611c0, 0x40210a10212c0, 0x40480a10212c0, 
    0x40890a12613c0, 316943355879745, 316730754998593, 316730754998593, 0x40480a10212c0, 0x40890a12613c0, 
    316943355879745, 316943355879745]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_3 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x4210084242141, 0x42010842210c0, 0x40480842210c0, 0x40480842210c0, 0x40884852613c0, 317211791335745, 
    317211791335745, 317211791335745, 0x42021084210c0, 0x40481084210c0, 0x20100800208008200201008040201008040201342, 0x40481084210c0, 
    0x42042108411c0, 0x4202310c611c0, 0x42042108411c0, 0x567f600000057d95d80000015f65760000002c99ad80000015f65760000000c29e9800000010380d426a26ee9580ad0019fdd67f60000acfec00acfecacff167f600000159fd80acfeeb3fb0acfeeba26ee9833fb0159fd80567f600acfec2b3fb00acfec0159fd800159fd959fd82b40079b5d32b159fd959fd800056d5df60000159fd800acfec567f6002b3fb0567f759fd8000567f602beb143504a, 0x8000000000000020200000000000000808000000000000010200000000000000808000000000000004200000000000000808000000000000001200000000000000014000000068b520b1004000000008000004000000000010000040000000008000004000000000000010100000000001000000400000008000000004000000000400000040000068b520b100100000000800000002000000001000000100000000800000000800000000001000100000000100000000200000800000000002000000040000d16a4162000020000002000000000020000000020000020000000004000000200000000008000020000000000800000800000000002000002000002000000000020010000120fe7fd7f9fb44e, 0x20010802010080400402080080402008080213342, 
    0x402818c6310c0, 0x500014002002800084002100082010080402743, 0x100000040400000041000000404000000410000c000400010001000020004000080008000c0000800100004000200004000800100800040000800041008000400008000404021f5e46, 0x40814a12613c0, 0x40884210413c0, 0x84000000084000000440000000440010000c004400010001000020024000080008000c004080010000400020020400080018080004008080004180000040080000040e025f5e46, 
    300169428214081, 316936913428801, 0x200020800a0002800088002200082010080402743, 0x7735940003d77a050000f5de8140001faa3b50000f5de81400006c0ced39dc8db25fd77a050000f047fe5000773595dcd65f047fe8b9ad00e4438a646c73597b9aca773597b9aca00077acc99b735c47221b6694d6503b9ad8e6b639acbdcd651dcd66dcd650ee6b639acc2729d908, 0x3cc00088b000222c0003b0d34627bcc01e610231e63958bc600088b03cdcac4ff303cc0f300f379844084, 0x7735940003d77a050000f5de8140001faa3b50000f5de81400006c0ced39dc8db25fd77a06dcd651dcd6c735940001dcd65f047fe8b9ad00e4438a646c73597b9aca773597b9aca00077acc99b735c47221b6694d6503b9ad9047fe5001dcd651dcd66dcd650ee6b639acc2729d908, 
    0x40484210212c0, 0x40884210413c0, 0x100008685c00021a0100000000c00021a110d0000040200000030d0000040100000050d0000040040000030000000443400000408008680020001000040086800040008000401f3e47, 0x40414210212c0, 0x20020800804020102010020402004008100205342, 0x40884210413c0, 
    0x20020804804020102010020402004008100205342, 0x1000a4000000084000000a200000008200100000004400000005000000044000000050c0a0004000080004040a000400008000408008600008001000040002000040008000403f5e47, 316730754998593]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_4 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42031046310c0, 0x42021084210c0, 0x42021084210c0, 0x40481084210c0, 0x40481084210c0, 0x40481084210c0, 
    0x40481084210c0, 0x4202110c611c0, 0x500014001004040101008800201008040201342, 0x7b660008118003ea6001e60f301e63cc0f303ea617140e6007a7303ccb89f8f303cc0f4e60079844084, 0x4100104001004040101008800201008040201342]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_5 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [317213938819521, 0x40481084210c0, 0x7735940ee6d04d6503b9b4135940773770d6500773d0759401dce536b4092272436b2f735a2e6b281dcd73e6b2f73594ee6b45cd6500eecc0afb997b9ca6d650077359c61c46f7536165001dcd65f17d6ce2abdcd82cd6507735cf9aca0ee6c5205f20ee6ee1aca03baaa1095e3588, 0x3cc007a730079bcc0079bcc0798f307983cc1e6003cc1e60f4e6003cc1e6f30079bcc01e6f3007ab3e104, 0x900024004004800104002100082020080406f43, 0x7735940003d77a050000f5de8140001faa3b50000430e234000059682fee6c95141540003d77a0500007ea8ed400041314cf00007aef4100db892e6b2f73595dcd66dcd653b9acbdcd653b9ad1735b1d195e251cd651dcd65ee6b6b0e251d4d859400773594773597ba9b2d9a9e308, 
    0x40210a10212c0, 0x800000000020000020000000000800000800000000010000020000000000800000800000000008000020000000000100000800000000001000020000000000010000000040006134208000000040000800000000040000004000000001000000400000000040000004000000001000000000200000004000020400000000040000100000400000006100208010000000080000000200000002000000010000000080000000100000000100000002000000020000000020000000000008000200000004000000c268410000002000000800000000002000020000000002000000000400000080000200000000002000309a104000000800000000100000002000008000000000020000000100fe7fdffbe344e, 0x40842218413c0, 0x40882210413c0, 0x40882210413c0, 0x40842218413c0, 
    0x40842218413c0, 0x40882210413c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_6 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_7 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x40281846310c0, 0x42021084210c0, 0x2100104008004400210001080082080080403243, 0x42010908211c0, 0x40484108213c0, 0x773597cc4d1ced65ee6b2f735940ee6d04d6500ee729b59403b9ca7195e251d4d859400773594773597c11ff94003b9aca773597b9ca6d65003ba23d59400ee88f5650007753616500773770d650077acca8734c6f76d6500ee729b597b9aca77394e32bc4df35a2e6b2f95ce9ee09, 
    0x8501042421c1, 0x8501042421c1, 0x8501042421c1, 0x4000004000000000100000100000000002000004000000000100000100000000001000004000000000020000100000000000200004000000000002000100000000000040006134200000000040000800000000040000004000000001000000400000000040000004000000001000004000000000004000020400000000040000100000400000006124208010000000080000000200000002000000010000000080000000100000000100000002000000020000000020000000000008000200000004000000c268410000002000000800000000002000020000000002000200000000000080000200000000002000309a100000000800000000100000002000008000000000020000000100fe7fdffbe344e, 0x2100084002010080408010201402004080203242, 316939060912577, 
    0x20100084002004100204001800082100080403243]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_8 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42012042610c0, 0x40482210612c0, 0x40482052612c0, 0x100000040400000041000000204000000208000d66508000000480000220080000001acca0004000080005acca00040000800040800d665008001000040002000040008000403f5e47, 0x2010080800010000420000804000004080201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_9 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_10 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42012042610c0, 0x42012042610c0, 0x40482210612c0, 0x40482210612c0, 0x42022084610c0, 0x4202210c611c0, 
    0x80808000000820000400080000404200000080040000200100000100080000800400800048482000020004000001004000800098900040008000100002000081040000400021ff246, 316943355879745, 316943355879745, 0x111600044580005b2001e679801e67980f33cde619f4a6600820b04464fa44f30408cf522c079844084, 0x7b660008118003ea6001e679801e67980f33cde617140e6007a7303cccf678f303cc0f522c079844084, 316943355879745, 
    316943355879745, 0x46a011088020200820042804008408100209742, 0xc06010180802020082006080400c00810020d342, 0x8060201008020200820040804008008100209342, 0x100e04030080202008200c080401800810021d342, 0x40482052612c0, 
    0x40482052612c0, 0x40a01040100204008200a0804014008100215342, 0x10080404010020400820080804010008100211342, 0x6000180c00010000820000804000004180201242, 0x6010180800010000820000804000004180201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_11 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_12 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x40234046310c0, 0x40234046310c0, 0x40234086310c0, 0x3cc0002d9000222c0003ea60f30079bcc001f5307983cc79800f3f338f41e6003cc7983cc01e67a059f04, 0x8001400088040401020001804080204010201242, 0x40424084210c0, 
    0x40484084210c0, 0x40c2410c613c0, 0x40414042210c0, 0x40414042210c0, 0x40434046310c0, 0x20004800120100800080402010082010080402743, 
    0x40414042210c0, 0x40484042210c0, 0x40414042210c0, 0x40414042210c0, 0x40434046310c0, 0x40424084210c0, 
    0x40424084210c0, 0x40484210212c0, 0x40484210212c0, 0x20004800208040041008040407008004040209242, 0x40424084210c0, 0x40484084210c0, 
    0x40c2410c613c0, 0x40c2410c613c0, 0x40c2410c613c0, 286974751809857, 0x40814042610c0, 0x40824084610c0, 
    0x890084242141, 0x8040402008040401020040806008004400219242, 0x8040402008040401020040806008004400219242, 0x240012008040809020001804021004400201242, 0x240012008040401020001804088004400201242, 0x1080042010040401020008804010008400201342]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_13 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x40a1414242b41, 0x4084410242341, 284791230702401, 291388300469057, 0x4081404242341, 0x4184410242341, 
    0x2005080044024000900200208808201108040a343, 0x2010080802000080020000804000004000201242, 0x6010180802000100020000804000004000201242, 0x102300010230008119cb629137d4c0f6cd02ad4c396c8d01e6b641e65975cdf37d4c0f6ccf37af0c084, 0x102300010230008119cb629137d4c0f6cd02ad4c396c8d01e6b641e65975cdf37d4c0f6ccf37af0c084, 0x41001044024000902000280008210008040a343, 
    0x41001040204008102000280008210008040a343, 0x7a73000f4e6003d399ac2660d73001e9cc1e63cc1ebc130007d4c1e61ac190f3f3001e9cc00798442c4, 0x40002018000603020000804018004600201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_14 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x10002400090080402020002804000408010201742, 0x40414042210c0, 0x40424084210c0, 0x40414042210c0, 0x40484042210c0, 0x40414042210c0, 
    0x40424084210c0, 0x40484108213c0, 0x4042410c613c0, 0x40484210212c0, 0x40414042210c0, 0x40424084210c0, 
    0x40484084210c0, 0x40c2410c613c0, 0x40814042610c0, 0x40414042210c0, 0x40414042210c0, 0x8000200008040202020000804000004000201242, 
    0x8000400018040602020000804000004000201242, 0x40814042610c0, 0x40814042610c0, 0x40824084610c0, 0x4082410c613c0, 0x20008804001080042001008040201008040201342, 
    0x20020804001080042004028100805008100215342, 0x80c04030180406020200c0807018004600219242, 0x2010080410040402020080806002004080213242, 0x8040001008080202020000804008008200201342, 0x8040001000080202020000804008008200201342, 0x40001008040202020000804008004200201242, 
    0x440011020010800080402010082010080402743, 0x480012010080402020002804010008400201742, 0x80802010080402020000804010008400201342, 0x7a730007a73003d3998d434c0f303cc00f4e63cc1eace30007d4c1e61ab9f8f303cc0f4e60079844084, 0x1080042010080402020008804010008400201342, 0x40002018040602020000804018004600201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_9_15 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x4024410242341, 0x4028404242341, 0x8d04242433c1, 291388300469057, 291388300469057, 0x4081404242341, 
    0x8504242433c1, 286990253958081, 0x40414042423c1, 0x20004800120080012000402010082010080412f43, 0x8d04242433c1, 291388300469057, 
    0x4081404242341, 0x4084410242341, 0x40a1414242b41, 0x8d04242433c1, 291388300469057, 0x3cc003db30007d4c0020094d4a0f31e603cc1e61e635283cc1e60f30798f5d90f303cc1e60f307a7742c4, 
    0x8504242433c1, 0x40444102423c1, 0x20008800220080012002402080082012080413743, 427727809426369, 0x4081404242341, 0x2010100402010100820030804802004180207242, 
    0x2010100402010100820030804802004180207242, 0x6010180802030100c20030804c06004180207242, 0x401010080804020102004080500400410020d242, 0x2080082002000000420000804002008080201342]) (b := []) (by decide) ?_
  decide +kernel

private theorem tv_b3_9 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ true 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 0) (rem' := 104) (cur' := ⟨3, 127, ⟨2, [], 0, [0, 1]⟩⟩) (prev' := [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [movesAllowed, moves12, moves16, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_b3_9_0
  · exact tv_b3_9_1
  · exact tv_b3_9_2
  · exact tv_b3_9_3
  · exact tv_b3_9_4
  · exact tv_b3_9_5
  · exact tv_b3_9_6
  · exact tv_b3_9_7
  · exact tv_b3_9_8
  · exact tv_b3_9_9
  · exact tv_b3_9_10
  · exact tv_b3_9_11
  · exact tv_b3_9_12
  · exact tv_b3_9_13
  · exact tv_b3_9_14
  · exact tv_b3_9_15

set_option maxRecDepth 200000 in
private theorem tv_b3_10_0 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 0, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_1 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 0, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x601404210841, 0xa014042210c1]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_2 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 1, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_3 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 1, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_4 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 0, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42021084410c0, 0x601404210841, 0xa034042318c1, 0x8828084410c0, 0x8828084410c0, 0x8828084410c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_5 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 0, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [581126808933056]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_6 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 1, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_7 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 1, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x602404210841]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_8 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 0, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x6010a0200841, 0x42041108411c0, 0x2100084002004080102010800404008100203b42, 0x1000080000080200010000800040c02000001000008008000040040000200040000200400008040002000105000200400020a00010000080200001000100000800800004004210d246, 0x42042108411c0, 0x2100084002110080402010800404008100203342, 
    0x2100084002110080402010800404008100203342, 0x2100084002110080402010800404008100203342, 0x40844108413c0, 0x220008c0204008102001080440200410020f242, 0x801008040204008102001080400400810020b342, 0x210010c0204008102001080440200410020f242, 
    0x201010040204008102001080440200410020b242, 0x2010080802000080020010804402004100203242, 0x10080402000080020010804004008100203342, 0x40844108413c0, 0x20010800402100080402010880404008100203342, 0x1010040402100080420010804004008100203342, 
    0x2010100402010080420010804402004100203242, 0x2010080402010080420010804004008100203342, 0x2010100402010080420010804402004100203242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_9 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 0, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x8040402008040401020040806002004100219242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_10 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 1, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42042108411c0, 0x4366e60f3079800f4e600f386ca0f4e6007981ea3671b287981e9cc00f30f300f30f300f3798079937084, 0x4000100804000100020020804004008100205342, 0x4002100084000100220020804004008100205342, 0x6010180802000100020010804802004100203242, 0x4100104004020104020020804004008100205342, 
    0xa034042318c1, 0x3cc001f5300079bcc01f5307983cde6007983cfcc01e6f30079bcc1e600f300f33cc03cc798079c0f604, 0x2010100402010100820010804802004100207242, 0x2001100042010100820010804802004100207242, 0x4020100804020100820020804004008100205342, 0x6001180082030100c20010804802004100207242, 
    0x2010100402010100820010804802004100207242, 0x6010180802030100c20010804802004100207242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_11 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 1, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42021084410c0, 316936913428801, 0x42021084410c0, 0x4205104a411c0, 0x42021084410c0, 0x42021084410c0, 
    316943355879745, 316943355879745, 0x35fe860008118003ea60d7f28f303cc0f4e6007b661afe6e6007a7303cc0f300f30f300f3798079844084, 0x7b660008118003ea60b89f8f303cc0f4e6007b6617140e6007a7303cc0f300f30f300f3798079844084, 0x42021084410c0, 0x4100104004008100208002200084020200805743, 
    0x7b660008118003ea60d7f93f943cc0f4e6007b661afe6e6007a7303cc0f300f30f300f3798079844084, 0xa024084410c0, 0x1caac800000082000000a08000000820001caac4000008810000000420000008020000008e5560002004500004000200004000808000040008000040040000200080000400025f7a46, 0xa024084410c0, 0xa024084410c0, 0x10040402010040401020080804004008100219342, 
    0x10002400090040401020080804004008100211742, 0x10080404010040401020080804004008100211342, 0x8004400208040401020040806002004100209242, 0x8040402008040401020040806002004100219242, 0x2014080100404010100400210008402080080c343, 0x2012080080404010100400210008402080080c343, 
    0x2004080080404010100400210008402080080c343, 0x10002400090080402020080804004008100211742, 0x10080404010080402020080804004008100211342, 0x10008400210080402020080804004008100211342, 0x10000400010080402020080804004008100211342, 0x10080402010080402020080804004008100211342, 
    0xa024084410c0, 0xa024084410c0, 0xa024084410c0, 0x8000200008040202020040805002004100209242, 0x10002400090080402020080804004008100211742, 0x10080404010080402020080804004008100211342, 
    0x10008400210080402020080804004008100211342, 0x80004000180406020200c0807002004100219242, 0x80c04030180406020200c0807002004100219242, 0x20002800084080102004002100084020800814743, 0x20080800804080102004002100084020800814343, 0x20020800804080102004002100084020800814343, 
    0x20008800204080102004002100084020800815743]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_12 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 0, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x1e601e6f300f30f300f6cc7981e61e601e679802d916d17e4bf02da2fc07980798f300f379807be58b84, 567932669399744, 567932669399744, 0x8140201008100204008040801004008100209342, 581126808933056, 581126808933056, 
    581126808933056, 0x8000200008040200020040804004008100209342, 0x773597cc4d1ced65ee6b2f735940ee6d04d6500ee729b59403b9ca7195e251d4d859400773594773597c11ff94003b9aca773597b9ca6d65003ba23d59400ee88f5650007753616500773770d65009597fcec34ce4cf94000ee729b6826b28077394e32bc644d65ee6b2f95ce9ee09, 0x401010080804020102004080500200410020d242, 0x8040201008040201020040804004008100209342, 0x8040201008040201020040804004008100209342, 
    0x8040201008040201020040804004008100209342, 0x8040201008008200220040804004008100209342]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_13 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 0, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0xa080842210c1, 0xa080842210c1, 0xa080802210c1, 0x2100084001008800201008040204008100201342, 0x2010080410040402020080806002004100213242, 0x40081002004020100a0002804004008100201742, 
    0x40101004004020100a0002804004008100201742, 0x40201008004020100a0002804004008100201742, 0x40201008004020100a0002804004008100201742, 0x40401010004022000a0002804004008100201742, 0x40801020004024000a0002804004008100201742, 0x880004383a00010000800000022000100000010403ba01dc00200040400000040000280000001201dc00080010000080010020000100100000800800004000800004000216ae46, 
    0x3cd8ae0f307980005b20f55f8f303cc1023000798111b7540f3798097e1f5300f30f300f3798079844084, 0x4273e60f3079800f4e60f55f8f303cc102300079bce184f3cc0799e7ed98f300f30f300f3798079844084, 567519937302720, 0x3d8774600f33cc003db3f615c1e63cc01e60f30b641ec3ab0007d4c1e600f300f33cc03cc798079844384, 0x8020400804001108060020804842004100205242, 0x2011000402010400a0001804202004100201242, 
    0x8428084410c0, 0x8428084410c0, 0x8428084410c0, 0x79f98f301e60079f9801e60f379807981e612fc0004bf000f6cc1e600798079bcc03cc7980798c3344]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_14 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 1, false⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x801020040804040102004080600200410020b242, 0x8040201008040401020040806002004100209242, 0x8040201008040401020040806002004100209242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_10_15 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 1, true⟩, none, none⟩ true 104 ⟨3, 129, ⟨2, [1], 1, []⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x608104210841, 0x608084210841, 0x1100044001100804001008040204008100201342, 0x8100201008100a04008040201004008100209342, 563534622888640, 581126808933056, 
    581126808933056, 0x1100044000300804000201008044008100201342, 0xa080842210c1, 0x30000c004001800042020080404008100205342, 0x1100044002008800202010080404008100203342, 0xa080882210c1, 
    0x8488210412c0, 286044960592064, 285976171909312, 317209643852097, 0x3d8eee0f30798002412105fc01e7e6002d90000f6ce1b283cc3cc1e7ed98f300f30f300f3798079a2a084, 317211321573697, 
    317211791335745, 0x8008000004020000010080000080200008000004004000010010000020080000021bbdb000400008000200420000800400005bbdbdded800080420010000080084002040113f3247, 0x3d96860f307980020460f6528f303cc10230007d5968ca507987983ea6f3f300f30f300f3798079844084, 0x3d78260f307980020460f55f8f303cc10230007987b6ca507987983ea6f3f300f30f300f3798079844084, 0x3cde6003d39801e7e6079800f379800f6cc007d3cd007d4c0007a73004bb3b79a0f379844581e6137085, 0x2010400403001040002010108c2004100201242, 
    0x1001040041100104001008040204008100201342, 0x10aac8506000800410000400020008000090a0c800000802000000048000008020000000885060002004100004000200004000808000040008000040040000200080000400025f7a46, 581126808933056, 0x6000180c00010000820000804002004100201242, 0x2010080800010000420000804002004100201242, 0x6010180800010000820000804002004100201242, 
    0x8428084410c0, 0x8428084410c0, 0x8428084410c0, 0x8428084410c0]) (b := []) (by decide) ?_
  decide +kernel

private theorem tv_b3_10 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ true 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 1) (rem' := 104) (cur' := ⟨3, 129, ⟨2, [1], 1, []⟩⟩) (prev' := [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [movesAllowed, moves12, moves16, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_b3_10_0
  · exact tv_b3_10_1
  · exact tv_b3_10_2
  · exact tv_b3_10_3
  · exact tv_b3_10_4
  · exact tv_b3_10_5
  · exact tv_b3_10_6
  · exact tv_b3_10_7
  · exact tv_b3_10_8
  · exact tv_b3_10_9
  · exact tv_b3_10_10
  · exact tv_b3_10_11
  · exact tv_b3_10_12
  · exact tv_b3_10_13
  · exact tv_b3_10_14
  · exact tv_b3_10_15

set_option maxRecDepth 200000 in
private theorem tv_b3_11_0 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_1 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_2 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42020884210c0, 387108089112897, 0xa080842210c0, 0xa080842210c0, 0xa080884210c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_3 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨0, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [317211791335745, 0x42011084210c0, 0x42021084210c0, 0x42021084210c0, 0xa081084210c0, 0xa081084210c0, 
    0xa081084210c0, 0x6081886310c0, 0xa081084210c0, 0xa081084210c0, 0x7aef40a0001ebbd0280007aef40a0000861c4680000b2d05fdd3af41eb729ae7713b5e837250001dcd65ee6b3704862e535ce6b36ea6cf5ca69fc8967729b5e6b287735b1cd653b9acbdcd68bb89dae536bcd651dcd657735b1cd66dd4d9eb94d739aca3b9acdb9acbeb7fefc8, 0x100008000403c200000020800000202000000808000403c201e000100010400000100001080000010201e00080001000080010000200008403c000810000004000040004000212ae46, 
    0x40800000102000000408000000420000100000009000000088000000408000000400100000b9d000008100000040200000040100000801001ce800800080000800100008012ae47, 0x80080000200200000400800000802000080004d00200002000100001000400004009a004d00008002000020001000400004009a000040008000100020000200400000400221ff846, 286974751809857, 291372798320961, 286974751809857, 291372798320961, 
    286974751809857, 291372798320961, 0x4274139079f9801e60f3f3000222c0004bf00012fd6c87981e60f307983db384e41e60f307983cc1f5045, 291372798320961, 300169428214081, 300169428214081, 
    0x798f3f300f30079902300012fc00088b0000f307983db3001e607983d39fd4c3cc1e607987983d90c5, 0x79f98f307980079fa7300012fc00088b0000f307983db3001e607983d39fd4c3cc1e607987983d90c5, 387374377085249, 387099499178305, 316936913428801, 0x2100084010000002010000402002008080201342]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_4 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0xe081046310c0, 0x42021084210c0, 0x42021084210c0, 0x42021084210c0, 0xa081084210c0, 0xa081084210c0, 
    0xa081084210c0, 0xa081084210c0, 0xa081084210c0]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_5 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42031042110c0, 0x6081042110c0, 317213938819521, 0x42021084210c0, 0xa081084210c0, 0xa081084210c0, 
    0x6081042110c0, 0x79a083d90a806210da09aca07735cf9aca3b9acaee6b2f735cf9ca6d65001dd4d85940077536165000eee25d9400775361650001e4705800c0a39ae7cd6501dcd6c73597b9aca3b9acdb9b413594077acca8741001bc6ad8e6b2f73594ee6b2f735943b9ad8e6b36e6b2fec68cb189, 0x79a083d90a806210da09b41359403b9ca6d65000ee6b2f735cf9ca6d65001dd4d85940077536165000eee25d9400775361650001e4705800c0a39ae7cd6502540be40003b9aca3b9acdb9b413594077acca8741001bc6ad8e6b2f73594ee6b2f735943b9ad8e6b36e6b2fec68cb189, 0x4415c89d41e63cc1e67a73000f6cc003db300041013a87981e60799e603db388275f300f37981e6120405, 387101646662081]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_6 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42031042110c0, 317218233786689, 0x42021084210c0, 0x42021084210c0, 0x42021084210c0, 0xa081084210c0, 
    0xa081084210c0, 0x20100044008008200201008040201008040201342, 0x7b660008118003ea60f6528f303cc10237987987b6ca507987983ea7026528f6cfcc0f3079879844084, 0xa081084210c0, 0xa081084210c0, 0x3d78260f307980020460f55f8f303cc10230007987b6ca507987983ea7025d90f6cc000f3079879844084, 
    0x3d3b66001ed98002046001ee4e407b84600799e9ccf307981e60b64f303db384e40f504607981e60fa485, 0x80080000040200000800800000802000100800040000800021000000404020000408000cd002000100004000008004000900190000040200000021800000401000000400121f3e46, 387108089112897, 316943355879745, 387108089112897, 316943355879745, 
    0x7b660008118003ea60b89f8f303cc0f4e6007b6617140e6007a7303ccb89f8f303cc0f4e60079844084, 0x7b660008118003ea60b89f8f303cc0f4e6007b6617140e6007a7303ccb89f8f303cc0f4e60079844084, 0x7b660008118003ea61ab9f8f303cc10416007b6635740e6007a73222dab9f8f6cfcc0f4e60079844084]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_7 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨1, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42021084210c0, 0x42021084210c0, 0x42021084210c0, 0x6081886310c0, 0xa081084210c0, 0xa081084210c0, 
    0x2413e601e679800f4e6079800f4e6000f4e6007bc12007b660007a73003db348240f33cc07981e6137085, 0xa081084210c0, 0xa081084210c0, 0x3cde6003d39801e7e6079800f379800f6cc007c3aa007d4c0007a73003db357540f379807981e6137085, 0x42042108411c0, 0x100008000080020080000200000800210000000840000004100000040400000040001000008000800040800000400008000401008000008000200080004000080014040a9304e47, 
    0x200080020001000000400800008002010000001040000010100000020400000040002000010200000100004000200080000402008100020001000040000020080018000ca74f847, 387101646662081, 316939060912577, 0x7b660008118003ea60d7f93f943cc0f4e6007b661afe6e6007a7303ccd7f28f303cc0f4e60079844084, 0x7b660008118003ea60d7f93f943cc0f4e6007b661afe6e6007a7303ccd7f28f303cc0f4e60079844084, 0x4273e60f3079800f4e6079800f4e6000f4e6007f320007b66000b640003db384e40f4e6007981e6137085, 
    0x3cde600f379800f4e60e7a33ce0f31e61e601e7e61cf39e601e6f303cce79c0f30f300f4e60079937084]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_8 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x42022084210c0, 387108089112897, 0x7b660008118003ea60b89ff9803cde61e601e7e617140e6007a7303ccb89f8f303cc0f4e60079844084, 0x42032046310c0, 0x1000000404000000410000004040000004100a0040000080040000a002000008002008000e00008001000040002000040008001c0a0004000080004040a000400008000404021f5e46, 0xa082084a10c0, 
    0x20002800088002200880402010084020100804743, 0x2010080800010000420000804000004000201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_9 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_10 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x500014008002201880402010084020100804743, 0x100008000403c200000020800000202000000800080403c0080000100400400000400001080000010201e00080001000080010000200008403c000810000004000040004000212ae46, 0x6000180c00010000820000804000004000201242, 0x6010180800010000820000804000004000201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_11 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨2, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_12 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x6034086310c0, 0x500014001040041001008800201008010201342, 0x6024042110c0, 0x240012008040401020001804080204010201242, 0x6034042110c0, 0xa024084210c0, 
    0xa024084210c0, 0xa024084210c0, 0xa084084210c0, 0x900024020002804000402010084020100804743, 0xa014042210c0, 0xa084042210c0, 
    0xa024084210c0, 0x890084242141, 0xa024084210c0, 0xa024084210c0, 0xa024084210c0, 0xa014084210c0, 
    0xa024084210c0, 0xa024084210c0, 0xa084084210c0, 316814106431680, 286974751809857, 0x4040101008040201020040804004008100209342, 
    0x4002100088040201020040804004008100209742, 0x201010040204008102001080440200418020b242, 0x80022000a0002800800402010084020100804743, 0x10002400090040401020080804010008400211742, 0x10080404010040401020080804010008400211342, 0x10080404010040401020080804010008400211342, 
    0x8004400208040801020040804020004400209242, 0x8004400208040041020040804020004400209242, 0x8004400208040401020040806008004400209242, 0x8040402008040401020040806008004400219242, 0x8040402008040401020040806008004400219242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_13 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 0, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [300184393491265, 581659370218305, 0x4101404242341, 0x41a1414242b41, 0x41224182433c1, 0x4104410242341, 
    300184393491265, 300184393491265, 581659370218305, 581659370218305, 0x40a1414242b41, 0x4084410242341, 
    0x40a1414242b41, 0x40a1414242b41, 284791230702401, 0x4021404242341, 0x4021414242b41, 0x41a1414242b41, 
    0x4184410242341, 0x4041414242bc1, 427727809426369, 0x2010080802000080020010804402004080203242, 0x6010180802000100020010804802004100203242, 0x80002010000402020000804000008000201342, 
    0x102300020460008119ac79e13f3001e9cc1e63cc1e6c5700012fc1e60f35b2f300799e601e67984bc44, 0x42001040204008102000280008410010080e343, 0x2080082010080002020000804002008080201342, 0x40002018000603020000804000004000201242]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_14 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x6034042110c0, 0x6034042110c0, 0x4200108140801020200a2804014408010215742, 0x480012010080402020002804000408010201742, 0xa024084210c0, 0xa084042210c0, 
    0xa024084210c0, 0xa024084210c0, 0xa024084210c0, 0x7b660008118003ea60f6564c003cfccf37b66007b6ca507987983ea7026528f6cfcc0f3079879844084, 0xa024084210c0, 0xa024084210c0, 
    0xa024084210c0, 0xa084084210c0, 316814106431680, 0x2010080410040402020080806002004080213242, 0x110080400028000a000201008041008040201342, 0x1100804001080042001008040201008040201342, 
    316814106431680, 0xa024084210c0, 0x40001008040202020000804000004000201242, 0x40002018040602020000804000004000201242, 0x14020400a0028800801002040084008100805743, 0x408010220020801008002200084002100804343, 
    0x8000200000080202020040804008008200209342, 0x8000200008040202020040805008004200209242, 0x10000402010080402020080804010008400211342, 0x1e60007b6600088b000556e3cc0f303ccf301e63cc315cf301e63cc1e61a9400f6cc000f4e6007a774084, 0x10002400090080402020080804010008400211742, 0x1e6315c1e61e60f31e618ae3cc0f303ccf301e63cc315cf301e63cc1e61a9400f6cc000f4e6007a774084, 
    0x10080404010080402020080804010008400211342, 0x1e638f41e61e60f31e61c7a3cc0f303ccf301e63cc38f4f301e63cc1e61c7a00f6cc000f4e6007a774084, 0x10008400210080402020080804010008400211342, 0x80004000180406020200c0807018004600219242, 0x80c04030180406020200c0807018004600219242, 0x10080400820080806010002400084080100814343]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
private theorem tv_b3_11_15 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, some ⟨3, 1, true⟩, none, none, none⟩ true 104 ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 4) (a := [0x40a1414242b41, 0x40a1414242b41, 0x201008082030100c20030804802004180207242, 0x6001180082030100c20030804802004180207242, 0x4021414242b41, 0x40224182433c1, 
    0x4024410242341, 0x4021414242b41, 0x41a1414242b41, 0x41e24182433c1, 0x4184410242341, 286990253958081, 
    0x4041414242bc1, 291388300469057, 0x40a1414242b41, 0x4084410242341, 291388300469057, 0x10080400820080802010002400084080100814343, 
    0x4041414242bc1, 0x40444102423c1, 0x40a1414242b41, 0x210008402030100c20030804802004180207242, 0x2010100402010100820030804802004180207242, 0x2010100402010100820030804802004180207242, 
    0x210008802030100c20030804802004180207242, 0x6010180802030100c20030804802004180207242, 0x401010080804020102004080500400410020d242]) (b := []) (by decide) ?_
  decide +kernel

private theorem tv_b3_11 : TreeValid ⟨some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, none, none, none, none⟩ true 105 ⟨2, 128, ⟨0, [], 1, [1]⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 0) (rem' := 104) (cur' := ⟨3, 127, ⟨2, [], 0, [1, 1]⟩⟩) (prev' := [⟨2, 128, ⟨0, [], 1, [1]⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [movesAllowed, moves12, moves16, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_b3_11_0
  · exact tv_b3_11_1
  · exact tv_b3_11_2
  · exact tv_b3_11_3
  · exact tv_b3_11_4
  · exact tv_b3_11_5
  · exact tv_b3_11_6
  · exact tv_b3_11_7
  · exact tv_b3_11_8
  · exact tv_b3_11_9
  · exact tv_b3_11_10
  · exact tv_b3_11_11
  · exact tv_b3_11_12
  · exact tv_b3_11_13
  · exact tv_b3_11_14
  · exact tv_b3_11_15

private theorem tv_b3 : TreeValid ⟨some ⟨1, 1, false⟩, none, some ⟨0, 1, true⟩, none, none, none, none, none⟩ false 106 ⟨1, 129, ⟨1, [1], 0, []⟩⟩ [⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 0) (a := 1) (rem' := 105) (cur' := ⟨2, 128, ⟨0, [], 1, [1]⟩⟩) (prev' := [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [movesAllowed, moves12, moves16, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_b3_0
  · exact tv_b3_1
  · exact tv_b3_2
  · exact tv_b3_3
  · exact tv_b3_4
  · exact tv_b3_5
  · exact tv_b3_6
  · exact tv_b3_7
  · exact tv_b3_8
  · exact tv_b3_9
  · exact tv_b3_10
  · exact tv_b3_11

set_option maxRecDepth 200000 in

set_option maxRecDepth 200000 in
theorem step_proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro M hFirst hSecond hRun _hUsed hForm hMissing hLoop tbl hNe0 hNe0s hHalts
  have hNeSp0 : M ≠ tblOfList [6,3,3,8,15,10,16,1] := hNe0
  have hNeSp0' : reindex23 M ≠ tblOfList [6,3,3,8,15,10,16,1] := by
    intro heq; apply hNe0s
    have hinv := congrArg reindex23 heq
    rw [reindex23_invol] at hinv
    have hswap2 : swap23 2 = 3 := by decide
    rw [hinv]; funext q a; fin_cases q <;> fin_cases a <;>
      simp [reindex23, tblOfList, tbl, swap23_0, swap23_1, hswap2, swap23_3]
  have hNeSp1 := mk_good_ne_sp1 M (by simp [hSecond]) (by simp [hSecond])
  have hG : GoodMachine M := ⟨hRun, hForm, hMissing, hLoop, hHalts, ⟨hNeSp0, hNeSp0'⟩, hNeSp1⟩
  obtain ⟨hm0, hv⟩ := mk_base_hm_hv hFirst
  let m : Move := ⟨0, 1, true⟩
  have hm_cmd : M 1 0 = m.command := hSecond
  have hm1 : Matches M (baseTable.set 1 0 m) := matches_set hm0 hm_cmd
  have h01_base : UsesOnly01 baseTable := by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro q a m' hget
    fin_cases q <;> fin_cases a <;> simp [baseTable, Table.set, Table.empty, Table.get] at hget
    subst hget; exact Or.inr rfl
  have hprev01 : ∀ h ∈ [h1, h0], h.c.state = 0 ∨ h.c.state = 1 := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [h0, h1, startPos, Position.move]
  have h01_1 : UsesOnly01 (baseTable.set 1 0 m) := usesOnly01_set h01_base (Or.inr rfl) (Or.inl rfl)
  exact tv_b3 M hG hm1 rfl hv (fun _ => ⟨h01_1, hprev01⟩)

end OMA.BB4H2

-- Step BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @pageman (adaptation); certificates from @hyprspacecoyote
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.BB4H2.step_proof
