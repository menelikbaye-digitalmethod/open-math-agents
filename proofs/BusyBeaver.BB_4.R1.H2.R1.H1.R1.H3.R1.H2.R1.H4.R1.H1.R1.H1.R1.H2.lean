import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Case `M 2 0 = ?B` or `?C` of the four-state tree enumeration. Every machine of the class is in one of
four situations: all eight transitions are defined (the one-state reader pair works); a guarded
segment repeats within 107 steps (excluded by hypothesis); it is one of the 5 listed tables;
or it has a FAR reader pair, given explicitly and checked by the kernel.

The table, position, guarded-segment and repetition machinery (everything up to
`findRepAux_sound`) and the shape of the tree walk come from the merged proof
`BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1` by @pageman, with certificates by
@hyprspacecoyote. The case split is the reduction by @zacb03. New here: the hypotheses are
joined with the negated FAR conclusion, so every leaf ends in `False`; leaf certificates are
reader pairs in the statement's own form; the advice is one packed number per root.
-/
-- Credit: @lorenzopi
namespace OMA.BB4C0BC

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
-- The step's hypotheses, with the FAR conclusion negated
-- ============================================================

/-- The encoding used by the step statement for its excluded machines. -/
def entry (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def listed : List ℕ :=
  [3268076724, 6734875946, 6734876082, 6734876116, 6746235074]

/-- The second disjunct of the step's conclusion: a FAR reader pair. -/
def FarConclusion (M : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
      M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
      ∃ q' z, M q a = some (some q', z)

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  UsedHyp M ∧
  NoRepeatHyp M ∧
  (∀ z ∈ listed, M ≠ entry z) ∧
  ¬ FarConclusion M

-- ============================================================
-- Leaf certificates
-- ============================================================

/-- Every transition is defined: the one-state reader pair accepting everything works. -/
def fullOK (tb : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a => (tb.get q a).isSome

theorem far_of_full {M : Machine4} {tb : Table} (hm : Matches M tb) (h : fullOK tb = true) :
    FarConclusion M := by
  refine ⟨1, 1, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => true, rfl, rfl, rfl, ?_⟩
  intro q a s t i j _
  have hq : (tb.get q a).isSome = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  obtain ⟨⟨st, wr, lf⟩, hmv⟩ := Option.isSome_iff_exists.mp hq
  refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hmv, ?_⟩
  cases lf <;> rfl

/-- A FAR reader pair, packed in one number. -/
structure FarData where
  n : ℕ
  m : ℕ
  lc : ℕ
  rc : ℕ
  sb : ℕ

def decodeFar (v : ℕ) : FarData :=
  let n := v % 16 + 1
  let v1 := v / 16
  let m := v1 % 64 + 1
  let v2 := v1 / 64
  let v3 := v2 / n ^ (2 * n)
  ⟨n, m, v2 % n ^ (2 * n), v3 % m ^ (2 * m), v3 / m ^ (2 * m)⟩

def FarData.L (d : FarData) (s i : ℕ) : ℕ := d.lc / d.n ^ (2 * i + s) % d.n
def FarData.R (d : FarData) (t j : ℕ) : ℕ := d.rc / d.m ^ (2 * j + t) % d.m
def FarData.S (d : FarData) (q a i j : ℕ) : Bool := d.sb.testBit (((q * 2 + a) * d.n + i) * d.m + j)

def FarData.stepOK (d : FarData) (tb : Table) (q : State) (a : Symbol) (s t i j : ℕ) : Bool :=
  !(d.S q.val a.val (d.L s i) (d.R t j)) ||
    match tb.get q a with
    | none => false
    | some mv =>
      if mv.left then d.S mv.state.val s i (d.R mv.write.val (d.R t j))
      else d.S mv.state.val t (d.L mv.write.val (d.L s i)) j

def FarData.ok (d : FarData) (tb : Table) : Bool :=
  Nat.beq (d.L 0 0) 0 && Nat.beq (d.R 0 0) 0 && d.S 0 0 0 0 &&
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.range 2).all fun s => (List.range 2).all fun t =>
      (List.range d.n).all fun i => (List.range d.m).all fun j => d.stepOK tb q a s t i j

theorem far_of_ok {M : Machine4} {tb : Table} (hm : Matches M tb) {d : FarData}
    (hn : 0 < d.n) (hmpos : 0 < d.m) (h : d.ok tb = true) : FarConclusion M := by
  simp only [FarData.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL0, hR0⟩, hS0⟩, hall⟩ := h
  refine ⟨d.n, d.m, ⟨0, hn⟩, ⟨0, hmpos⟩, fun s i => ⟨d.L s.val i.val, Nat.mod_lt _ hn⟩,
    fun t j => ⟨d.R t.val j.val, Nat.mod_lt _ hmpos⟩, fun q a i j => d.S q.val a.val i.val j.val,
    Fin.ext (Nat.eq_of_beq_eq_true hL0), Fin.ext (Nat.eq_of_beq_eq_true hR0), hS0, ?_⟩
  intro q a s t i j hS
  have hstep : d.stepOK tb q a s.val t.val i.val j.val = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_finRange q)) a (List.mem_finRange a))
      s.val (List.mem_range.mpr s.isLt)) t.val (List.mem_range.mpr t.isLt))
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hS' : d.S q.val a.val (d.L s.val i.val) (d.R t.val j.val) = true := hS
  simp only [FarData.stepOK, hS', Bool.not_true, Bool.false_or] at hstep
  cases hget : tb.get q a with
  | none => simp [hget] at hstep
  | some mv =>
    rw [hget] at hstep
    obtain ⟨st, wr, lf⟩ := mv
    refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hget, ?_⟩
    cases lf <;> simpa using hstep

def farOK (tb : Table) (v : ℕ) : Bool := (decodeFar v).ok tb

theorem far_of_farOK {M : Machine4} {tb : Table} (hm : Matches M tb) {v : ℕ}
    (h : farOK tb v = true) : FarConclusion M :=
  far_of_ok hm (Nat.succ_pos _) (Nat.succ_pos _) h

/-- Slot code used by `entry`: 16 for an undefined transition. -/
def slotCode : Option Move → ℕ
  | none => 16
  | some m => 4 * m.state.val + 2 * m.write.val + (if m.left then 0 else 1)

/-- The machine value of a table slot. -/
def slotCmd : Option Move → Option (Option State × Stmt Symbol)
  | none => none
  | some m => m.command

theorem entry_slot (z : ℕ) (q : State) (a : Symbol) (o : Option Move)
    (h : z / 17 ^ (2 * q.val + a.val) % 17 = slotCode o) :
    entry z q a = slotCmd o := by
  unfold entry
  dsimp only
  rw [h]
  rcases o with _ | ⟨st, wr, lf⟩
  · rfl
  · fin_cases st <;> fin_cases wr <;> cases lf <;> rfl

def slotsMatch (tb : Table) (z : ℕ) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    Nat.beq (z / 17 ^ (2 * q.val + a.val) % 17) (slotCode (tb.get q a))

/-- The history lists every step below 107. -/
def covers (hist : List HistItem) : Bool :=
  (List.range 107).all fun i => hist.any fun h => Nat.beq h.step i

/-- Every slot read before step 107 is defined in the table. -/
def visitedDefined (tb : Table) (hist : List HistItem) : Bool :=
  hist.all fun h => !(Nat.blt h.step 107) || (tb.get h.c.state h.c.head).isSome

def listedOK (tb : Table) (hist : List HistItem) : Bool :=
  covers hist && visitedDefined tb hist && listed.any (slotsMatch tb)

theorem listed_contra {M : Machine4} {tb : Table} {hist : List HistItem} (hm : Matches M tb)
    (hG : GoodMachine M) (hv : HistValid M hist) (h : listedOK tb hist = true) : False := by
  simp only [listedOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcov, hvis⟩, hz⟩ := h
  obtain ⟨z, hzmem, hzm⟩ := List.any_eq_true.mp hz
  apply hG.2.2.2.2.1 z hzmem
  funext q a
  have hslot := List.all_eq_true.mp (List.all_eq_true.mp hzm q (List.mem_finRange q)) a
    (List.mem_finRange a)
  rw [entry_slot z q a (tb.get q a) (Nat.eq_of_beq_eq_true hslot)]
  cases hget : tb.get q a with
  | some mv => exact hm q a mv hget
  | none =>
    show M q a = none
    rcases hG.2.1 q a with hnone | hsome
    · exact hnone
    · exfalso
      obtain ⟨i, hi, t, hrun, hhead⟩ := (hG.2.2.1 q a).mpr hsome
      obtain ⟨h, hmem, hstep⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi))
      have hstep' : h.step = i := Nat.eq_of_beq_eq_true hstep
      have hrun' := (hv h hmem).2
      rw [hstep', hrun] at hrun'
      have hvd := List.all_eq_true.mp hvis h hmem
      have hlt : Nat.blt h.step 107 = true := by rw [hstep']; exact Nat.blt_eq.mpr hi
      rw [hlt] at hvd
      simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hrun'
      obtain ⟨hq, ht⟩ := hrun'
      have ha : h.c.head = a := by rw [← hhead, ht]
      rw [← hq, ha, hget] at hvd
      simp at hvd

def leafOK (tb : Table) (hist : List HistItem) (v : ℕ) : Bool :=
  if Nat.beq v 0 then listedOK tb hist else farOK tb (v - 1)

theorem leaf_contra {M : Machine4} {tb : Table} {hist : List HistItem} {v : ℕ}
    (hm : Matches M tb) (hG : GoodMachine M) (hv : HistValid M hist)
    (h : leafOK tb hist v = true) : False := by
  unfold leafOK at h
  split at h
  · exact listed_contra hm hG hv h
  · exact hG.2.2.2.2.2 (far_of_farOK hm h)

-- ============================================================
-- Advice-guided tree walk (adapted from the merged walk, without state symmetry)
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

theorem fullOK_of_card {tb : Table} (h : (holes tb).card = 0) : fullOK tb = true := by
  rw [Finset.card_eq_zero] at h
  refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => ?_
  have hn : (q, a) ∉ holes tb := by rw [h]; exact Finset.notMem_empty _
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  exact Option.ne_none_iff_isSome.mp hn

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepResult where
  | rep
  | done (cur : HistItem) (prev : List HistItem)
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

/-- `f n`, written so that kernel evaluation computes `n` once, before `f` uses it. Without it
the step and position of every history item stay unevaluated chains back to the start. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def limitedStep (stop : ℕ) (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, cur, prev => .done cur prev
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      forceNat (cur.step + 1) fun nstep =>
      forceNat (if m.left then cur.pos - 1 else cur.pos + 1) fun npos =>
        if Nat.beq nstep stop && findRep tb ⟨nstep, npos, cur.c.move m⟩ (cur :: prev) then
          .rep
        else
          limitedStep stop tb rem ⟨nstep, npos, cur.c.move m⟩ (cur :: prev)

theorem limitedStep_sound (stop : ℕ) {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M) {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107) (hv : HistValid M (cur :: prev)) :
    match limitedStep stop tb rem cur prev with
    | .rep => False
    | .done cur' prev' => HistValid M (cur' :: prev')
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧ HistValid M (cur' :: prev') := by
  induction rem generalizing cur prev with
  | zero => simpa [limitedStep] using hv
  | succ rem ih =>
    unfold limitedStep
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv⟩
    | some m =>
      simp only [ht, forceNat_eq]
      have ⟨_, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      by_cases hrep : (Nat.beq (cur.step + 1) stop && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv

/-- Reads a small number from the advice stream: one hex digit, or `f` and two more digits. -/
def nib (s : ℕ) : ℕ × ℕ :=
  if Nat.blt (s % 16) 15 then (s % 16, s / 16) else (s / 16 % 256, s / 4096)

/-- Reads a large number: its length in hex digits (two digits), then the digits. -/
def big (s : ℕ) : ℕ × ℕ :=
  (s / 256 % 16 ^ (s % 256), s / 256 / 16 ^ (s % 256))

def checkMoves (f : Move → ℕ → Option ℕ) : List Move → ℕ → Option ℕ
  | [], s => some s
  | m :: ms, s =>
    match f m s with
    | none => none
    | some s' => checkMoves f ms s'

theorem checkMoves_each {f : Move → ℕ → Option ℕ} {ms : List Move}
    {a b : ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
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

/-- Advice per node: a small number `d`. The machine runs with a repetition check `d` steps
ahead (none when `d = 0`), then branches on the next undefined slot or, at step 107, reads a
leaf certificate: `0` for a listed table, else a FAR reader pair plus one. -/
def gtree : ℕ → Table → ℕ → HistItem → List HistItem → ℕ → Option ℕ
  | 0, _, _, _, _, _ => none
  | f + 1, tb, rem, cur, prev, s0 =>
    forceNat s0 fun s =>
    forceNat (cur.step + (nib s).1) fun stop =>
      match limitedStep stop tb rem cur prev with
      | .rep => some (nib s).2
      | .done cur' prev' =>
        if leafOK tb (cur' :: prev') (big (nib s).2).1 then some (big (nib s).2).2 else none
      | .missing q a rem' cur' prev' =>
        if Nat.beq f 0 then some (nib s).2
        else checkMoves (fun m s' => gtree f (tb.set q a m) rem' cur' prev' s') moves16 (nib s).2

theorem gtree_sound {f : ℕ} {tb : Table} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {s s' : ℕ} (hCount : (holes tb).card ≤ f) (hCheck : gtree f tb rem cur prev s = some s') :
    ∀ M : Machine4, GoodMachine M → Matches M tb → cur.step + rem = 107 →
      HistValid M (cur :: prev) → False := by
  induction f generalizing tb rem cur prev s s' with
  | zero => simp [gtree] at hCheck
  | succ f ih =>
    intro M hG hm hsum hv
    unfold gtree at hCheck
    simp only [forceNat_eq] at hCheck
    have hstep := limitedStep_sound (cur.step + (nib s).1) hm hG hsum hv
    split at hCheck
    · rename_i hsl
      rw [hsl] at hstep
      exact hstep
    · rename_i cur' prev' hsl
      rw [hsl] at hstep
      split at hCheck
      · rename_i hleaf
        exact leaf_contra hm hG hstep hleaf
      · simp at hCheck
    · rename_i q a rem' cur' prev' hsl
      rw [hsl] at hstep
      obtain ⟨hnone, hq_eq, ha_eq, hsum', _, hv'⟩ := hstep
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
      have hm_cmd : M q a = m.command := by
        cases d <;> simpa [m, Move.command] using hMqa
      have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
      split at hCheck
      · rename_i h0
        have h0' : f = 0 := Nat.eq_of_beq_eq_true h0
        have hcard : (holes (tb.set q a m)).card = 0 := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        exact hG.2.2.2.2.2 (far_of_full (matches_set hm hm_cmd) (fullOK_of_card hcard))
      · obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
        have hcard_next : (holes (tb.set q a m)).card ≤ f := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'

-- ============================================================
-- Roots: A0 = 0RB and B0 = 1LC are given, C0 = ?A is split four ways
-- ============================================================

def A0 : Move := ⟨1, 0, false⟩
def B0 : Move := ⟨2, 1, true⟩
def rootTable (c0 : Move) : Table := ((Table.empty.set 0 0 A0).set 1 0 B0).set 2 0 c0
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move A0⟩
def h2 : HistItem := ⟨2, 128, (startPos.move A0).move B0⟩

theorem root_matches {M : Machine4} {c0 : Move} (hA : M 0 0 = A0.command)
    (hB : M 1 0 = B0.command) (hC : M 2 0 = c0.command) : Matches M (rootTable c0) := by
  intro q a m h
  fin_cases q <;> fin_cases a <;>
    simp [rootTable, Table.set, Table.empty, Table.get] at h <;> subst h <;> assumption

theorem root_hist {M : Machine4} {c0 : Move} (hm : Matches M (rootTable c0)) :
    HistValid M [h2, h1, h0] := by
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm startPos A0 rfl
  have hrun2 : M.multiStep (Machine.init []) (1 + 1) = some h2.c.view := by
    rw [Machine.multiStep_succ, hrun1]
    exact step_move hm (startPos.move A0) B0 rfl
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide, hrun2⟩
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

theorem root_holes (c0 : Move) : (holes (rootTable c0)).card ≤ 5 := by
  obtain ⟨q, a, d⟩ := c0
  fin_cases q <;> fin_cases a <;> cases d <;> decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10L : gtree 5 (rootTable ⟨1, 0, true⟩) 105 h2 [h1, h0]
    0x1 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10R : gtree 5 (rootTable ⟨1, 0, false⟩) 105 h2 [h1, h0]
    0x122321162132313112010021222122216112111021318173335311000001111731020141122120112221222101121110101122212221412163837311608001121110114b411221211201003139312221a11211103223213415f471b131110000011100011231011221201130312221311211101021333122212424416151114060011211101121214db47c744210b03434141000001211117f24111120100411163838181608001163622321311010102163612221311211101111210200202101131210110001222101121110011213c31020121121120212921222101121110210001323101121120212021222101121110210000033300110101011312101122212221003003030011010101121110022232122133325112030011376232431101010212212221911211102122122263112111051112123204035111242011260202301151210212212221011211102122122250112111001212212225212148027c744210b033ebc78110803a1110000011211101253312121812e48ac405ab90310f00000051321222221101010251221222521121110348027c744210b0321222148027c744210b01101010333ebc781108032123213ebc7811080110101033433112f13141848a6405ab90310e000000111403212321011010100102122202110121030321222101101010012212220211211100224419d5d5407db90040f01a121418d4d5407df90040e000010133122243412f10ff1218148695b944210b000010311211102515c64684a4a1c180a00414223433111204002414412223311211102121712c6aacc07ab90310f033ebc7811080331510000011414320403111224201414412223011211101053888130f653c30000051611222211101010e2424e0493944030b013ffc7811080154150202021111222814121110548027c744210b047123ffc78110802148027c744210b0b43f3f978210b0100000300035277454611310000013100000100000003030010112220111013100202000100010010020002021111222014121110011254400001018c0d5547df90040e0121205143020220111121035133122250112111040430202101111210010302320311113104043020210111131001331222031121110444400001410101001113334f108a4030b043020210111131024334f108a4030b043020210111121020124319c1d555fdb90040f000021018c0d5547df90040e01a1101221222433000021010101100020030301110101011211101011111222119141721111120120412112221111010101311112221111211101323121111222111121110112010112221111312101011112221111211100112111011111222121112221b11113234802d7944210b0515544cc07df90040f01202001121110265112221111211106121122251110101012111122241112111023ffc780208011122221112111032a111222111121110311f51245771848a6405ab90310e08c895407de90310e01506001c895407df90310d01201112223111211100101122201110121020111222111121110211112220111211100112111012221123a3121586110000011353485293944030b0296864fc48210b05a61100000485293944030b0434485293944030b01485293944030b03ffc780208021485293944030b010000015652208ac405ab90310f012208ae4056b90310f01a41400000485293944030b0545485293944030b01485293944030b03ffc780208021485293944030b01000001485293944030b04a6485293944030b0120f311485293944030b0100000485293944030b0434485293944030b01485293944030b0131485293944030b01000001485293944030b04485293944030b04485293944030b01485293944030b01a1485293944030b0100000485293944030b0045485293944030b01485293944030b0021485293944030b010000000001015001102220485293944030b0034485293944030b01485293944030b0021485293944030b010000010300005001102020011114adb7c744210b034e0493944030b014e0493944030b04e0493944030b012e88ac407ab90310f027f69137e1de9f8813120027f69137e1dd33081312000211112222111010101111122281112111061411222911121110124b2b93944030b0131121221110101022111010345298944c210b0000a111408ac6afab90310e02a05066090210b02010000122291112111010142423242d4e0493944030b051010101122212227111211101121485293944030b0a13ffc78020801c27111b2c18011485293944030b02675c3f978210b02485293944030b01675c3f834210b011485293944030b011020202212012114adb7c744210b04b4a1110000021111242211101010111112229111211101111122241112111012224529d7944210b011121110d17c7442109032bc781107038111101001000000000100000282aac627ab90310f058b2269658210b0321ba73ceb9b5c48864411201100001010020230100101000002543808ae625ab90310e01ba73ceb9b5c4886441120110400121a4aa4030a01121a4aa4030a01a1121a4aa4030a01121a4aa4030a03121a4aa4030a03000001c1cddc8fdd90040f02c2a11101000010112222111011100000122291112111001011222011121110122221118ac6efab90310c01210101011200100201100000888cd17fd90310d05138869388210b0221889dd17dd90310d01031301010122211102111010101522888cd17fd90310d01889dd17dd90310d0123130121a4aa4030a01d8592442109011121a4aa4030a011121a4aa4030a02d85938821090201010cd4cd57f590040d02c2a11100a100101122221110111011111222911121110111112224111211101222d1e8aa4210901112111001121110 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11L : gtree 5 (rootTable ⟨1, 1, true⟩) 105 h2 [h1, h0]
    0x1 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11R : gtree 5 (rootTable ⟨1, 1, false⟩) 105 h2 [h1, h0]
    0x12111131724442322aacac407ab90310f000000121116161112301001227143411143010011123131d00002322aaa800886c06c007ab9283218042aa2000884006c047ab92832180220112751000111432aa2000884006e847ab928321801200111121514db47c744210b0444d1a4db47c744210b00000021414e1b00744210b026241640000011751cdddcc07dd90310f044412f361010102121428217f13ffc7811080440600321314db47c744210b03534153000001121710000414752220111520000e0c133b0800083c0f380ebab9014180121010161411213ffc7811080254531318f00000121112bfc7811080121112301001122111525111340100113810f816f0000101c6e3101122210001011125f110011111214162423134000001111421261123060021214212618440600541114323617360600113111011115155157511010106716115553551011102444131111421111201003151c114211112010010606110011100212010000154b13110111010121112111112301001418171732320000014121911111130100115151111311189d8cc07fd90310e015111120100121110111111101001010100000000022010300121211100012001616123111123010011515515d53101010111115351211311101111155595113111014341311181810311111101001110111121211626244413110101015111515111120100166614341311211101111212220000101131210112221000101121110011151100011111713011110192444101000000101116161111101001029143411141010011111121d00001419282201127710001114181200111210000501131110251311000000151110020214341110011204202725241402121000001434131101110020262728113ca66e41f7ae87a0c488dc96c8151d00018101311100011112112032023345413542cae468221203430100511c7bc92f592d830813120101b18100011112112011311100011111111012101121210001112321101121000000313111011111000101131110111110007011311101420262420100212100202121211100311002026212616001810102025323911001710111212100011111211011100323a2127553574183000011687454731101010262211317816a010051591474b331211102141212a000074183383011260000301151310292211017016eb1b0515910000001211100131352122543471143000021217252514100000262214347311a111051713272c13ffc78110801305002315148027c744210b03433161000004121250000711532820123221000701151110101632441875413000006142132322110101064261151541561bf1e091521333824121110448027c744210b043131486900744210b0148027c744210b0136f000004446233666a118848a6405ab90310e00000014100200100001003030010213230211013100020110100100010001521333024121110053c35173233300000719111212111010105474611df124e1b5b944030b0350202031111111e1a1211104480de0744210b06b111486900744210b01480de0744210b031df000002627292a4a10f1161000001410000010000300303001011121011101510040461010030023203111111101a121110052564155511700000156551555551181110818111118141211106486900744210b060ff1a131486900744210b01486900744210b000010444a1a24f6660ff158101010341000001050115020201030015000011511101023121112121110101023111111151112111091b18c811480de0744210b0110101028284ab6c6813c848e6405ab90310e0000001c13121103110110101001011121011101210b1d1000110110101031111111011121110061686c6a54581a10000031223444616100000212172624161000008186344463610101041412282c110f120400121a1346393944030b03533151000001191b300006161522201512000006061912101053888110f7235300000617112222111010105252414127650202021111222b17121110448027c744210b0581217148027c744210b0b43f3f978210b017f000003534287757b1131000001310000010000000303001011222011101410020201210060022202111122201712111001153ab0000501361680618300002011112105660ff110150156a160817310000001211100000053500100100001030454031111610008011310010081800173147403312111042b9000011806460014132c04000886806aa27ab9283218069000010311f125902220182230000511140a29114b5a6d8eee8f1acb61f0967da852240b168018422100050116111020020043401140102000000252014121210002214340311011100000027201c0888d51555407df928321501010108132000010816161000000343016101010418130ff00001050ff1d510121010121111c152444675c0001012111515111230100186514341311a0110111331c1a00007887bc4d05a249476587e1a2c04151d008d3933f4377841879e537d7c1428421d0d3933f437784187a426c53c0628421d02eea800884006c047ab9283218021011222100010114b6295693ac4e563c1312011002111212114341113401003141725241420000041451434131161110212162728188afd3978210b0240800331314e0493944030b034318f152000003141411000111442120121221000101141110101111163112242632200000121112121112301002221121211124010012211132311123010011361101111131416242a1220000011111212111230100212162126162408001511153239112307001131110121211540088c8c0440007fd9283218024210ff171c22fc1cf16f1e214f170111bf131144b3112f9c058a1314aabec411201f9c058a1314aabec411200311141210ff1310101004042080c08794401037e248fc80d514fc7e2083c6105e306203a5fc0559ab30543e010012f3100312f303010112131110131000001111f10e3ed1ba57c10308131101500100000011111540088c8c0cc0c07fd9283218014101110012111211111330100111111113134050101412191111113a14011212111111111111111271101012101111111014010101171010707210100001111111107110014147311b31730900112121111511534140142128111111111151112111012121111511514140301011210101012106000011115111011100117121321111330100110ff1216211111315488cc0ffd90310f014011323111111112221111211101012102111111014020101222010101210100001222111101110011111110011224200110000010111212111110100202112121111401001201113231111101001117887bc4d05a2de4f1944b0da884151d01b11000111114140028fccc283ebfd90141702120110111024244db47c744210b0121f14db47c744210b06465131000001424c444813b0000023217616910f1d3000024246434c1136080023211727111230200519123732ec8ae405ab90310f011cc89dc07dd90310f082040013a12d20000613916f222010fe8f0002830cc1416bfd90141702e8ec002830cc1416bfd90141700101ece0002838cc1416bfd9014170031ecec00283ccc3c1ebfd9014170424022224000a1134262001212212121924251330000023217212911330000212132129113305002321152511123020021213323c48a6405ab90310e011330500114111011731af3719396a380b00b10ff1112118f1110101074b46114f1da4d745fb7861f42d0411205728203111111111f14121110a480de0744210b02246b281815060028222224410fb0ff1815060014100000100000003030010111210111013100404610100007282031111111014121110055571cdddcc07dd90310f01559a13d000073711131a111010105655115195157c170838111117141211103486900744210b038486900744210b06122129b082fdd7dd0030b000242a3ffc7802080a8448b7118c0600161000001000010030300301112101110131003001101001000100a331111101412111002312111211cf1110101023111111115f1112111031111912f1d1d1211102a210fb224710f6b1915060016141111011011121110010111210111012103111100101012111031111111011121110046481d4cccc07fd90040f026218110f0ff000094961868717700000484c7d6605c90f7efc962d00512016112f13fb9408486422a51179060064662c6aacc07ab90310f094211179082fdd7dd0030b0005255557c97d14802d7944210b013c012f00727414441331611101727418885711611107476002d5117900000000120201000222054560002111790000000002220110020200260ff11518f2b1a12111061b1122213f1110101012f94b5f513578030b01dc89cc07dd90310f08512f8413ffc78020801db79a0b0c5a81a2a13b77bce7c151d0404021111222e11121110248027c744210b0b119b281812111037311f87a11fc712f1848a6405ab90310e01911f019f001c895407df90310d0120111022011121110010112220111012102001100201012111021111222011121110023231125271310101022422122251114111043ffc7802080448027c744210b048027c744210b0942111182fdd7dd0030b0082fdd7dd0030b01032343ffc7802080482fdd3978030b097771848a6405ab90310e01848a6405ab90310e082fdd7dd0030b00d00113242210225111401100201122201310121040400002111100010242212220111411100121110123a3121624270000011353123611123010011646113111123010031111230000101620204022011040103611123012001111133111123010021111323421101010111115331211371106141133392213111013414113132221010103222101041030111232120100001333121131110101424237531d113f09010112221733121139110127471131121133130311211300401131121131130130121115351112301002111135382210101011111333121131110111113336211311101333121131110143411123000012321112311000101132302110111000001333121131110010113330221311101323222141210110101232111230110010113230221011101111133312113111011111333021131110133312113111001111324242934050011111125311101010113f181a45451ce1df150a1611111f556112111011143531428670500111143531448695b944030b048695b944030b0d7050047975151969600000747401053500429554540123204002121723200000e606401446f16fc16f00202640001017282001111324242934050021111121311101010111114446311691101cf1a11111b1112111011b1b11111211101010131111111111101010111010390002121723201000071010111013101011113243ffc78110804293ffc781108040500531310f4872121000001a1614482fdd3978210b04311617f182fdd7dd0210b007343649771417080014e1b5b944030b0148695b944030b048695b944030b048695b944030b0348695b944030b0421448695b944030b01108d440fdf90310f048695b944030b01108d440fdf90310f0011e18121f348695b944030b0421127f3df11108d540fd790310f0017191ea5234114713fc13f0660104311403333b3f0e280ebab90141800042d211403333b3f0e280ebab9014180a5a020000113f0040141ef818020464193e321210000021111131711101010414171e111f1110101013f18111119111211101111a171211105252212100003000429001500000074a250e0680210b0321211000000000606401400c00000064b3b18170800810ff8747453d300000923221210100001011121311101110000071213111013100101111101112111011213111714100000308642d2015000000945221210313000001088471408180000064d271717383061217a663fff8110702220000092322121000100101112131110111001017121311101010010111115111211101111a1712111001223215164440ff00010112221536151150110117471131111450100311114500001016404060210112221036151150110022231151111600100121221454131101110131321313424101010618111114111010101312111119161010103cddccc07fd90310e031df1cddccc07fd90310e011141cddccc07fd90310e0000004e0493944030b016112124111010103232111111160a0101000011011110021201212210001011011101011111241415711611931b035121150111159b1811b1110110111112111111191413111012111111111131110211111116111311101211112226111411101110111111111111110111014341311511102525325342c45050043d352842121000002122a6564414a1afe5013536294813ffc7802080170800546e671719696000005174745060307542e554540000000042121723206126a6964814a16fe16f01030600481d54cd57d790040d01728200353178219b3ffc78020804000002111112131110101031315c2139810101011f1811111b11121110110ff10ff11111211101010151c1111111110101011101030000811408d548fdf90310f0102020100001101015121110102723312f53423ffc781108025050052521588d4407df90310f0551430f110101021221e5544147818012221511611121110d54cc07df90040d01517c949c8584414c510f6066d54cd47df90040d00d54cd47df90040d003091af42d54cd47df90040d021efa5a02612610016f4d54cd47df90040d0141af818020484153c38188afd3978030b016070021111131611101010414111c11af15121110a161111151112111011110ff1711b11111121110111211104272618d5407df90310c015000042a281a250e0680030b0141600010111213111011100000117121f151211100101111101112111011213111512106000042a28116c7f2ea8030b0140610010111213111011100101117114f15121110010111115111211101111511121110021211485293944030b0142485293944030b0485293944030b01485293944030b0485293944030b00485293944030b0001111122521110101010ff171b4d816f1c1ef3130111112454511911105b2016c801d31ac8b640010258efc331f01121122f1112af28f1485293944030b030f028f001717b6396b578030b0131c21200000a2120101266ac432254a0e702b7d1401954ff0142a10b468edc0ab10443205cba108ad2c4e7c434d87a14173ab902421000c112a19bc651209597fbf9b2439b6beb51de0d364c0d85edd45fc3535015cba108ad2c4e7c434d87a14173ab9024210730f401202050031005cba108ad2c4e7c43506c054173ab902421022200020020222802200b3b0d1406bab901418016d364016c8334aa1d369b20d51ab90242100116d364016c8334aa1d91e8b0d51ab90242103230020235005b2016c801d31ace6856c90258efc331f011032520011114adb7c744210b01424e0493944030b04e0493944030b012e88ac407ab90310f027f69137e1de9f881312003280a200b330c0006bab90141800021111222211101010111112448311581100ff1711222911121110128181121221110101022111010345298944c210b00003161408ac6afab90310e02220100204202216141210101211485293944030b01468f64fd44210b0485293944030b011485293944030b030485293944030b0005313355731580000018151246789cf978210b08311512f1675c43dd0210b00131335473ffc7802080118305001113121911811a316f1801914e0493944030b013111088cc07fd90310f02485293944030b0811485293944030b0331301410151020011013130036311089cc0fdd90310f0151865401010113138121a11411a10035314adb7c744210b047431610000021111242211101010313142722161010108151122241112111012224529d7944210b014121110d17c744210903433141101001000010000100000282aac627ab90310f058b2269658210b0831ba73ceb9b5c4886441120610000101010600010031300000358b2269658210b08808ae625ab90310e011630500121a4aa4030a01121a4aa4030a04a212121a4aa4030a03c3000001c1cddc8fdd90040f0210f2316101000010112222111011100000422221610101001011222011121110122221118ac6efab90310c01310101001020110300100000888cd17fd90310d052231889dd17dd90310d080313010101200001100100101035138869388210b02888cd17fd90310d01183353011d19121a4aa4030a014121a4aa4030a0919000003ffeef75dd90040e02923161000100101122221110111001014222216171310010112224111211101222d1e8aa42109014121110021123a30000343312140113531000111332140100002444303310140101016161113301101020143411133014011133184810001113311101101111100011133311021110000401111210111110001011371106141100000013111001021434111330100212172524143400000000143413113111001016272811408d548fdf90310f03308003510145298944c210b03433133300003111212100003031111101014242000010114f5931011222100010113911010000110110113313010101012111330110112010152511133011011331301211100011133313021110000303111310111110001011311101111100060113111012121624231334000000011212111330100010162126163308001010153239113307001131110100001100111336160010100100011110100000150010113111001011000000131110244433311161010101011111332110000010003033101601010101111113313000001010111330160151511133511010101031111336160010100103031110101111103512113111011111000001131110143413113111011133212011223200002027171101122210001011371101000024442020101101010151511123011010601434131130110111231787100011123111011022231000111231110121221000101131110120201434111231110000072524142014104140143413113111020206272812f2d4d495548f10411102c181020000c88cd57fd90310d034310f12201310215154000020211111011101111100002242202000110101012121112301102020121211123011012010132311123011011321111000101131110110111110000624281820141010101212111231110202062126162c181015010532391129171011311101000041e3062001037e248fc80d514fc7e2083e68d00879443a5fc0559ab30543b010012f31722803333b3f0f3c0ebab9014180410f400000110131110111000001101e0153313000001111c08ccd57fd90310e0141311101386caa4030a024210f1222121010101011111232110000011012120101101010101111113a13000001111111130110121211123711010107011b317b494000001101712101110101011115115331300000111151113111042128112816101101010211112301200000120221212111010101021111130130000012221111311101323111231110113111010 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20L : gtree 5 (rootTable ⟨2, 0, true⟩) 105 h2 [h1, h0]
    0x1 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20R : gtree 5 (rootTable ⟨2, 0, false⟩) 105 h2 [h1, h0]
    0x12232121211621321112f122010011785511822200000122212221211211101110010211010021201122212221211011101011222122211212121245210101011122212221011111101110114198d80407fa90310f04112111333121225210101011333122219112111010061121101210100132312120001012101133312221011011100211163812211112301005388814e0493944030b0623530000016371222121151110160ff11222b1c12111012122485293944030b0417f8346e9c744210b01485293944030b04c212000002110301021111332120110371222121131110101122212221485293944030b049c65df978210b04346e9c744210b0131c1485293944030b010000011211101200012121400000101104412221a1140110110061121131310100211485293944030b001ffb485293944030b01485293944030b00e111000001210000121210862821011044122218113811001303122110100112021292122212110111021212100010211012211200404010000100000012021222121121110110160e8b9b0030b0010211012111401210112221222102021212402111110111222122210111111011100222341212121167416132020011484212742101010121221222541121110202500210012100001126321204010121021221222121101110212212225411011100121221222212113211312202003112122122200111111011101413212123124212133122040023122122232112111013120212130100242013122122232110111010212252b1414121200000616a22121321010102420ff1c1c181b606df978210b008000616a1222531101110454812121221010101213485c8b144210b03914867ef144210b01a131300000717912121111010101220100021210213121030371212122101010010012220011311100111b234e0493944030b0654e0493944030b023000001611212819951416222000001a121421261210101010100510100000202010121421201010121010212212223485df7944210b033121212190001031321212211101010112111011010000000131001001002212030111210111015310010110fd6c39944868716fd23bb34a56a7cda84324013001001222031101110050012120201112101210000101a000010130010302120021110101313312220011211102020002100121204020a1f72bc0d97328a822120001212020111210201243140c6de2dfc5bd61967d85117012120201cdda8e3165520f8570b8d68ca0e3e767bc84adc8c11c532f01a1101221222403d121202001011061321212010101110110122122200111111011101011111222121110010102111110612011122212111001117f191055868716fd23bb357995386304324001d5d55dfdb90040e0021a111421d5d55dfdb90040e0201101110111112221a1111621485c8b144210b03b60573178210b02202001112221211101112221211111101110111112124121010101111222311131111222311111110111011100100121010102020111222101112221211111100011122231111111011111101110122211211243131123040011111212311101010161411313113301001111122231113111021213111212212131112040010112031311110400102012120101012104000012223111011100323a416121b100000131351212214101010112127164121211110101011100000101010102020101021212014101210101211282131133040021111212513101010111112223111311101111122231113111012223111111112223111111101110242451317383a07001212212223111411101122272741222111161110111211101212412110102031311330410000012123131110101010113131133313000001222311131110212131133242011010202131126041001011212512101110111112223111311101111122231113111012223111311101011122321212101101010112221222181111110110001121101112120211103a102111111010011102021212101121210112221222101111110022236021711100000121221222701111110140321212101101010212717d321210110101000000100000003030110020022101110202010122122200111111010111112221211111101111122212111222121111110201112223111111101111110122211010010000000001000004584a944c210b05a250e0680210b0121a217ec680210b0110000101002423010010100000252145850464c210b01a217ec680210b011040012ca944c210a0131c1121a4aa4030a01121a4aa4030a032a006090210a03011111101110 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21L : gtree 5 (rootTable ⟨2, 1, true⟩) 105 h2 [h1, h0]
    0x1 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21R : gtree 5 (rootTable ⟨2, 1, false⟩) 105 h2 [h1, h0]
    0x12111152113172325248695b944030b02200000112251155148695b944030b0122010012111152148695b944030b01310100131d2325000002a8c806c7ab90310f0220112051155101002a8c806c7ab90310f012001111321221d10ff111f3ffc78020804e0e8b144210b0522000004115532324ae6e0744030b04210101012101010000000222011152e2c20401012101016141198d80407fa90310f0198d80407f650310f01113141318210f23000001110181480b07744030b0480b07744030b0111af1110130016fe1cf82220001114f81010222122210111011001111122252141111585220000011101112225b111111011101111171111114e1b5b944030b08a1418222205030115241161148695b944030b01125130111711111312101001d36dfe8ffc1ff3204112086141802020020011d36dfe8ffc1ff3204112024116110110010001313117111a38121227210101011222122219112111013131101101210100123212120001012101122212221011011100111161621266110101015111181111330100a161122211f641211101311116111123010021315116111138010022521070011001113321201000012221011311101011212118212112010011214e0f9c744210b02a23611010101111122216112111011111222761121110122211111a681c61680c00112111010111102121110100010011401010181201016100115111014011111222741110110110101111010111513010151101131310100101014a98c4f6eb04ff6bb0684d1c04c788517230c1ef184e07560443307978688522453a135f5773342f7958c332103010f1113b71dd1f3008241713ed408d7984f68ce6e0d23ae0afc527a5c6764f0d8363f015cd0d88b2de4e7c434d87a14173ab902421093cf4012110000202114f862821010000122210113811001112152120601311102513112220041011101311116110100112021b181161101001130202021100171221120102012125131111100000122210112111010e0c116015cd0d88b2de4e7c43507323c173ab90242101211140121011212118210100211011214e0b680a4210b02a206013111011111222101101110111112227011011101222111110001001000000110000122210111111011100323a21b1212a646a661320000114842128431010102322118163162313051591222344121110212064600010038301126321204010131029221181031600100515912223441011100131352252212a61d11f64122000032322122263112111012120610000100282012322122203110111010151421212414951b14322000002212242724221010101010051b100000222015122427202010121010212737b4411f4511800000717a22121321010107b7e11815815011f180a1aa1222a3c1011107279117855220000018347a00744030b0881242222cddccc07fd90310e00001014485c8b144210b04b14141313000008189121211110101022000000000113330300100021210215131000001181001033130010012220001311100111e214e1b5b944030b010f54e1b5b944030b024000001711212a16e81417232000001c161721271310101010160810100000232010161721201010131010222341b551134000012422122253114111031311252913101010313312425221010102524485df7944210b04485df7944210b0148695b944210b0151313000004142121221110101021202001b501133202012322122200113111010103004404001001600010022120301112100000118100150010001001222030101110020011780000542201030333373c000e2806bab9014180001242020021af210130300000001321000010302120031110103330118100102313061631222000121110202000000013110702220182234110fb00100168018422122203110111028132124202015121025200200100001221000714212120101011100322122200112111010020010700121104012101012111154119119f42422223ffc780208000010119221222141120110121111561312101001c1a0282020002eea840880006c047ab92832180210112221222101102eea840880006ec47ab9283218011002111324221211193171220100211a1212513101010212212221411211101010111001010021201212212221411011101011111222131110111222131116110611011111222131110111222131111110111012221114e1b5b944030b0121f151364e1b5b944030b0424f000001215a11111101415a111111013001d4c8cc0ffd90310f0154c8cc0ffd90310f00ff52221111107101022212221111101100111011110412111010001113242001000010111112221311101101111122213111011012221101210011111111101110101292de3d411be3b01f3525bc7a8a22ed4206fc84ed92853f88e7daab10543b0120a1114215cb6e3cc44be0837d1d8061702011011102424d46471494713aa52200000122224123a51220600202806869713100001202613900000222010fccc80d57fd90310e02ccc80d57fd90310e0b5fd076a8210b013103010020022224123a0100262001212212227311212212229311101101110112221211118119152020021b11156485c8b144210b04220000012111162131220200641285164142828421010101746612225411211109098612a76121080010213272040101210670661222541101110081811212e181010101111222d1110111122213f111111101110221221222485df7944210b011121110221222511122221222711111110111014040000000144303000600121010102020404001d5001442020112220008412a58167060000111222d111111104044122251113111011111011102232123a324241219000001135311521214201001117480de0744030b06111211112010021184e11421111201001120000202410103022011070110210142012001111116213112010021114212152101010111112221311071106141122210f15f2bfc78020801011102222111111212111101010212122221711010101010011821010221201000012221311011101014242121230ff31dcc8cc07fd90310f00a0101122212221b114a110122480de0744030b02118113110515072480de0744030b02212612480de0744030b0604050113112008019f113f11154c8cc0ffd90310f09154c8cc0ffd90310f0010101401211118211ff13201002111c29215310101011111222131131110111112226911311101222100011111112227c111111011101162151220000118212122110001010212102101110000012221311011100101122200013111022221621312101101011821212201100101020210210111011111222131131110111112220011311101222112d08aa4210a011311100111121633212304001111121231110101018151198d84407fb90310f02bbc781108048695b944030b0341130ff1408151122231110111051b1111421a63511204001111221a63311204004242710ff15131000000100210030100343010201212010101310000011a138130010000001222816101110042415f416121e1000001414812122171010101121281741212111101010111000001010101023201010212120171013101011112167321530400211112128161010101111122234113911061411222816101110427217151b913713216f14011111122235112b11010100210030100242010000122235110111010343d517193330000013135629251310101011222a2a4122211116111011121110121251310000210030133140000001212616111010000011a13013331300000122281613111051b13133422201000021003012614000101121281510111000001222301131110010112228161311104272512171210101223222221216000101122212221311201101113480de0744030b041112111120100211845114211112010011200002222121030210112221222131120110022231182111100100121221222131121110122223134222217110101051100301182111102120121221222131121110101111122213112011112221311211101101111122213112111012221311211101123a3040000001214011353115010100214011172adb596de3f4d3081312061110101001110102011051012101601000040052022101401102011051012201401010110810131011018081140101001110110111111601010031102111421205011121011111222101107110614112220001011100102116514584a944c210b012101002000012221a250e0680210b01117110201021111f517122010010101212513111010000012221a217ec680210b011211101112121020200011111010142421212000000310112221222101100110122e4a90b7a3f4d308131102110110110010072e4a916de3f4d3081311020100020610e4a916de4d8a308131100011001011081013101101112101001101110130000002225a51100101422212221a1110110012111100101003130211102020501113101111122210110111011111222601101110122210001612576121000011000012221a111111011101110101111101111170000001160014127301010157112111311010101116101308130116111386caa4030a0111513010101191101113130010102120011113101111122212111111011111222001111110122219111111010000110011100710001010212001111010000012221011011100101122200012111042522521116101101011931011221200101023200111121011111222141121110111112220011211101222191121110101011521011121100000220210001b0101010147113111c8d54cffd90040d01400000122213110b110115511386caa4030a0121214021201122322222020017110112221222131107110111373d2b228a3af9d984112041112101001110210000222222201011011022122213112011010101102131210110170711421010011101102223118210100111012122122213110111012222202011821712211100107121251310111021221222131121110101002222000111110111011111222131112111222131110110211112221311011101101111122210301122222210111011101112221d111111011101222131110101152101112110010122220010001101111122213111c8d54cffd90040d0110111112221011101101222131119110111010 = some 0 := by
  decide +kernel

theorem step_proof :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro M _ hA hB hC hRun hUsed hForm hLoop hNe
  by_contra hNot
  have hG : GoodMachine M := ⟨hRun, hForm, hUsed, hLoop, hNe, fun hf => hNot (Or.inr hf)⟩
  obtain ⟨q', w, d, hq, hz⟩ := hC
  rcases hq with rfl | rfl <;> fin_cases w <;> cases d
  · have hm := root_matches (M := M) (c0 := ⟨1, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21R M hG hm rfl (root_hist hm)

end OMA.BB4C0BC

theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.BB4C0BC.step_proof
