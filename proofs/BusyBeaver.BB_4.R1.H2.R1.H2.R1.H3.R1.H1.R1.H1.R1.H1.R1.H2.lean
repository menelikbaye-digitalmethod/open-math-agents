import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Write-1 residual H2 (a=0 left into state 1): FAR/TNF certificates from
@hyprspacecoyote `BusyBeaver.BB_4.R2.H2.R1.H1` (`tv_b5`).
-/
-- Credit: @pageman

namespace OMA.BB4H2

open Turing Turing.BusyBeaver

abbrev q1 := Fin 2
abbrev State := Fin 4
abbrev Key := State × q1
abbrev q3 := Machine q1 State

structure Move where
  state : State
  write : q1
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

def Table.get (tb : Table) (q : State) (a : q1) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : q1) (m : Move) : Table :=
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

theorem Table.get_set_self (tb : Table) (q : State) (a : q1) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : q1} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : q1) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure q4 where
  state : State
  ls : List q1
  head : q1
  rs : List q1
  deriving DecidableEq

def qj : q4 := ⟨0, [], 0, []⟩

def push (a : q1) (xs : List q1) : List q1 :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def qG : List q1 → q1
  | [] => 0
  | x :: _ => x

theorem qi (xs : List q1) : qG xs = xs.headI := by
  cases xs <;> rfl

def qq : List q1 → List q1 → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && qq xs ys
  | _, _ => false

theorem qt {xs ys : List q1} (h : qq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [qq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [qq] at h
    | cons y ys =>
      simp only [qq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def q4.move (c : q4) (m : Move) : q4 :=
  if m.left then ⟨m.state, c.ls.tail, qG c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, qG c.rs, c.rs.tail⟩

def q4.flip (c : q4) : q4 := ⟨c.state, c.rs, c.head, c.ls⟩

theorem rn (c : q4) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem r4 (a : q1) (xs : List q1) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List q1))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def q4.view (c : q4) : Cfg q1 State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : qj.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt q1) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def qd (M : q3) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem qz {M : q3} {tb : Table} {q : State} {a : q1} {m : Move}
    (hm : qd M tb) (h : M q a = m.command) : qd M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem qQ {M : q3} {tb : Table} (hm : qd M tb) (c : q4) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [q4.view, Machine.step, he, Move.command, q4.move,
      Tape.write, Tape.move, r4, qi]

theorem qn (M : q3) (c : Cfg q1 State) (k : ℕ) :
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

def qe : ℕ → List q1 → List q1
  | 0, _ => []
  | k + 1, [] => 0 :: qe k []
  | k + 1, x :: xs => x :: qe k xs

theorem qB (k : ℕ) (xs : List q1) :
    (qe k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [qe]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [qe, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [qe, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def q8 (tb : Table) : ℕ → State → q1 → List q1 → List q1 →
    Option (State × q1 × List q1 × List q1)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => q8 tb k m.state a' near' (push m.write rs)
      else
        q8 tb k m.state (qG rs) (m.write :: near) rs.tail

def q9 (tb : Table) (p : ℕ) (q : State) (a : q1)
    (near rs : List q1) : Bool :=
  match q8 tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && qq rs' rs &&
      qq (near'.take near.length) near && Nat.ble near.length near'.length

theorem qN {M : q3} {tb : Table} (hm : qd M tb)
    (p : ℕ) (q : State) (a : q1) (near rs : List q1)
    {q' : State} {a' : q1} {near' rs' : List q1}
    (h : q8 tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank q1) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [q8, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [q8] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [qn]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, r4]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨qG rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, qi]
        rw [hstep, Option.bind_some]
        exact ih m.state (qG rs) (m.write :: near) rs.tail h

theorem qM {M : q3} {tb : Table} (hm : qd M tb)
    (p : ℕ) (q : State) (a : q1) (near ls : List q1)
    {q' : State} {a' : q1} {near' ls' : List q1}
    (h : q8 tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank q1) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [q8, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [q8] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [qn]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, r4]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨qG ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, qi]
        rw [hstep, Option.bind_some]
        exact ih m.state (qG ls) (m.write :: near) ls.tail h

theorem qW (xs ys : List q1) (tail : ListBlank q1) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem qI {M : q3} {tb : Table} (hm : qd M tb)
    {p : ℕ} {q : State} {a : q1} {near rs : List q1}
    (h : q9 tb p q a near rs = true) (tail : ListBlank q1) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold q9 at h
  cases hr : q8 tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := qt hrs
    have htake' : near'.take near.length = near := qt htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [qN hm p q' a' near rs' hr tail]
    congr 3
    rw [← qW]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem qr {M : q3} {tb : Table} (hm : qd M tb)
    {p : ℕ} {q : State} {a : q1} {near ls : List q1}
    (h : q9 tb.flip p q a near ls = true) (tail : ListBlank q1) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold q9 at h
  cases hr : q8 tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := qt hls
    have htake' : near'.take near.length = near := qt htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [qM hm p q' a' near ls' hr tail]
    congr 3
    rw [← qW]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure q6 where
  step : ℕ
  pos : ℕ
  c : q4

def qD (tb : Table) (cur : q6) (minp maxp : ℕ) : List q6 → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && qq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := qe dL hi.c.ls
            if qq (qe dL cur.c.ls) near then
              q9 tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && qq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := qe dR hi.c.rs
          if qq (qe dR cur.c.rs) near then
            q9 tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else qD tb cur minp' maxp' rest

def rm (tb : Table) (cur : q6) (prev : List q6) : Bool :=
  qD tb cur 1000 0 prev

def qp (M : q3) (hist : List q6) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def r2 (M : q3) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : q1) (side : Bool)
      (near : List q1) (fixed : ListBlank q1), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank q1 =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg q1 State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem r0 {M : q3} {tb : Table} (hm : qd M tb)
    (hLoop : r2 M) {cur : q6} {prev : List q6}
    (hcur : cur.step ≤ 107) (hvalid : qp M prev)
    {minp maxp : ℕ} (h : qD tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [qD] at h
  | cons hi rest ih =>
    unfold qD at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && qq hi.c.rs cur.c.rs then
          if qq (qe (hi.pos - minp') cur.c.ls) (qe (hi.pos - minp') hi.c.ls) then
            q9 tb (cur.step - hi.step) hi.c.state hi.c.head (qe (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (qe (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [q4.view, qB] using hrun_hi⟩
              (qI hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && qq hi.c.ls cur.c.ls then
            if qq (qe (maxp' - hi.pos) cur.c.rs) (qe (maxp' - hi.pos) hi.c.rs) then
              q9 tb.flip (cur.step - hi.step) hi.c.state hi.c.head (qe (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (qe (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [q4.view, qB] using hrun_hi⟩
                (qr hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h

-- ============================================================
-- FAR (Finite Automata Reduction) certificate verifier
-- ============================================================

inductive CanStop (tb : Table) : q4 → Prop
  | missing {c} : tb.get c.state c.head = none → CanStop tb c
  | move {c m} : tb.get c.state c.head = some m → CanStop tb (c.move m) → CanStop tb c

theorem rc {tb : Table} {c : q4} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [q4.flip, Table.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get c.state c.head = some m.flip
      simp [Table.get_flip, h]
    · rwa [← rn]

theorem r3 {M : q3} {tb : Table}
    (hm : qd M tb) (c : q4) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get c.state c.head with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [qn, qQ hm c m h, Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

structure qf where
  extraStates : ℕ
  code : ℕ

abbrev qf.size (D : qf) : ℕ := D.extraStates + 1

def qf.next (D : qf) (a : q1) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem qf.blank (D : qf) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [qf.next]

def qf.read (D : qf) (xs : List q1) : Fin D.size :=
  xs.foldr D.next 0

theorem qf.read_push (D : qf) (a : q1) (xs : List q1) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem qf.read_pop (D : qf) (xs : List q1) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure q2 where
  mirror : Bool
  dfa : qf
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : q2) := Option (State × Fin cert.dfa.size)

def qx (cert : q2) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def q2.edgeRow (cert : q2) (p : Node cert) (a : q1) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * qx cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def q2.edge (cert : q2) (p : Node cert) (a : q1)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (qx cert q)

theorem ro (cert : q2) (a : q1) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold q2.edge q2.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [qx]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [qx, hne]

def q2.onBlank (cert : q2) (p : Node cert) : Bool :=
  cert.blankReach.testBit (qx cert p)

def rF (val : ℕ) : q2 :=
  let extra := val / 2 % 32
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 64 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 64 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : q2) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem qP {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem qY {cert : q2} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

def qS (cert : q2) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (qx cert q) || cert.onBlank q
      else true

def re (tb : Table) (cert : q2) (q : State) (a : q1)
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
            if sRow.testBit (qx cert s) then
              let swRow := cert.edgeRow s m.write
              (nodes cert).all fun t => !swRow.testBit (qx cert t) || pRow.testBit (qx cert t)
            else true
        else true
    else pRow.testBit (qx cert (some (m.state, cert.dfa.next m.write l)))

def qX (tb : Table) (cert : q2) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => re tb cert q a l

inductive Reads (cert : q2) : Node cert → ListBlank q1 → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : q2} {p q : Node cert} {a : q1} {xs : ListBlank q1}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : q2} {p : Node cert} {xs : ListBlank q1} {a : q1}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, by simp [ro], .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem r9 {cert : q2} (hb : qS cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [qS, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : Node cert} {t : ListBlank q1} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := qY hclosure p
      simp only [hp, if_true] at ht
      have hn := qY ht q
      have he0 : (cert.edgeRow p 0).testBit (qx cert q) = true := he
      simp [he0] at hn
      exact ih rfl hn
  exact fun hr => each hr rfl hstart

theorem qH {tb : Table} {cert : q2} (hchk : qX tb cert = true)
    {c : q4} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := qP (qP (qP hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [re, hh] at h
    exact Reads.push (show cert.edge (some (c.state, cert.dfa.read c.ls)) c.head none = true from h) (.done _)
  | @move c m hh _ ih =>
    have h := qP (qP (qP hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [re, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd, q2.edge] using h
      refine Reads.push hstep ?_
      simpa [q4.move, hd, qf.read_push, qi, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [q4.move, hd, r4, qi] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := qP (qP h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq : Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val = true := by
        simp [qf.read_pop]
      simp only [hbeq, if_true] at h'
      have h'' := qY h' s
      have he' : (cert.edgeRow (some (m.state, cert.dfa.read c.ls.tail)) c.ls.headI).testBit (qx cert s) = true := he
      simp only [he', if_true] at h''
      have h''' := qY h'' t
      have hf' : (cert.edgeRow s m.write).testBit (qx cert t) = true := hf
      simp [hf'] at h'''
      exact Reads.push h''' ht

def qv (tb : Table) (val : ℕ) : Bool :=
  let C := rF val
  qS C && qX (if C.mirror then tb.flip else tb) C

theorem qT {tb : Table} {val : ℕ}
    (h : qv tb val = true) : ¬ CanStop tb qj := by
  intro hs
  unfold qv at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply r9 hb
  have blank : (ListBlank.mk ([] : List q1)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [q4.flip, qj, qf.read, List.foldr_nil, blank] using
      (qH hm (rc hs))
  · simpa only [qj, qf.read, List.foldr_nil, blank] using (qH hm hs)

-- ============================================================
-- Symmetry: swapping states 2 and 3
-- ============================================================

def qa : Equiv.Perm State := Equiv.swap (2 : State) (3 : State)

theorem rp : qa 0 = 0 := by decide
theorem rh : qa 1 = 1 := by decide
theorem swap23_2 : qa 2 = 3 := by decide
theorem ri : qa 3 = 2 := by decide
theorem swap23_inv (q : State) : qa.symm q = qa q := by fin_cases q <;> decide

def q5 (M : q3) : q3 :=
  fun q a => (M (qa q) a).map fun (s, b) => (s.map qa, b)

def ql (c : Cfg q1 State) : Cfg q1 State :=
  ⟨c.q.map qa, c.tape⟩

theorem r5 (M : q3) (c : Cfg q1 State) :
    (q5 M).step (ql c) = (M.step c).map ql := by
  obtain ⟨q, t⟩ := c
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step, ql, Option.map_some, q5]
    have hinv : qa (qa q) = q := by fin_cases q <;> decide
    rw [hinv]
    cases M q t.head with
    | none => rfl
    | some entry => rfl

theorem qk (M : q3) (c : Cfg q1 State) (k : ℕ) :
    (q5 M).multiStep (ql c) k = (M.multiStep c k).map ql := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => exact r5 M c'

theorem qy : ql (Machine.init []) = Machine.init [] := by
  simp [ql, Machine.init, rp]


def rj : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, some ⟨2, 0, false⟩,
   some ⟨3, 1, true⟩, some ⟨2, 1, false⟩, none, some ⟨0, 0, true⟩⟩

def rk : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩,
   none, some ⟨3, 0, true⟩, some ⟨0, 1, false⟩, some ⟨3, 1, true⟩⟩

def qZ : Table :=
  ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, false⟩, some ⟨3, 1, false⟩,
   some ⟨0, 1, true⟩, some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, none⟩

def qg (entries : List ℕ) : q3 := fun q a =>
  let v := entries[2*q.val+a.val]?.getD 16
  if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
    Stmt.write ⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩ (if v % 2 = 0 then Dir.right else Dir.left))

theorem qU {M : q3} (hm : qd M rj) (hMiss : ∃ q a, M q a = none) :
    M = qg [6,3,3,8,15,10,16,1] := by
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

theorem qV {M : q3} (hm : qd M rk) (hMiss : ∃ q a, M q a = none) :
    M = qg [6,4,11,6,16,13,2,15] := by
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

def r1 (tb : Table) : ℕ → q4 → Option q4
  | 0, c => some c
  | k + 1, c =>
    match tb.get c.state c.head with
    | none => none
    | some m => r1 tb k (c.move m)

theorem rd {M : q3} {tb : Table} (hm : qd M tb)
    (k : ℕ) (c : q4) {c' : q4} (h : r1 tb k c = some c') :
    M.multiStep c.view k = some c'.view := by
  induction k generalizing c with
  | zero =>
    simp only [r1, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    simp only [r1] at h
    cases ht : tb.get c.state c.head with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [qn, qQ hm c m ht, Option.bind_some]
      exact ih (c.move m) h

theorem rt (M : q3) (x : Cfg q1 State) (m n : ℕ) :
    M.multiStep x (m + n) = (M.multiStep x m).bind (fun y => M.multiStep y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Machine.multiStep_succ, ih]
    cases M.multiStep x m <;> simp

theorem r6 {M : q3} (hm : qd M qZ) (hHalts : M.IsHalting) : False := by
  have h85 : ∃ c85, r1 qZ 85 qj = some c85 ∧
      q9 qZ.flip 29 c85.state c85.head [] c85.ls = true := by
    refine ⟨(r1 qZ 85 qj).getD qj, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨c85, hrun, hcyc⟩ := h85
  have hM85 : M.multiStep (Machine.init []) 85 = some c85.view := rd hm 85 qj hrun
  let cfg (tail : ListBlank q1) : Cfg q1 State :=
    ⟨some c85.state, ⟨c85.head, ListBlank.mk c85.ls, tail⟩⟩
  have hEnter : ∃ tail, M.multiStep (Machine.init []) 85 = some (cfg tail) :=
    ⟨ListBlank.mk c85.rs, hM85⟩
  have hStep : ∀ tail, ∃ tail', M.multiStep (cfg tail) 29 = some (cfg tail') := by
    intro tail
    simpa [cfg] using qr hm hcyc tail
  have hRec (m : ℕ) : ∃ tail, M.multiStep (Machine.init []) (85 + 29 * m) = some (cfg tail) := by
    induction m with
    | zero => simpa using hEnter
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := hStep t
      refine ⟨t', ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, rt M _ (85 + 29 * m) 29, ht]
      exact ht'
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
  obtain ⟨t, ht⟩ := hRec (k + 1)
  have hnone := Machine.multiStep_eq_none_mono hk (by omega : k + 1 ≤ 85 + 29 * (k + 1))
  rw [ht] at hnone
  contradiction

def qs (M : q3) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  (∃ q a, M q a = none) ∧
  r2 M ∧
  M.IsHalting ∧
  (M ≠ qg [6,3,3,8,15,10,16,1] ∧ q5 M ≠ qg [6,3,3,8,15,10,16,1]) ∧
  (M ≠ qg [6,4,11,6,16,13,2,15] ∧ q5 M ≠ qg [6,4,11,6,16,13,2,15])

theorem qK (M : q3) : q5 (q5 M) = M := by
  funext q a
  have hinv : qa (qa q) = q := by fin_cases q <;> decide
  simp only [q5, hinv]
  cases M q a with
  | none => rfl
  | some p =>
    rcases p with ⟨s, b⟩
    cases s with
    | none => rfl
    | some s =>
      have hs : qa (qa s) = s := by fin_cases s <;> decide
      simp [hs]

theorem qu {M : q3} (hG : qs M) :
    qs (q5 M) := by
  obtain ⟨⟨q0, t0, hRun⟩, hForm, ⟨qm, am, hMiss⟩, hLoop, hHalts, ⟨hsp0, hsp0'⟩, ⟨hsp1, hsp1'⟩⟩ := hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hsp0', by rwa [qK]⟩, ⟨hsp1', by rwa [qK]⟩⟩
  · refine ⟨qa q0, t0, ?_⟩
    rw [← qy, qk, hRun]; rfl
  · intro q a
    rcases hForm (qa q) a with h | ⟨q', z, h⟩
    · left; simp [q5, h]
    · right; exact ⟨qa q', z, by simp [q5, h]⟩
  · exact ⟨qa qm, am, by
      have : qa (qa qm) = qm := by fin_cases qm <;> decide
      simp [q5, this, hMiss]⟩
  · intro i p q a side near fixed hp hle cfg hEnter hCycle
    let cfgM : ListBlank q1 → Cfg q1 State := fun tail =>
      let free := near.foldr ListBlank.cons tail
      ⟨some (qa q), if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩
    have hmap : ∀ tail, ql (cfgM tail) = cfg tail := by
      intro tail
      have : qa (qa q) = q := by fin_cases q <;> decide
      simp [ql, cfgM, cfg, this]
    apply hLoop i p (qa q) a side near fixed hp hle
    · obtain ⟨tail, ht⟩ := hEnter
      rw [← qy, qk] at ht
      cases hMi : M.multiStep (Machine.init []) i with
      | none => simp [hMi] at ht
      | some c' =>
        simp only [hMi, Option.map_some, Option.some.injEq] at ht
        refine ⟨tail, ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [ql, cfg, Cfg.mk.injEq] at ht
        rcases ht with ⟨hq', ht'⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = qa q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht']
    · intro tail
      obtain ⟨tail', ht'⟩ := hCycle tail
      rw [← hmap tail, qk] at ht'
      cases hMp : M.multiStep (cfgM tail) p with
      | none => simp [hMp] at ht'
      | some c' =>
        simp only [hMp, Option.map_some, Option.some.injEq] at ht'
        refine ⟨tail', ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [ql, cfg, Cfg.mk.injEq] at ht'
        rcases ht' with ⟨hq', ht''⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = qa q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht'']
  · obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
    refine (Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k, ?_⟩
    unfold Machine.HaltsAfter
    rw [← qy, qk, hk]; rfl

def qh (tb : Table) : Prop :=
  tb.t20 = none ∧ tb.t21 = none ∧ tb.t30 = none ∧ tb.t31 = none ∧
  (∀ q a m, tb.get q a = some m → m.state = 0 ∨ m.state = 1)

theorem qF {M : q3} {tb : Table}
    (hm : qd M tb) (h01 : qh tb) : qd (q5 M) tb := by
  intro q a m hget
  have hms := h01.2.2.2.2 q a m hget
  have hq : q = 0 ∨ q = 1 := by
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · fin_cases a <;> simp [Table.get, h01.1, h01.2.1] at hget
    · fin_cases a <;> simp [Table.get, h01.2.2.1, h01.2.2.2.1] at hget
  have hsq : qa q = q := by rcases hq with rfl | rfl <;> decide
  have hsm : qa m.state = m.state := by rcases hms with h | h <;> rw [h] <;> decide
  simp only [q5, hsq, hm q a m hget, Move.command, Option.map_some, hsm]

theorem qA {M : q3} {hist : List q6}
    (hv : qp M hist)
    (h01 : ∀ h ∈ hist, h.c.state = 0 ∨ h.c.state = 1) :
    qp (q5 M) hist := by
  intro h hh
  have ⟨hle, hrun⟩ := hv h hh
  refine ⟨hle, ?_⟩
  rw [← qy, qk, hrun]
  have hs : qa h.c.state = h.c.state := by
    rcases h01 h hh with hs | hs <;> rw [hs] <;> decide
  simp [ql, q4.view, hs]

-- ============================================================
-- Stateful DFS Tree Verifier
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem rb (tb : Table) (q : State) (a : q1) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

def rf : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩]

def rg : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

def qb (used2 : Bool) : List Move :=
  if used2 then rg else rf

theorem qo (used2 : Bool) (m : Move) (h : used2 = false → m.state ≠ 3) :
    m ∈ qb used2 := by
  obtain ⟨q, a, d⟩ := m
  cases used2
  · have h3 := h rfl
    fin_cases q <;> fin_cases a <;> cases d <;> simp_all [qb, rf]
  · fin_cases q <;> fin_cases a <;> cases d <;> simp [qb, rg]

inductive StepResult where
  | rep
  | done
  | missing (q : State) (a : q1) (rem : ℕ) (cur : q6) (prev : List q6)

def qE (tb : Table) : ℕ → q6 → List q6 → StepResult
  | 0, _, _ => .done
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      let nc := cur.c.move m
      let nstep := cur.step + 1
      let npos := if m.left then cur.pos - 1 else cur.pos + 1
      let ncur : q6 := ⟨nstep, npos, nc⟩
      let nprev := cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 || Nat.beq nstep 107) &&
          rm tb ncur nprev then
        .rep
      else
        qE tb rem ncur nprev

def qJ (f : Move → List ℕ → Option (List ℕ)) : List Move → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => qJ f ms rest

def qR : ℕ → Bool → Table → ℕ → q6 → List q6 → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | holesLeft + 1, used2, tb, rem, cur, prev, certs =>
    match qE tb rem cur prev with
    | .rep => some certs
    | .done =>
      match certs with
      | [] => none
      | v :: rest =>
        if Nat.beq v 0 then
          if tb == rj || tb == rk || tb == qZ then some rest else none
        else if qv tb v then some rest else none
    | .missing q a rem' cur' prev' =>
      if Nat.beq holesLeft 0 then some certs
      else
        qJ (fun m rest =>
          qR holesLeft (used2 || Nat.beq m.state.val 2) (tb.set q a m) rem' cur' prev' rest)
          (qb used2) certs

theorem qL {f : Move → List ℕ → Option (List ℕ)} {ms : List Move}
    {a b : List ℕ} (h : qJ f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold qJ at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

theorem qO {M : q3} {tb : Table} (hm : qd M tb)
    (hG : qs M)
    {used2 : Bool} {rem : ℕ} {cur : q6} {prev : List q6}
    (hsum : cur.step + rem = 107)
    (hv : qp M (cur :: prev))
    (h01 : used2 = false → qh tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) :
    match qE tb rem cur prev with
    | .rep => False
    | .done => True
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      qp M (cur' :: prev') ∧
      (used2 = false → qh tb ∧ ∀ h ∈ cur' :: prev', h.c.state = 0 ∨ h.c.state = 1) := by
  induction rem generalizing cur prev with
  | zero => simp [qE]
  | succ rem ih =>
    unfold qE
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv, h01⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : q6 := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact qQ hm cur.c m ht
      have hnv : qp M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      have hn01 : used2 = false → qh tb ∧ ∀ h ∈ ncur :: cur :: prev, h.c.state = 0 ∨ h.c.state = 1 := by
        intro hu
        have ⟨u, hprev01⟩ := h01 hu
        refine ⟨u, fun h hh => ?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms := u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd : m.left <;> simpa [ncur, q4.move, hd] using hms
        · exact hprev01 h hh'
      by_cases hrep : ((Nat.beq (cur.step + 1) 6 || Nat.beq (cur.step + 1) 12 || Nat.beq (cur.step + 1) 24 ||
          Nat.beq (cur.step + 1) 48 || Nat.beq (cur.step + 1) 107) && rm tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact r0 hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv hn01

theorem qC {tb : Table} (h01 : qh tb) {q : State} {a : q1} {m : Move}
    (hq : q = 0 ∨ q = 1) (hm : m.state = 0 ∨ m.state = 1) :
    qh (tb.set q a m) := by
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

theorem q7 {holesLeft : ℕ} {used2 : Bool} {tb : Table}
    {rem : ℕ} {cur : q6} {prev : List q6} {a b : List ℕ}
    (hCount : (holes tb).card ≤ holesLeft)
    (hCheck : qR holesLeft used2 tb rem cur prev a = some b) :
    ∀ M : q3, qs M → qd M tb →
      cur.step + rem = 107 →
      qp M (cur :: prev) →
      (used2 = false → qh tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
      False := by
  induction holesLeft generalizing used2 tb rem cur prev a b with
  | zero => simp [qR] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv hu
    unfold qR at hCheck
    have hstep := qO hm hG hsum hv hu
    cases hsl : qE tb rem cur prev with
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
            · exact hG.2.2.2.2.2.1.1 (qU hm hG.2.2.1)
            · exact hG.2.2.2.2.2.2.1 (qV hm hG.2.2.1)
            · exact r6 hm hG.2.2.2.2.1
          · simp at hCheck
        · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hCheck
          split at hCheck
          · rename_i hcert
            have hns := qT hcert
            obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hG.2.2.2.2.1
            exact r3 hm qj hns (k + 1) hk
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
            simp [Machine.step, q4.view, hq_eq, ha_eq, hMnone]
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
      · -- Branch on qb used2
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : M q a = m.command := by
          cases d <;> simpa [m, Move.command] using hMqa
        have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
        have hcard_next : (holes (tb.set q a m)).card ≤ holesLeft := by
          rw [rb, Finset.card_erase_of_mem hmem_hole]
          omega
        by_cases hswap : used2 = false ∧ q' = 3
        · rcases hswap with ⟨hu2, rfl⟩
          have ⟨h01, hprev01⟩ := hu' hu2
          let m2 : Move := ⟨2, w, match d with | .left => true | .right => false⟩
          have hmem_m2 : m2 ∈ qb used2 := qo used2 m2 (by simp [m2])
          obtain ⟨x, y, hxy⟩ := qL hCheck hmem_m2
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hsq : qa q = q := by rcases hq01 with rfl | rfl <;> decide
          have hM2qa : (q5 M) q a = m2.command := by
            cases d <;> simp [q5, hsq, hm_cmd, m, m2, Move.command, ri]
          have hcard2 : (holes (tb.set q a m2)).card ≤ holesLeft := by
            rw [rb, Finset.card_erase_of_mem hmem_hole]
            omega
          exact ih hcard2 hxy (q5 M) (qu hG)
            (qz (qF hm h01) hM2qa) hsum'
            (qA hv' hprev01) (by simp [m2])
        · have hmem_m : m ∈ qb used2 :=
            qo used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
          obtain ⟨x, y, hxy⟩ := qL hCheck hmem_m
          refine ih hcard_next hxy M hG (qz hm hm_cmd) hsum' hv' ?_
          intro hnext_u2
          simp only [Bool.or_eq_false_iff] at hnext_u2
          have ⟨h01, hprev01⟩ := hu' hnext_u2.1
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hm01 : m.state = 0 ∨ m.state = 1 := by
            have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
            have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
            fin_cases q' <;> simp_all [m]
          exact ⟨qC h01 hq01 hm01, hprev01⟩

def qc (tb : Table) (used2 : Bool) (rem : ℕ) (cur : q6) (prev : List q6) : Prop :=
  ∀ M : q3, qs M → qd M tb →
    cur.step + rem = 107 →
    qp M (cur :: prev) →
    (used2 = false → qh tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
    False

theorem rl {tb : Table} {used2 : Bool} {rem : ℕ} {cur : q6} {prev : List q6}
    {q : State} {a : q1} {rem' : ℕ} {cur' : q6} {prev' : List q6}
    (hsl : qE tb rem cur prev = .missing q a rem' cur' prev')
    (hChildren : ∀ m ∈ qb used2,
      qc (tb.set q a m) (used2 || Nat.beq m.state.val 2) rem' cur' prev') :
    qc tb used2 rem cur prev := by
  intro M hG hm hsum hv hu
  have hstep := qO hm hG hsum hv hu
  simp only [hsl] at hstep
  obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hu'⟩ := hstep
  have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
  have hM_def : ∃ q' z, M q a = some (some q', z) := by
    rcases hG.2.1 q a with hMnone | hMsome
    · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
        rw [Machine.multiStep_succ, hcur'_run]
        simp [Machine.step, q4.view, hq_eq, ha_eq, hMnone]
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
    have hmem_m2 : m2 ∈ qb used2 := qo used2 m2 (by simp [m2])
    have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hsq : qa q = q := by rcases hq01 with rfl | rfl <;> decide
    have hM2qa : (q5 M) q a = m2.command := by
      cases d <;> simp [q5, hsq, hm_cmd, m, m2, Move.command, ri]
    exact hChildren m2 hmem_m2 (q5 M) (qu hG)
      (qz (qF hm h01) hM2qa) hsum'
      (qA hv' hprev01) (by simp [m2])
  · have hmem_m : m ∈ qb used2 :=
      qo used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
    refine hChildren m hmem_m M hG (qz hm hm_cmd) hsum' hv' ?_
    intro hnext_u2
    simp only [Bool.or_eq_false_iff] at hnext_u2
    have ⟨h01, hprev01⟩ := hu' hnext_u2.1
    have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hm01 : m.state = 0 ∨ m.state = 1 := by
      have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
      have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
      fin_cases q' <;> simp_all [m]
    exact ⟨qC h01 hq01 hm01, hprev01⟩



def qw : Table := Table.empty.set 0 0 ⟨1, 1, false⟩
def h0 : q6 := ⟨0, 128, qj⟩
def h1 : q6 := ⟨1, 129, qj.move ⟨1, 1, false⟩⟩

private theorem r7 (M : q3) (h : M 1 0 ≠ some (some 2, Stmt.write 1 Dir.left))
    (h2 : M 1 0 ≠ some (some 3, Stmt.write 1 Dir.left)) :
    M ≠ qg [6,4,11,6,16,13,2,15] ∧ q5 M ≠ qg [6,4,11,6,16,13,2,15] := by
  refine ⟨fun heq => h (by rw [heq]; rfl), fun heq => h2 ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have hrhs : qg [6,4,11,6,16,13,2,15] 1 0 = some (some 2, Stmt.write 1 Dir.left) := rfl
  rw [hrhs] at h10
  simp only [q5, rh] at h10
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

private theorem r8 (M : q3) (h : M 1 0 ≠ some (some 0, Stmt.write 1 Dir.left)) :
    M ≠ qg [6,3,3,8,15,10,16,1] ∧ q5 M ≠ qg [6,3,3,8,15,10,16,1] := by
  refine ⟨fun heq => h (by rw [heq]; rfl), fun heq => h ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have hrhs : qg [6,3,3,8,15,10,16,1] 1 0 = some (some 0, Stmt.write 1 Dir.left) := rfl
  rw [hrhs] at h10
  simp only [q5, rh] at h10
  cases hM : M 1 0 with
  | none => simp [hM] at h10
  | some p =>
    rcases p with ⟨s, z⟩
    cases s with
    | none => simp [hM] at h10
    | some s =>
      simp only [hM, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h10
      rcases h10 with ⟨hs, hz⟩
      have hs0 : s = 0 := by revert hs; fin_cases s <;> decide
      subst hs0; subst hz; rfl

private theorem ra {M : q3}
    (hFirst : M 0 0 = some (some 1, Stmt.write 1 Dir.right)) :
    qd M qw ∧ qp M [h1, h0] := by
  have hm0 : qd M qw := by
    intro q a m hget
    fin_cases q <;> fin_cases a <;> simp [qw, Table.set, Table.empty, Table.get] at hget
    subst hget; exact hFirst
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact qQ hm0 qj ⟨1, 1, false⟩ rfl
  refine ⟨hm0, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ru : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨0, 0, false⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rv : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨0, 0, true⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rx : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨0, 1, false⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ry : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨0, 1, true⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := [581126808933056, 1128322474119360, 1128253754642624, 1128322474119360, 15015491880075510186898946478850717058093775717941504182871393619228524798168863546189639835146878392895538587725045139440929684222820542526466613866241278586469217875186788591392578895271827550139313880439039660247206738217451393800977645008522128206071040499559113, 581126808933056, 
    105707806462144, 105639086985408, 105707806462144, 105707806462144, 105707806462144, 105639086985408, 
    105639086985408, 316814102237376]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rz : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨1, 0, false⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rA : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨1, 0, true⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rB : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨1, 1, false⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rC : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨1, 1, true⟩, none, none, none, none⟩ false 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rD : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨2, 0, false⟩, none, none, none, none⟩ true 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := [581109361414848, 581109361414848, 1128184900814913, 1128184900814913, 1128184900814913, 2923036725960399411570803720320673941019284768323, 
    531501965722252339719153175654159251103778906999082824030257485097444703186735447947230234696465436485, 531501965722252339719151417920491632846355695692230589857010064919822704877929039688216898808770383685, 431146266529984, 290546217128128, 290546217128128, 159446651507392, 
    532021042251963798731965620843914660663169648485005929422598483252240207020844195607059036158924715909, 581659116704448, 16674316292597265155222679164062872373172622608473529395681906152780268677168032826024924160652992964, 1464361709306320934963098673473112513624483631938, 1134988351509440, 91522608147619868755361059175053342544677114690, 
    291388055360448, 3957286424721394476491768881696603703764949270905187351725092416484938602254341605000608921473148624328576453730065294062537993615305547357433809825212569514415307217903726151, 563517175370432, 563517175370432, 581109361414848, 82068536038336, 
    172503365325760, 290838300070848, 1128184900814913, 1128665937152065, 1136981262478145, 1128322474055873, 
    1128322474055873, 1128184900814913, 1128185035102401, 1128185169455937, 290554815451584, 290554815451584, 
    2923728051605758559929334276757643509464395952962, 290554815451584, 290838300070848]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rE : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨2, 0, true⟩, none, none, none, none⟩ true 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := [1161155280179392, 1161155280179392, 316943089803585, 3957287367290623150376993181293177581232129622381614393266729986514201454050778545139661153342885552570287911092679810267054892737660227276090257754711954441325520718842001991, 3957286659672668510067584957861248333657285160243249910408799709717896157840201095734624724798287357474680439320908363175653193101711044063198721783208836002983090567448538695, 1128655334084800, 
    1128655334084800, 565715984715968, 581109629850304, 581109629850304, 290545948692672, 290545948692672, 
    1128872230260928, 565715984715968, 567915070886080, 567915070886080, 563516890157248, 563516890157248, 
    581109629850304, 290838300070848, 1143784423564097, 532021042251963798731965620843914660663169648485006639712394246743212552494271244372655613984177931140, 3957769494445566912370758382200966777530261105346134769815185518576246753930801280115989168238267472875799748387237377433073812207041673581597359762669144234862380580899610182, 129824574333740104425167142368023059422853181824057013567169384693827191327804494341828882729285124, 
    1134988330541889, 290554815451584, 290554815451584, 290554815451584, 290838300070848]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rq : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨2, 1, false⟩, none, none, none, none⟩ true 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := [1161157566337216, 1161221986717888, 1161359425540288, 1161359425540288, 106105090934849, 106105090934849, 
    106105090934849, 246842713512129, 106105090934849, 1161234884202944, 1161234884202944, 1161368023863744, 
    106105090934849, 188397414118873100197553748895780383986991256386, 106105090934849, 106105090934849, 1161234884202944, 457547442557376, 
    457547442557376, 316943093993920, 736462602516499213040503699108864369391046792002, 1161368024650176, 308439076049856, 581109361414848, 
    531503961561272569452951749475123106869455569377671845041723825986827184039449626490571548602399224132, 308439076049856, 581109361414848, 581109361414848, 581109361414848, 572313276781504, 
    581109361414848, 16611463206231790331582690966734974737471449320484367448153671820150081905605332790751894830366355780, 736462602516499213080117780366001041804626006850, 581109361414848, 290563422163904, 581109361414848, 
    581109361414848, 581659116311232, 581659116704448, 581659116704448, 581659116704448, 149825933808576, 
    149825933808576, 290563422163904, 105639086983233, 105639086983233, 105639086983233, 18159407993536, 
    73671846727872, 73671846727872, 565716454490689, 565716454490689, 426748220018880, 286148170617024, 
    286148170617024, 849377301106880, 431146266529984, 290546217128128, 290546217128128, 1143646997320384, 
    1143646997320384, 1143784436142784, 1136981222691776, 1139248963392448, 1134988351509440, 3957316615499415517322473052542012611435118212817491353968827319353173983327911198720849795181688707672200805286193057908795202725746795873449748221325188210857160593307522630, 
    291388055360448, 1464361710667450402646891213100412564074823488322, 581109361414848, 581109361414848, 581109361414848, 563517175370432, 
    563517175370432, 563517175370432, 581109361414848, 581109361414848, 290838300070848, 290563422163904, 
    105776525936705, 105639086983233, 105639086983233, 106120123320385, 105776525936705, 105639086983233, 
    105776660224193, 589699837819074158287220369446635233125573938845594946456487701420350195613453933173288921160720072836, 581395120223413659886868525052209452322863570162498957649666945056664595504295243361760546173397254276, 105639086983233, 105776660224193, 589699837819074158287220465640199794940294362884597382124424433202081580026956498315423974357863669892, 
    581395120223413659886868621239904078869638619700288133456737066691086311210532893032621910617346973828, 532021042251963798731965620843914660663169648479546287519980094215868123512504299566219673797433705348, 290838300070848, 290554815451584, 290554815451584, 290554815451584, 
    290554815451584, 284378648310721, 426761117503936, 426761117503936, 290413077336256, 439955257037248, 
    129777547423926009027780781102565142315753704806743011155612044840742836114666054625206608928492932, 456741910946662225458538112658494983610761761602, 365398058617465896121540455778301290630143300418, 431159164015040, 290554815451584, 581659116442304, 
    1464361710667450402963803863157469914448999289666, 73669701341376, 73669701341376, 565716454490689, 565716454490689, 426761117503936, 
    286156768940480, 426761117503936, 426761117503936, 286156768940480, 431159164015040, 290554815451584, 
    431159164015040, 290554815451584]) (b := []) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rr : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, some ⟨2, 1, true⟩, none, none, none, none⟩ true 105 ⟨2, 128, ⟨1, [], 1, []⟩⟩ [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine q7 (holesLeft := 5) (a := [1161155217264832, 106105090937024, 1128307779702976, 1128307779702976, 1128307779702976, 45850507075851016982751834583598193081862603587, 
    1161155217264832, 1161155217264832, 106105090937024, 532345381924043839394587230492806517394944262445253665740865389220736974648421308766548507950848426116, 106105090937024, 1161292859838656, 
    3957302463140322436542402174683200916258089672011917355559166374409163749091216060446009074714730168038905447502576930027549740135862058419009548330815682684665102126337187399, 3957287367290623150376993181293177581232129622381614393266729986514201454050791361061876678802668496104250857700685408096806718895998304230412273175908066474902569977934477895, 1128307779702976, 457547434176961, 316943089803585, 1161368023863744, 
    1161368023732672, 316943093993920, 106105090937024, 28545062747135879611981275997201408024666728259, 581101039915712, 290279660720320, 
    1128314423480512, 290279660720320, 290279660720320, 106257562472640, 88527938261184, 105639086985408, 
    532021042251963798731963863875199192775619027109560563231813219623429323576231760576498170195309680517, 283957741494593, 123665204429260709806041275404950103065106979026191378487038295388898089591471735168618940557823341924341520086562248204855010652905201657362452802922227806022642216904685638, 290563422163904, 730778694777745561334076001686425548472860021314, 565716456575168, 
    567915477733568, 581109629850304, 581109629850304, 581109629850304, 3957340444165487474036938791759970686300609644169948882690801370744384113732836207528973167188416396582237469887527930688413996308531199424283696720121610577241020721717542471, 565716186063681, 
    290546217128128, 290546217128128, 88669672181952, 158896745353408, 18159122780352, 158896745353408, 
    18159122780352, 18159122780352, 105639086985408, 105776660222144, 2928714552130814282839884467681046390902993476163, 80007553618880, 
    88527938261184, 105639086985408, 105776660222144, 583925458845267980548670224145544649568109144810015688354033560872949846404049398995099094222127236, 583925458845267980549659432351538066009591863149056888761494648040157606832698681643439038564417668, 105639086985408, 
    105639086985408, 158896745353408, 158896745353408, 532021042251963798731965620843914660663169648479545221391641475968973088515680371957261949192268535685, 4112351938858656001185412475612465082423592798455277399872199051955922579257854841082997470392138107279246824442444044451257095498342511447428996481740066222998843999335177799, 286577688318656, 
    365733616413773074022053383008713676831047304003, 366090429698079031676071808354574480342215836483, 290838300070848, 33218933866359176793898874005847856646070458194280397541626543925445923120746363771358975230639292548, 286577688318656, 299634384704192, 
    308705900893120, 18159122780352, 18159122780352, 736462597040100518018546133232067285629592933186, 563517427028160, 565716456575168, 
    567915477733568, 563517427028160, 567915477733568, 567915477733568, 581109629850304, 563517427028160, 
    581109629850304, 581109629850304, 129777054357776070719013316393620869763460942033091475333682923451212570394884526854789937924158980, 1148045031257025, 1143784423564097, 1134988330541889, 
    706865991283649, 565716186063681, 145419280585152, 286156768940480, 149817327096256, 290554815451584, 
    290554815451584, 149817327096256, 290554815451584, 290838300070848]) (b := []) (by decide) ?_
  decide +kernel

private theorem tv_b5 : qc ⟨some ⟨1, 1, false⟩, none, some ⟨1, 0, true⟩, none, none, none, none, none⟩ false 106 ⟨1, 129, ⟨1, [1], 0, []⟩⟩ [⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine rl (q := 1) (a := 1) (rem' := 105) (cur' := ⟨2, 128, ⟨1, [], 1, []⟩⟩) (prev' := [⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [qb, rf, rg, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ru
  · exact rv
  · exact rx
  · exact ry
  · exact rz
  · exact rA
  · exact rB
  · exact rC
  · exact rD
  · exact rE
  · exact rq
  · exact rr

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem step_proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro M hFirst hSecond hRun _hUsed hForm hMissing hLoop hHalts
  have hNeSp0 := r8 M (by simp [hSecond])
  have hNeSp1 := r7 M (by simp [hSecond]) (by simp [hSecond])
  have hG : qs M := ⟨hRun, hForm, hMissing, hLoop, hHalts, hNeSp0, hNeSp1⟩
  obtain ⟨hm0, hv⟩ := ra hFirst
  let m : Move := ⟨1, 0, true⟩
  have hm_cmd : M 1 0 = m.command := hSecond
  have hm1 : qd M (qw.set 1 0 m) := qz hm0 hm_cmd
  have h01_base : qh qw := by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro q a m' hget
    fin_cases q <;> fin_cases a <;> simp [qw, Table.set, Table.empty, Table.get] at hget
    subst hget; exact Or.inr rfl
  have hprev01 : ∀ h ∈ [h1, h0], h.c.state = 0 ∨ h.c.state = 1 := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [h0, h1, qj, q4.move]
  have h01_1 : qh (qw.set 1 0 m) := qC h01_base (Or.inr rfl) (Or.inr rfl)
  exact tv_b5 M hG hm1 rfl hv (fun _ => ⟨h01_1, hprev01⟩)

end OMA.BB4H2

-- Step BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @pageman (adaptation); certificates from @hyprspacecoyote
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.BB4H2.step_proof
