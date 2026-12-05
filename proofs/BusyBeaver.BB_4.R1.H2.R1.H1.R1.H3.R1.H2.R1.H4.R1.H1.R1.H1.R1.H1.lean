import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Case `M 2 0 -> state 0` of the classification for the start `A0 = 0RB`, `B0 = 1LC`.
A kernel-checked search tree over the rows read in the first 107 steps of the blank run.
Every node is closed by one command of a packed stream:
`0` runs to the next undefined row and branches over its 16 values (if it is the last
undefined row the machine is total and the trivial closed language works),
`1` is one of the listed exception tables, `2` takes a two-reader (FAR) certificate,
`c + 3` is a translated-cycle witness contradicting the cycle hypothesis.
The FAR checker and its soundness are the ones of the merged BB_4 proofs.
-/

namespace OMA.BB4C0toA

open Turing Turing.BusyBeaver

private abbrev Symbol := Fin 2
private abbrev State := Fin 4
private abbrev Machine4 := Machine Symbol State

private structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

private structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move

private def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

private def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

private def Move.flip (m : Move) : Move := { m with left := !m.left }

private def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

private theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

private theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

private theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

private structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

private def startPos : Position := ⟨0, [], 0, []⟩

private def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

private def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

private theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

private def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

private theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

private def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

private theorem view_start : startPos.view = Machine.init [] := rfl

private def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

private def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

private theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

private theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

private structure TapeDFA where
  extraStates : ℕ
  code : ℕ

private abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

private def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

private structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

private abbrev Node (cert : Certificate) := Option (State × Fin cert.dfa.size)

private def nodeId (cert : Certificate) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

private def Certificate.edgeRow (cert : Certificate) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

private def Certificate.edge (cert : Certificate) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

private theorem edge_none (cert : Certificate) (a : Symbol) (q : Node cert) :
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

private def Certificate.onBlank (cert : Certificate) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

private def unpack (val : ℕ) : Certificate :=
  let extra := val / 2 % 16
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 32 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 32 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

private def nodes (cert : Certificate) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

private theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

private theorem allNodes {cert : Certificate} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

private def checkBlank (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (nodeId cert q) || cert.onBlank q
      else true

private def checkAt (tb : Table) (cert : Certificate) (q : State) (a : Symbol)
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

private def checkMachine (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

private def checkCertificate (tb : Table) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

private def CertProp (N : Machine4) : Prop :=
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

private theorem cert_of_checkCertificate {N : Machine4} {tb : Table} {val : ℕ}
    (hm : Matches N tb) (h : checkCertificate tb val = true) : CertProp N := by
  unfold checkCertificate at h
  have ⟨hb, hcm⟩ := Bool.and_eq_true_iff.mp h
  split at hcm
  · exact cert_of_flipped hm hb hcm
  · exact cert_of_unflipped hm hb hcm
end CertSound

private def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

private def stepLoop (tb : Table) : ℕ → Position → Option (ℕ × Position)
  | 0, _ => none
  | rem + 1, cur =>
    match tb.get cur.state cur.head with
    | none => some (rem + 1, cur)
    | some m => stepLoop tb rem (cur.move m)

private def runTo (tb : Table) : ℕ → Position → Option Position
  | 0, cur => some cur
  | n + 1, cur =>
    match tb.get cur.state cur.head with
    | none => none
    | some m => runTo tb n (cur.move m)

private structure SPos where
  state : State
  fr : List Symbol
  head : Symbol
  cs : List Symbol

private def symStep (tb : Table) (side : Bool) (s : SPos) : Option SPos :=
  match tb.get s.state s.head with
  | none => none
  | some m =>
    match m.left == side, s.fr with
    | true, [] => none
    | true, x :: xs => some ⟨m.state, xs, x, push m.write s.cs⟩
    | false, fr => some ⟨m.state, m.write :: fr, symHead s.cs, s.cs.tail⟩

private def symRun (tb : Table) (side : Bool) : ℕ → SPos → Option SPos
  | 0, s => some s
  | n + 1, s =>
    match symStep tb side s with
    | none => none
    | some s' => symRun tb side n s'

private def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | n + 1, l => symHead l :: takePad n l.tail

private def listBeq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listBeq xs ys
  | _, _ => false

private def loopEnd (ell : ℕ) (pos : Position) (w cs : List Symbol) (s : SPos) : Bool :=
  Nat.beq s.state.val pos.state.val && Nat.beq s.head.val pos.head.val &&
    listBeq s.cs cs && listBeq (s.fr.take ell) w

private def loopFrom (tb : Table) (side : Bool) (ell p : ℕ) (pos : Position) (fr cs : List Symbol) : Bool :=
  match symRun tb side p ⟨pos.state, takePad ell fr, pos.head, cs⟩ with
  | none => false
  | some s => loopEnd ell pos (takePad ell fr) cs s

private def checkLoop (tb : Table) (c : ℕ) : Bool :=
  Nat.blt 0 (Nat.mod (Nat.div c 256) 128) &&
  Nat.ble (Nat.add (Nat.div c 32768) (Nat.mod (Nat.div c 256) 128)) 107 &&
  match runTo tb (Nat.div c 32768) startPos with
  | none => false
  | some pos =>
    match Nat.beq (Nat.mod c 2) 1 with
    | true => loopFrom tb true (Nat.mod (Nat.div c 2) 128) (Nat.mod (Nat.div c 256) 128) pos pos.ls pos.rs
    | false => loopFrom tb false (Nat.mod (Nat.div c 2) 128) (Nat.mod (Nat.div c 256) 128) pos pos.rs pos.ls

private def Table.onlyHole (tb : Table) (q : State) (a : Symbol) : Bool :=
  (List.finRange 4).all fun q' => (List.finRange 2).all fun a' =>
    (Nat.beq q'.val q.val && Nat.beq a'.val a.val) || (tb.get q' a').isSome

private def mv (z r s : ℕ) : Option Move :=
  if z / 17 ^ (2 * r + s) % 17 = 16 then none
  else some ⟨Fin.ofNat 4 (z / 17 ^ (2 * r + s) % 17 / 4),
    Fin.ofNat 2 (z / 17 ^ (2 * r + s) % 17 / 2), decide (z / 17 ^ (2 * r + s) % 17 % 2 = 0)⟩

private def tbOf (z : ℕ) : Table :=
  ⟨mv z 0 0, mv z 0 1, mv z 1 0, mv z 1 1, mv z 2 0, mv z 2 1, mv z 3 0, mv z 3 1⟩

private def entryOf (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

private def excList : List ℕ :=
  [394870650, 515740378, 1336417724, 1408830431, 1627390098, 2446657396,
   2452336858, 2460855813, 2460855983, 3133858477, 3267241361, 3267325035,
   3267408318, 3267408386, 3672067699, 3673413691, 3673413861, 4079576433,
   4093775003, 4100731862, 4498257380, 5439716071, 5439804454, 5453953928,
   6745900956, 6775658997, 6778655859, 6852444036]

private def tableEq (tb tb' : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    decide (tb.get q a = tb'.get q a)

private def checkExc (tb : Table) : Bool :=
  (stepLoop tb 107 startPos).isNone && excList.any fun z => tableEq tb (tbOf z)

private abbrev Stream := ℕ × List ℕ

private def checkMoves (f : Move → Stream → Option Stream) : List Move → Stream → Option Stream
  | [], st => some st
  | m :: ms, st =>
    match f m st with
    | none => none
    | some st' => checkMoves f ms st'

private def checkTree : ℕ → Table → ℕ → Position → Stream → Option Stream
  | 0, _, _, _, _ => none
  | fuel + 1, tb, rem, cur, st =>
    match Nat.mod st.1 4194304 with
    | 0 =>
      match stepLoop tb rem cur with
      | none => none
      | some hole =>
        match tb.onlyHole hole.2.state hole.2.head with
        | true => some (Nat.div st.1 4194304, st.2)
        | false =>
          checkMoves (fun m st' => checkTree fuel (tb.set hole.2.state hole.2.head m) hole.1 hole.2 st')
            moves16 (Nat.div st.1 4194304, st.2)
    | 1 =>
      match checkExc tb with
      | true => some (Nat.div st.1 4194304, st.2)
      | false => none
    | 2 =>
      match st.2 with
      | [] => none
      | v :: rest =>
        match checkCertificate tb v with
        | true => some (Nat.div st.1 4194304, rest)
        | false => none
    | c + 3 =>
      match checkLoop tb c with
      | true => some (Nat.div st.1 4194304, st.2)
      | false => none

private def baseTable (w : Symbol) (l : Bool) : Table :=
  ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, w, l⟩, none, none, none⟩

private theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

private theorem checkMoves_each {f : Move → Stream → Option Stream} {ms : List Move}
    {a b : Stream} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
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

private theorem multiStep_step {M : Machine4} {c c' : Cfg Symbol State} (h : M.step c = some c') (n : ℕ) :
    M.multiStep c (n + 1) = M.multiStep c' n := by
  show (Option.bind · M.step)^[n + 1] (some c) = (Option.bind · M.step)^[n] (some c')
  rw [Function.iterate_succ_apply]
  show (Option.bind · M.step)^[n] (M.step c) = _
  rw [h]

private theorem runTo_sound {M : Machine4} {tb : Table} (hm : Matches M tb) :
    ∀ (n : ℕ) (cur pos : Position), runTo tb n cur = some pos →
      M.multiStep cur.view n = some pos.view := by
  intro n
  induction n with
  | zero =>
    intro cur pos h
    simp only [runTo, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro cur pos h
    rw [runTo] at h
    cases ht : tb.get cur.state cur.head with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [multiStep_step (step_move hm cur m ht)]
      exact ih _ _ h

private theorem stepLoop_sound {M : Machine4} {tb : Table} (hm : Matches M tb) :
    ∀ (rem : ℕ) (cur : Position) (step : ℕ) (hole : ℕ × Position),
      M.multiStep (Machine.init []) step = some cur.view → step + rem = 107 →
      stepLoop tb rem cur = some hole →
      tb.get hole.2.state hole.2.head = none ∧ ∃ step', step' < 107 ∧ step' + hole.1 = 107 ∧
        M.multiStep (Machine.init []) step' = some hole.2.view := by
  intro rem
  induction rem with
  | zero => intro cur step hole _ _ h; simp [stepLoop] at h
  | succ rem ih =>
    intro cur step hole hrun hsum h
    rw [stepLoop] at h
    cases ht : tb.get cur.state cur.head with
    | none =>
      simp only [ht, Option.some.injEq] at h
      subst h
      exact ⟨ht, step, by omega, hsum, hrun⟩
    | some m =>
      simp only [ht] at h
      have hnext : M.multiStep (Machine.init []) (step + 1) = some (cur.move m).view := by
        rw [Machine.multiStep_succ, hrun]
        exact step_move hm cur m ht
      exact ih _ (step + 1) hole hnext (by omega) h

private theorem stepLoop_none {M : Machine4} {tb : Table} (hm : Matches M tb) :
    ∀ (rem : ℕ) (cur : Position) (step : ℕ),
      M.multiStep (Machine.init []) step = some cur.view → stepLoop tb rem cur = none →
      ∀ j, j < rem → ∃ pos : Position,
        M.multiStep (Machine.init []) (step + j) = some pos.view ∧
        tb.get pos.state pos.head ≠ none := by
  intro rem
  induction rem with
  | zero => intro cur step _ _ j hj; omega
  | succ rem ih =>
    intro cur step hrun h j hj
    rw [stepLoop] at h
    cases ht : tb.get cur.state cur.head with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      cases j with
      | zero => exact ⟨cur, hrun, by rw [ht]; simp⟩
      | succ j =>
        have hnext : M.multiStep (Machine.init []) (step + 1) = some (cur.move m).view := by
          rw [Machine.multiStep_succ, hrun]
          exact step_move hm cur m ht
        have := ih _ (step + 1) hnext h j (by omega)
        rwa [show step + 1 + j = step + (j + 1) by omega] at this

private def cfgOf (q : State) (a : Symbol) (side : Bool) (w : List Symbol) (f t : ListBlank Symbol) :
    Cfg Symbol State :=
  ⟨some q, if side then ⟨a, w.foldr ListBlank.cons t, f⟩ else ⟨a, f, w.foldr ListBlank.cons t⟩⟩

private def SPos.view (side : Bool) (t : ListBlank Symbol) (s : SPos) : Cfg Symbol State :=
  cfgOf s.state s.head side s.fr (ListBlank.mk s.cs) t

private def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
      M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
      ∃ q' z, M q a = some (some q', z)

private def FormHyp (M : Machine4) : Prop :=
  ∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)

private def LoopHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool) (w : List Symbol) (f : ListBlank Symbol),
    0 < p → i + p ≤ 107 →
    (∃ t, M.multiStep (Machine.init []) i = some (cfgOf q a side w f t)) →
    ¬ ∀ t, ∃ u, M.multiStep (cfgOf q a side w f t) p = some (cfgOf q a side w f u)

private theorem symStep_sound {M : Machine4} {tb : Table} (hm : Matches M tb) {side : Bool} {s s' : SPos}
    (h : symStep tb side s = some s') (t : ListBlank Symbol) :
    M.step (s.view side t) = some (s'.view side t) := by
  obtain ⟨st, fr, hd, cs⟩ := s
  unfold symStep at h
  cases ht : tb.get st hd with
  | none => simp [ht] at h
  | some m =>
    have he := hm st hd m ht
    obtain ⟨q, w, l⟩ := m
    simp only [ht] at h
    cases side <;> cases l <;> cases fr <;> simp at h <;> subst h <;>
      simp [SPos.view, cfgOf, Machine.step, he, Move.command, Tape.write, Tape.move, mk_push,
        symHead_eq_headI]

private theorem symRun_sound {M : Machine4} {tb : Table} (hm : Matches M tb) {side : Bool}
    (t : ListBlank Symbol) :
    ∀ (n : ℕ) (s s' : SPos), symRun tb side n s = some s' →
      M.multiStep (s.view side t) n = some (s'.view side t) := by
  intro n
  induction n with
  | zero =>
    intro s s' h
    simp only [symRun, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro s s' h
    rw [symRun] at h
    cases hs : symStep tb side s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rw [multiStep_step (symStep_sound hm hs t)]
      exact ih _ _ h

private theorem takePad_foldr : ∀ (n : ℕ) (l : List Symbol),
    (takePad n l).foldr ListBlank.cons (ListBlank.mk (l.drop n)) = ListBlank.mk l := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil =>
      have h := ih []
      simp only [List.drop_nil] at h
      show ListBlank.cons 0 ((takePad n []).foldr ListBlank.cons (ListBlank.mk [])) = _
      rw [h]
      exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))
    | cons x xs =>
      show ListBlank.cons x ((takePad n xs).foldr ListBlank.cons (ListBlank.mk (xs.drop n))) = _
      rw [ih xs]
      exact ListBlank.cons_mk x xs

private theorem listBeq_eq : ∀ (xs ys : List Symbol), listBeq xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [listBeq] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [listBeq] at h
    | cons y ys =>
      simp only [listBeq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih ys h.2]

private theorem loopFrom_sound {M : Machine4} {tb : Table} (hm : Matches M tb) (loop : LoopHyp M)
    {side : Bool} {ell p i : ℕ} {pos : Position} {fr cs : List Symbol}
    (hp : 0 < p) (hip : i + p ≤ 107)
    (hrun : M.multiStep (Machine.init []) i =
      some (cfgOf pos.state pos.head side (takePad ell fr) (ListBlank.mk cs)
        (ListBlank.mk (fr.drop ell))))
    (h : loopFrom tb side ell p pos fr cs = true) : False := by
  unfold loopFrom at h
  cases hs : symRun tb side p ⟨pos.state, takePad ell fr, pos.head, cs⟩ with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, loopEnd, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine loop i p pos.state pos.head side (takePad ell fr) (ListBlank.mk cs) hp hip ⟨_, hrun⟩ ?_
    intro t
    have hsr := symRun_sound hm t p _ _ hs
    obtain ⟨st, sfr, shd, scs⟩ := s
    have e1 : st = pos.state := Fin.ext (Nat.eq_of_beq_eq_true h1)
    have e2 : shd = pos.head := Fin.ext (Nat.eq_of_beq_eq_true h2)
    have e3 : scs = cs := listBeq_eq _ _ h3
    have e4 : sfr.take ell = takePad ell fr := listBeq_eq _ _ h4
    have hfr : sfr = takePad ell fr ++ sfr.drop ell := by
      rw [← e4]
      exact (List.take_append_drop ell sfr).symm
    refine ⟨(sfr.drop ell).foldr ListBlank.cons t, ?_⟩
    have hv : SPos.view side t ⟨st, sfr, shd, scs⟩ =
        cfgOf pos.state pos.head side (takePad ell fr) (ListBlank.mk cs)
          ((sfr.drop ell).foldr ListBlank.cons t) := by
      subst e1 e2 e3
      generalize sfr.drop ell = v at hfr
      subst hfr
      simp [SPos.view, cfgOf, List.foldr_append]
    rw [hv] at hsr
    exact hsr

private theorem checkLoop_sound {M : Machine4} {tb : Table} (hm : Matches M tb) (loop : LoopHyp M)
    {c : ℕ} (h : checkLoop tb c = true) : False := by
  unfold checkLoop at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hp, hip⟩, h⟩ := h
  have hp' : 0 < Nat.mod (Nat.div c 256) 128 := Nat.le_of_ble_eq_true hp
  have hip' : Nat.div c 32768 + Nat.mod (Nat.div c 256) 128 ≤ 107 := Nat.le_of_ble_eq_true hip
  cases hr : runTo tb (Nat.div c 32768) startPos with
  | none => simp [hr] at h
  | some pos =>
    simp only [hr] at h
    have hrun : M.multiStep (Machine.init []) (Nat.div c 32768) = some pos.view :=
      runTo_sound hm _ _ _ hr
    cases hside : Nat.beq (Nat.mod c 2) 1 with
    | true =>
      simp only [hside] at h
      refine loopFrom_sound hm loop hp' hip' ?_ h
      rw [hrun]
      simp [Position.view, cfgOf, takePad_foldr]
    | false =>
      simp only [hside] at h
      refine loopFrom_sound hm loop hp' hip' ?_ h
      rw [hrun]
      simp [Position.view, cfgOf, takePad_foldr]

private theorem total_sound {M : Machine4} {tb : Table} (hm : Matches M tb) {q : State} {a : Symbol}
    (hq : ∃ q' z, M q a = some (some q', z)) (h : tb.onlyHole q a = true) : CertProp M := by
  have hall : ∀ q0 a0, ∃ r w d, M q0 a0 = some (some r, Stmt.write w d) := by
    intro q0 a0
    have hh := allFin (allFin h q0) a0
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hh
    rcases hh with ⟨h1, h2⟩ | h3
    · have e1 : q0 = q := Fin.ext (Nat.eq_of_beq_eq_true h1)
      have e2 : a0 = a := Fin.ext (Nat.eq_of_beq_eq_true h2)
      subst e1 e2
      obtain ⟨q', z, hz⟩ := hq
      obtain ⟨w, d⟩ := z
      exact ⟨q', w, d, hz⟩
    · obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp h3
      exact ⟨m.state, m.write, if m.left then Dir.left else Dir.right, hm q0 a0 m hm'⟩
  refine ⟨1, 1, 0, 0, fun _ i => i, fun _ j => j, fun _ _ _ _ => true, rfl, rfl, rfl, ?_⟩
  intro q0 a0 s t i j _
  obtain ⟨r, w, d, hr⟩ := hall q0 a0
  refine ⟨r, w, d, hr, ?_⟩
  cases d <;> rfl

private theorem get_tbOf (z : ℕ) (q : State) (a : Symbol) : (tbOf z).get q a = mv z q.val a.val := by
  fin_cases q <;> fin_cases a <;> rfl

private theorem matches_tbOf (z : ℕ) : Matches (entryOf z) (tbOf z) := by
  intro q a m h
  rw [get_tbOf] at h
  unfold mv at h
  unfold entryOf Move.command
  by_cases hk : z / 17 ^ (2 * q.val + a.val) % 17 = 16
  · simp [hk] at h
  · simp only [hk, if_false, Option.some.injEq] at h ⊢
    subst h
    simp

private theorem entryOf_none (z : ℕ) (q : State) (a : Symbol) (h : (tbOf z).get q a = none) :
    entryOf z q a = none := by
  rw [get_tbOf] at h
  unfold mv at h
  unfold entryOf
  by_cases hk : z / 17 ^ (2 * q.val + a.val) % 17 = 16
  · simp [hk]
  · simp [hk] at h

private theorem exc_sound {M : Machine4} {tb : Table} (hm : Matches M tb) (used : UsedHyp M)
    (form : FormHyp M) (hne : ∀ z ∈ excList, M ≠ entryOf z) (h : checkExc tb = true) : False := by
  unfold checkExc at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hnone : stepLoop tb 107 startPos = none := Option.isNone_iff_eq_none.mp h1
  obtain ⟨z, hz, hzeq⟩ := List.any_eq_true.mp h2
  have heq : ∀ q a, tb.get q a = (tbOf z).get q a := fun q a =>
    of_decide_eq_true (allFin (allFin hzeq q) a)
  apply hne z hz
  funext q a
  cases hg : tb.get q a with
  | none =>
    have hM : M q a = none := by
      rcases form q a with h0 | hq
      · exact h0
      · exfalso
        obtain ⟨i, hi, t, hrun, hhead⟩ := (used q a).mpr hq
        obtain ⟨pos, hpos, hdef⟩ := stepLoop_none hm 107 startPos 0 rfl hnone i hi
        rw [Nat.zero_add, hrun] at hpos
        simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hpos
        obtain ⟨hq', ht⟩ := hpos
        subst ht
        have hh : pos.head = a := hhead
        subst hh
        subst hq'
        exact hdef hg
    rw [hM, entryOf_none z q a ((heq q a).symm.trans hg)]
  | some m =>
    rw [hm q a m hg, matches_tbOf z q a m ((heq q a).symm.trans hg)]

private theorem checkTree_sound {M : Machine4} (used : UsedHyp M) (form : FormHyp M) (loop : LoopHyp M)
    (hne : ∀ z ∈ excList, M ≠ entryOf z) :
    ∀ (fuel : ℕ) (tb : Table) (rem : ℕ) (cur : Position) (st st' : Stream),
      checkTree fuel tb rem cur st = some st' → Matches M tb →
      ∀ step, step + rem = 107 → M.multiStep (Machine.init []) step = some cur.view →
      CertProp M := by
  intro fuel
  induction fuel with
  | zero => intro tb rem cur st st' h; simp [checkTree] at h
  | succ fuel ih =>
    intro tb rem cur st st' h hm step hsum hrun
    rw [checkTree] at h
    split at h
    · split at h
      · simp at h
      · rename_i hole hsl
        obtain ⟨hget, step', hlt, hsum', hrun'⟩ := stepLoop_sound hm _ _ _ _ hrun hsum hsl
        have hq := (used hole.2.state hole.2.head).mp ⟨step', hlt, _, hrun', rfl⟩
        split at h
        · rename_i hone
          exact total_sound hm hq hone
        · obtain ⟨q', z, hz⟩ := hq
          obtain ⟨w, d⟩ := z
          let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
          have hcmd : M hole.2.state hole.2.head = m.command := by
            cases d <;> simpa [m, Move.command] using hz
          obtain ⟨x, y, hxy⟩ := checkMoves_each h (mem_moves16 m)
          exact ih _ _ _ _ _ hxy (matches_set hm hcmd) step' hsum' hrun'
    · split at h
      · rename_i hexc
        exact (exc_sound hm used form hne hexc).elim
      · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i hc
          exact cert_of_checkCertificate hm hc
        · simp at h
    · split at h
      · rename_i hl
        exact (checkLoop_sound hm loop hl).elim
      · simp at h

private theorem matches_base {M : Machine4} (hA : M 0 0 = some (some 1, .write 0 .right))
    (hB : M 1 0 = some (some 2, .write 1 .left)) {w : Symbol} {l : Bool}
    (hC : M 2 0 = some (some 0, Stmt.write w (if l then Dir.left else Dir.right))) :
    Matches M (baseTable w l) := by
  intro q a m h
  fin_cases q <;> fin_cases a <;> simp [baseTable, Table.get] at h <;> subst h <;>
    first | exact hA | exact hB | exact hC

private theorem tree_sound {M : Machine4}
    (hA : M 0 0 = some (some 1, .write 0 .right))
    (hB : M 1 0 = some (some 2, .write 1 .left))
    (used : UsedHyp M) (form : FormHyp M) (loop : LoopHyp M)
    (hne : ∀ z ∈ excList, M ≠ entryOf z) (w : Symbol) (l : Bool) (st : Stream)
    (hsome : (checkTree 8 (baseTable w l) 107 startPos st).isSome = true)
    (hC : M 2 0 = some (some 0, Stmt.write w (if l then Dir.left else Dir.right))) :
    CertProp M := by
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.mp hsome
  exact checkTree_sound used form loop hne _ _ _ _ _ _ hst (matches_base hA hB hC) 0
    (Nat.zero_add 107) rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0 : (checkTree 8 (baseTable 0 false) 107 startPos
    (741840200709036312799180564056995943490682334401344275536008850276299193253286063018485732450661363980381965365038092246819395019927028729099821028756924580761889672848440645691200710621696078394780022596237318111335270477020769292390621312619871997085943025189481187175591561202923971055685843166778672488589290153052789782527869644968151826327373605026447654669503277793110747915628435300484297692699794839563325304490209190898832058739003703628131382139789651795950822392177518716998801004027692207188900061040228635974540750511310718605552297963051162338068398733797619622706923777104541968072419690064407739877415105758457410583744518194846626791447984899658301364772737720910095469695527251728748355049835386761757346598780747089985156169588002465872071880279434089224346477863821400293186099678820370468561513700406592195407558378809219919440837764724205788769938362933852977353717473113206460465426409078446985499317657346019992788510526987982544868327906342907806858910971127045776612967926704398007853192330767009625228790897556941043255537756863506013050753702776142080492714596001543684512109544627929655415600354723000494769845088417481620263913960655328186862484381796418761873311081722726975978569414672956116551923995334801359214899487460599896181736030360892663090169782651780524700049376671407918535524003642671078698755798570023212560313523697894834893039762164288798339546326084670872546965413012611609171332733595569347336946450194818417491292276215622001419395310511915255929127144557389206263835455465402689582366323819735105301823351127700176621978517096042867572783027505497351125039809363120268904177946834904676247232944847755013875648338026770703898085160623885507497655416407421298098365996940534299972394039271151487003361621309377789094027801059695767602920345475752202624901062064758796893306415094604777150628915141135700868877833226964969149348708536535432899073567754877449048492067737846213697318939772391414492301760755885541007158922191311313468056401632885788194921180965620124893466592231164492665833967037231585153571555662252717737299178185497745167219451112143479732843990099471346063859396299523016448306824286785419603765931132535926883054721260906815514428723450118883327018415712669555930720208624424810842785429818284914637948131813980251268707038146213644822274258770870171688481523233341458789317084167135108601768657984576357481962670340473337278724694826667232854890682513826673517549660094374050429618545453242668251710200118214524869332978792160943143097222651852747678353884587165494434488587715017523745696321765154152329863740096610967695704152492141694496879131646568661558663503232030389584525083500784348744982954827776954966972696460100028197035740581792183861532227100609657387452803295561547066941622376167775542772187891803042384584357388299102138792628593524498155813826735525601528368855990237877609735427103450396986958643423087707990777039894860846380284996091127378170816037856726337623837074087849594238221005082080038618135955283323999849764252919190529649280997315352734863808604074544758756906394416526516580916597863603114098180151486059661379359945917271177086194258304427890287152642860948723707186292976048802686952097116547611034554606313419948996547945645988646955939428236177566482394088925858358760196673573563764682014689368684964885087711651819360544088024574010911030973676453572639219108282381210423949544046231257775717921412330484930074883497250709153068096093761376106859725183118233796420810429931190303187688354495695482400027889202468967503360414614606549541862258592696511217068862045615075282401136802218982031966929993212090973413073317190851610067865229618082649239052760672291211368729697288654442283885346104531136548394652313155352333143987010041001994768751971630107625404641407953409706005417799031251852015957426105458957882475200919630320070495282035526494099013684238964951827071259604106113185088299435316266014021474998689877710033298829963842671379748717682410612286851190666517954786488971457094201240232736230548732007675277415687906857640473186459784559664156271364751608134092914528969155084182801003525910774535093719538402687743675971398203779310869345521580376342938142425507662745701984300342765336858146360550559895008261637593759850160578319744458574752557659239097985946183124345423552649372946928455618015428311451712714487143284532504957681697897389223159547768623070329109189038836656543655956440069365063821396865122789113021773050880839327179630664210537594923480480778010328222369426870214407173793226525855191045461179197073197455064813541808838038666642017589861127984834005879965556904880263018351774042806731589382714776642580597666270367047738257982967548585073242667320364765930533984491176846721453501925702978887480158863173321796091734959882838992784178692358668975077629308170938838821140570107409696523476579378602006132641195556807555971699585617957058806976963243996054362847927410356610812383677587929451288746427577965535568981912754707336823149202424459467838478965903848928897351226981696523092314279549216925743990261001882757280364485587959836143240557561294977473682113625520916270791274781782671647993251622450258463920213627563068085693020147508421663953764079888193410604833929183055613388686948471169448423348667695247820719537175657125591189221834419203598837465436818619267424160280191117902517835752103383400968409127393582816822171220586377390130445079968665075560672175427827346328180422527373602046405988823636001262716125063090524802590363338179204269524757270082464998866692149417969060850663154115661765141256035444320343905227717822661790693484549544402382396224602397126655686903385718872002322822724634788106065769999663940569476303273825877155472265895683166030725906741527884982732748890085518402273753091774055253542616932940886549690955991810331049292987097336742180223054624500090658050829385824068673097221603594168228062713859118965738068950816876083701856990473529871482707644519543784966836040207179144130359209481155770686629711229967344694093715489152034038781481849840437634495797699398192284493736170147442778817327662232855791894717914575609622972994603296079490819544057731416034957058168329730444077890089319412591755944420810893552057157877701925524804771193007943361005576222169506933062867219657353233047606971830253548943735659428254255729661143423566638164957243505125019453977142681101792003687378089358085665904162898503142130432262833883181304213970456686990743514187809605446208936129374976747094539952619791574467166607177161399641255090277182932929521734669499841630894644293741137077099764253114899044949396301625310816168947937970019058808148131095028344979596025254504435166122407449707886231273427139524337783283019012792217991899966553112857082901031456770744413695706245707144884778033918703588237111957365264484021612626536389588534969759386896395443317011428463164578045267096215374891042479024532377855106890784690844525483899013638060176233338923453084217194272709168768399949373689591772189779545871100599102963047148295285453186205771400873883264227843177830372325132044058318977917316672351346662262988086200244981598010229151995400905963324072932314625365722665160484473417887808978712507755996105452174613937385124524146452137580233009452313340713518895422070146019469346363590883849578042314350106764585336552982540133388547796735867059235806476746794672912793956252149540263598935733577217792758045202200064738461160834489079073127930268814625143962937084013765643527688312535107472078311863685117796344859803314433948042073674173920059933400217868615995767249248427733608723762951169184265538673699946731909508920891354649902883734008014168156862270647750964178603142281625221084094722391717575489433026347438951709355083514447867258509708904540378267671566475611362062477362598825692002736776946678470526419418744299312708907519502200937359248509276177930088227070761081139110683954905028775909773540595544559477599466948012759158357874582018636314609796017288941585849417103722126233662667975300130455867996238720347410034783459178211465791005177187561785411531147138060750032580076395482562917487076478846479920168698236960674644051288559225346456546195421292224984940705343190232779792178070243586416975552036102398064629084366524225558817337399404470576385939305444602472285263156809380591854087074964362722437904641770830271319872871770946893534291409519895096867693043594458381752317967530084527663717000887376652906379408974102683701141195054122062685518014992225059285208888184367473428019261274376890572769639861510543366827031362538107535709766411417545802137274055939379815520905914587468444980747735010447404237917984900292734416066761309462372789504735672657234795270398921909628138236706877325114560309387945691624089132499144076925421279971642297806758029420643783267444090601655002704813921093320935755792216600126699010807446035493959267112996993296543292511994171778957335882976968184140821470497913128023223427899367531601357675379125995863170998382002615762548068347132307640292276399498205891131251434531235322014334601048651451841374268345418056332995142759798524561920772708807958642878489236536424399846178295741375176283967680495107530871591470011220875891949749288282806529701300610484359259026349431640917182665694081137215173065330728141314912229839571768574988856741364042587128563821242371211972368845352985053700991919509145283020219572484567729796666425321434023268489804964903969398733402395837348906159002516939623058290560931048056070192264064267760613078790918965775534370135470106071967921849500962775601393995832678024497380050434370930041899372313040242575819953911209241780493947305253455805390886951478940685908850721627938500665457943950417306637624943527769465731753757859729654211720852694949957849844986347234404974233417034789011031418266360498582044061060722518564760092104344422014613978260974730963515402818308038879088239254297185176582319834627185633095270926103344834255470700608974173574158885242692873422175513697755075171603777345195321487150286887301453420931875035137909429720432241031967700125649311999606056909612364109564390140843173031064443320358759823954234958603408936885350970599880445342441664020206550964934873003902194486761816491305663391181728987215274584818896854012407985445192734454682374460037488018687027701338782080295857034227800013997772890674402143111837277197556519279877028744065547663230847687382897864963677147190398078428864996088284344152266222088791888755711710400096352234824149763663774265624306133895333413345392779651618180350359208984872032688581683824865668530416324340873227279719612705771658426469815745762284204620205200954820285364307637164529247323506459781655221676279678486043574512540654637823644601077679971729626292517816297352946707097175372116044251574571103748905324357243407310148975712709021847274731513253642413961667136492254026063885299444864658668069547701929874055400831828808734493536412164157991748919307685110820838291101714428003269403703492067117455760240620700487516731930983237345129258600849401197973222675498832919199156415684242259201613847083414908657444681343188433227472616341766877943620516109155051533954524681784008063557962033182485192134369693871709739192283666361076736367737533270639255436786502503930813603593629250084443919841716232216829514508413660228433243440282509492919152402151249750846247792648425866236414271886310713469201981339010950123555522470126990280354951493089116890210283088802243258603912956193356608587661165603935610913095647367975976593435356007547650953730768627531969711143195893408170527518160784781848688849485620102709153417977091731019245988348145019279002444211730552820793704038351108335263424831147287948325493077178383207446016320008000347096576453337020441248248362830332596010469676992075231503204729012168180371277013655285811299846047886387594412127821772717289875219066232456759781357863743831412846412796821227263320490825825942544097501906549617218725601098828105148604721480132642449263134710563356486893246397711536604275871242020469775278668068732896087670950158933626226486518643687733424914202125257416827795541269548881185811254409370571409410988943737976928739541929698568666981668321208857100446790811832646537272699161745956903457051894617202131663701890305027300881646659678499316557807884533009291314097393722812667411539016088363843269903200955733183122945344999729672120753951514369751805913902761919961210836859965208518554925966072046454555184566840820363380831720665891874778274135973257198232413373664927405158289946416951803667864542074430732039169104190766537927703086044895047083807559691134704839752493514416319990047712471505422753125371072532276027664230436235492234436018621299046416679079193382533626484895105822074155448170157443422468081942255920924833526750356423707737256262345102331679400406733294606979010391684073503619190957713873261119678739335424137451036911568285067501173559977124186426861573714396582100684107910559484767459262536319104373705507499900681307760780002862451280725896073936396839682135024482750512827741660223616463736242927970694640725991058063003164716192587902297183015052598145512270756849348553566863550638787189107190578446951348112930941299436168075032109109375915531762268151009209109768910958442033682124562466503206983719435219011872734772110452883405808349693599504829448950762118244506364978205520426288111289548615817663162508149599365190054254893566773738767456323101515046899687158204950566086617255416128423082524717885407270812331366448084689006168872429435678095576801169828129094548625211702684088644780929213421482859399144412731741316384234436315647638361231006681643075850253149430912654270203474755939324200054146518062537075307044267443524278793886743634143977074340872607745990056345366432528540022558146201109210961630261874654145791771936980382268613160605816143833961994566781455451978752102727336633642408941433505180971989470335460906248571208574921858823172394094645524343578194992455565229307451166015778619567887419636673820323877258357285483604308930932916093046572822187189320269219312596937401082250753372902329501246368912495586160556681199727626093801074672803884088318017535619090105285375172943627048155899969566387184963758877861148276120181094845054213815429584005908972042187858950417181093025263536791222577062320659969556739560040910686265866072794875112205169231122657932793142291660648125174059461015010371677297856666033759714896497408681323320774722664868476663758014555581594592020100037901035665046716191942208159909870927615422125499100617409489689428792413741802726925230789140587125272834475774403443296768565662699206819163709696993059489844306595464522641360746606820031247221137745226228230673106988537291127442771553053773053042398851255424196680657824401265792524083186770956975583176353279044235752122932809759463711786557997337117621877931080380212815225067212984727486291008595005173744820071757954293954289888025699222512286757537996769402917552047046475206519123191766671553502255745262014503782287232468241504337104895222078658027894901246618321820591652147936994255254898228283447088078862626938633495390720412065692937563611148684318550056044006190291114858022081240583665302470061209263813751675221587366118022675080647935398605527398623568041495554552645021578697806135978288309175441559883312790868527472176756601231312199310737121195696404962599070382019866689230850721701485925548207629333253760093870376489122622851861190781292228816685880839315568418442198460850756102169396040668734357624050210128092865649239413501106532975312008413153331154575088559127680472852989498363371384771177039201731582617234203704789446599369406643002041212191941608918387853871428277648929237349684659775936809443204582507397865981921214133946554639331082479552919246160776217591245133844068452976319845117752828880632910799819859786704992363446540817467724764360870864565809424436137317812453008489145279749900864745183390177908403425865296690911141834873817266564401556594788818155355187809675435136899252330079153142849686959215858161863294379509504800060887954972324675537414338551220406734524682574685759052769234872890925478675168451476453213417819478791502794260790019892537184505766473944811932859402236440747841841435481873360541209305271297216618966990237514001384462259409607800338325414524792047973498245977505315028016485558320282857134255235380100240439607380667475498362250682699511187687285275925432996387905581882611322741240612836596220884492943892036237177549672931161787848527813339457205201347424860221758184990794661245168550953297238085570685513258418525337549764988063146593288199144938180429100715720313783907206311454451088964841437080703501119907168318594757540247728845856722415202444289495191183271729391812723951200726962199265333299755844083610081499390542768228418557293465196876143848272922413065505718741051232120535927220351783680371250974059839953578218425482193437667007254733296242029400809134839997434843593298657244750124601397293565512173460850726118415495914751715264125021298596913249410932710949653986440257810825204770607396672475674552438528236088292412247100413030564180448741788775258899077835336241262251013896444496373432138489881601481864798206031791172184570434768636592785598646508620998898122798260854896682976551792255793691407196422339453663386130491233186248619939579096860022244885103848245366676134520967241627410950157720586937389137826371204089412610825368168247843180465961906722526681677998024423349251781429741451966592055824682960597630102395762911935131237821234745749903111976291203584308027336372769526646061642442414581177078071190763873049197869305829758185819311442919251052534876001483629478593898066707137635871763736742659189446242723219783284981236171762646742697561910462132637985452998465899728623734193939627041032238361799644715109914427512498623375234991340215025795686909731868044071809692572246580888604597480476506634250482375134373021423711685824998551028782539229986622022883124126014478840361436206468106984507529113778123107891422968184755107764270111040932653765341040614999852848266309792838712801216942559283939260594221615656200740763075689511252270284903180651203661913012727676401291411828719238932615267913632239817575123028131168460476241362213799248766491960675866385099456100081458517668362648901415011482243732154224949657665375505386965248939900049459665832120553195471699547106331563136247848720908265849680486876460225110542531858279129171617234037416151665114779415224702797371076513897480364304759465713041162755882055433041266362858457880670849990273463422468988943609679413441707867614371645788739566814978245357223678901137926903506790347760675015812850321440225823264107134744632397447006694703078174819549054158948845888972420771634631151015816727907834969878142222093699172783390756173614775459055429349828544954966409287667685659260433311399616504373267210857152535450455988050912766933242308030980252731108179112665186208617197853122344494879806345220855609877170731621826433603083899954987284106974863641977118434190027281272390871203237479197764837404218054799715694872513439782770891372833703808606457674243729696603214118907809709029558535814860346877294693619790317179702754038626746001427685902219890881928195539628949579998080339411878267830014733519892088565590865129792623627291604935587610051233866519602070697318649184571682362651960377919918713621616221982583649441332314785536256300725811347581903034414323719839784027207782578350381693981401166275092307613295718409655807919786339828167807759708324566695962670196789054508692208063675652540239876960812766825636650946029317453396517620843775491613467776041238344972693604705920437330474549690644078838707696357778707525935773850982216105115156888802237888058176223811074059780825213995407363766773640230942612034388038030256900773940936042751549606776776762442636599915413398798396499134009565271549628531059832805570549367689159083886081567808819963701971806227877735909769300549370634596483890182976039490411061161290613518427192564347385167510011765055523126852892186931853780920224816111148795085849058802460656509963210731870653666786952943072082826317742006384583783535850906279313325988050881153140620950113529868384273178764936992006025693315662244657567937425946792606192384812848037785200706956918674052019652607463804797108771514738299157414055950710657334939399005011304054723382635059969050607376862786560210082872027757810647869438276804553098753602080772392959075336981491930095553154283159928432436584050704455989023388486753734198364958595925773520513038384281438183467383051728021905823477150124305055104529426438837996765232168468684077600907048380665083790558849188502872370749917240451251921215718110504420178644659511995770683943981475014020154774097654634461495300778484460633455079377380211476099709060046332026531241085435295083167608737817179189130335531829403475824352864268639870507805350113832620178930572418094981283971192935732087862006715775954372977484795305725621459688616691590557487513894190989287088756329644922688984545751967996827433968883112430211448136119896736871145460720268505084889028880209522054174313956123308970153020205022525544113624705649504276916073839091028407768661838662373091949535570215057321832960890831096081175520781321346864958785918141715434524704629747533210071003663583435432676941752475446028891937982847991106226270451114766579682561005657731264935915048235652649031555085434249174751669028583485301232212093927006886947175870151882094768372200607210694403812771874841593449635113020816119075298220166562515913002688862727553140273749459008864775076605823089183143041606724000742673059441286069912975637577519107005282877080323454170798310100545729773142892563563421205320728162005606284519239309905748536963544957033669321617472641303385751767909447530892685046223980539410653219182429994860496801245445837916635421367392195509776632902253498966814124575894195136531824001363557921122145771850061149239952634315253122261493448734310976540508355163933113086548807693104952567290420569329958635867190798543545861286207002720483377637608398049165576958650517453967881346254703825770853875733248051034610573683055797827220735460254480423131486377708779962785866434315319683283171599602342002212548310197017406282463574169603958675501410304725657330782269847184507071623212614552746382199805648498706234533877599775386478393901401959709452177988609148099643018183205167744164461193132355027226342996106342945111793127485148419103260508241807809306609351446390314782976423038462360972907240665292396104173786152029994713338590268015465634625899994498010222041193096162165752384184008542164981613222689449425431291830900714971335370860137608882538089155565367752149995078235002377164137891367023558850487600251159895972343172765151606047009177005285057952457981723933473376814838646258952806375664125640835640600990266044462733298458054108464429086212774883735371255723787430625440953691951531410238662526532794120751196227634917516334190000976314552898962069525058339905099587836160814429157945064418318266251384487274653896501891797470829660877770199041846841640373271178391627158685195183977567874349138068024519203067825467946042863615826131957441966620885395660088717993591227526959426794794354234946994730005991391296027005586174700990065880040913161053828089621116167012630389382785183658810636447630227175313759957866700129775406805274953002443241566399814771947909710457113395922109152370434892875595476059599635895913658666416848671336314202652080931865650720453488414286463536791677670715461806457723727672851715666119503158479830892845408650084484072002427839614174241749358040383665423406217340313185032944243740233398177794769968856831158968669970928086959531058350426902971940899732847419483567136923151757299160878732398687317975214753345254001948070933320688861067464170091350144521325028857862938608500407870464181775851945223723792802143487436733163735045958639707012863316913634305115601500737353225131496316779062544474420188680512874653555834384266479771336338087580716493061510000512210332649664917511126483117357201168605133096062299813853002527542791164788853138535744014225778729733117590625653681135527235746226396107813027569605555193460916349789733139446244123835497712696799674170332160964029576993546323475610820546600701489331627724031984312532277289035242425296819936175670252553210848046439185179170897960950921055202784246020653287176137963274993724019750813231245575317497453092139611674067509316420078350393231309836703961080755987577363530168990031311380210505222899565608641580566736737152735889530922317829792997629674172131504886730879713187211416803617091300834383679758845444949023820787694443408162553513998685666963534062976850691715387404494486639084546471859105236418635997205698013239380371387087561319537011440542039961647072463415167242629956555960046656581168308193975262433760873177588634547948762605126125843942321869236325498428061855403253996993759861050333765957887893145732135543509485804717283219623694563158031639733098570666618320343827034935149586484664372066504927490473205989226738038119736863786119810906002707459138103696262339611623174304554754616983027009658711660499502472488062087318210633359017199638031397052871369322692943856888208787744447906131030122422994768201074764631122409723159932131293029298425249778381572958868660144595854181980112911774091069158038379317516392856189947719731720924061892372636186735164275619503086651169288835162945438082150480674694256319401009955309693687144695708315271582364135273478565828142946934484948479042085086771612582828117281469631152544428069923365350700987243326058774212636013567206708218839935177697383955099624326712343178933343458306447565411715887951861931823090159779244469642662873883013320440437287294481576446148330948528475270158570224077524983975385087374877272956255505437720145370245303832441894748824675051942871661487420846864020840889850642849913774667683905385425504728236467127713290940767375154797781646190672661645807366588620277755107050975413650954019251197411515783426085565171759122011951922748696145537828233686815349337647965403016918456042137715736552946865770429193015262833136998414610682943802198075495610021052416,
     [580612001957984, 580577642219616, 580612001957984, 580612001957984, 88236951144544, 88236951144544, 1461596415838943819066141803272144828631953722786, 36833677312033, 580612001957984, 14272531372903084953836162937035596384640175522, 580646329190496, 16641875742412316784232257566029626371375643636297592541635400495133515354707770948498688220822967492, 580612001957984, 14272531372903084953836162937035596384640175522, 88236951144544, 565430503020769, 567627311485089, 564325454709793, 567627311485089, 1464361708243561616335624400007535491143191514530, 1461596415838943819066073970941727094316449942946, 565219046984032, 259775868603384269922685981980179434430755927206987759693095226922730014082603537482679015459246436, 283950497139040, 73117594685601, 73117594685601, 265783439004225734624146363603288008423510853539136781768284152145582552341306118535602767749997211332, 36834985903137, 73121889587361, 1461596415838943819066073971495707003184241741218, 1461596415838943819066073970942304680972955192738, 565219046984032, 37694253304160, 283950497139040, 37933188939809, 1461596426727979560536104801770292118789537959330, 268346440765117631283758124814127022345128734839012224742345670040950418581141374730956925012657793605, 73121889587361, 45761303733508096284159240621020199999413168547, 265783407324242938773040517788746352726518614462695014733373971528285669464926031930727151741236325220, 290547566905696, 308182880614109742061827413289012068044934707198677604865781843379179088472241007526973892669910724, 290547566905696, 45390834698592, 45639669130529, 564188116419617, 564188116419617, 564085171422241, 36834986165281, 563087531048993, 567489872531617, 567489872531617, 1461596415838943819066141803272144828631953722786, 265783423164234690750004324612180051388730070258309611647188224306268488718040014684243390126677387300, 265783407324242938773040517788746352726518614462695014733376617563951175498281100102989468976508135460, 265783407324242938773040517788746352726518614462695014733376617563951175498281100102989468976508135460, 567489872531617])).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1 : (checkTree 8 (baseTable 0 true) 107 startPos
    (773,
     [])).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0 : (checkTree 8 (baseTable 1 false) 107 startPos
    (44543760778310946654837287337354751645873083301213647538701792877847385212723739149669641060286796249531615231282003247003983717253861354465694530355785822309023448385810944409106455869095911407656541321462949541505623546149332164389795315893718064830835659267582731944900362977300481912471034013904540760056988267668372334653576452918421481263241732920154089352759867468435190081735641474063733538039159038509764776647233621874281253082140377282431618133640026522102800991145188938054857737618608891743618239522840295079626350832378164804000184845455378242986308073533223814747781879454341973506298041022269168162058999003146103537060350720669745518874464103195124797049229833745668135217974101762643654646240081951054463948502334875971276842650419531171953575781731613073648571936038035898450216187343292190143656392612288189500840829652666286293418983571844093410035148890243170347877193362487414378989874772094624078737623449331568040563848070683389550095853316016546478159790594216628121903564123743327593410176532745051609238717836309588790841281783698736124693747013359932337548196666677911745191475975480023151456410567499197066154719054735551736043243920055770549794387902665110960151917700023737719068536181368962208723064002425710933935943343715255500966315315488130715176816005468103397016338465967284175732781548619110748129925852011121888582095149033295921213162442284261465360548227194738268115817771697876230592066077580436198895075263714244246527313688785923113785039646969152646818339963200050479758167901729307839986742999549631945020339014511951961642642098972704404228924930111861408749602017217288470022437620539568726267106155556529262093401416656614885698571124505211948716506984333425916958963392993844173285253563956943252759692244705228435811898913091779593200879844372788711266911596959439255023400092502443272862231223445915665310327926752387866890915901515502823197134577537638865267003882795971912196081574038456734357204831496796488643117389062825488315778126332478967592132177232803355606962515304906583232279853870702063811673858387768453764929260290803805754736422921458144787098069063752668219977021924167069480582399298916614103366414359723920307996625914995094067710417360797710679994281703349006361168516725731499153633283641085089261639423510408073569123282928287250443044004828166361678322182274502393517149056237190032366626076787677425810982953046760580781095613707999808710013572417086248702096663405373894596379850281690202696120588613716869114533966324689187003577555227040125922764067169974492393025388485500326180411088607283334430114446692979720055632994783176185181102701168493383456352426820144265934263418193322939890880225453054433171799329528504666601029901862810335739170598326990629050145574668883922939419592089227106759868837760091955614157993923660711530818142693573010357636075606949880610647029963240556278981046952803482603965177220060406046159904272675333498471558381041269183285497840801205938141963561550490101457004468314003722524618927350514028422312164465458674391376572112568611686533531780509722886305169779031555114061811751207346531927165548469876620220949494542484147822621241924740876456505782962347435494399611971700057461509531901659499606233331476536207557592245028993296093874120412036216325377720090464050200211305456655403998987709169668665968800959314098617345768821945942674859519688682373290605818942209890430567478246536779774117577064803641174905545112980161550503266929480423019471189832352879419484572395768583525773185642919821406849531354463833818388782851084835629694315615534556122821359343160273697300150857236720443635957135752941878415243630080440079660277013883888195546745974701852438416595853268597410513697914294497726022592355781356334110610440396257251800245663526271718094254246884399182374369220114592915841099251777837208600229292708486742347570458979396553306381564934551026706404452007537130965248890948000783609702192770968573635299365497583683974395231406523637626613108084912345570983824447668453634736215312469950776192768732627923607763420354511167090703165892983042510780329198605398350994018314115157157263178667839185261002012674140371660323256288462372381186257249331922966066833303742238953467279567260394313956584333351711564093347823258955454322459576380603127919003548881459808340609618179987711873362601663074212413746188514426453749138649584231945123186040443870110806074287873727049058849394546712080208205313351308658561380627754334589942296832339533513820513534745834836423135167010971373750841833983506139235212367211538686269799630391406766131460769205979200208693947083522268080187745120841482878095578883295608796742032849469883517766249790720468975014728239139090608292702763626350326079065433739579117549421255128317389835248712677990932571882983242264145145143975334544956312207024092221923448909063462379053905428717010965123910546420874367165922044569639082643712235734926552955937537185313460149750987190927968280502981192568307221134333570982509739040013432418963973450012766887519559821844774125999505302282071873372317325986698592684876908879211066814620594278134809292490910038391699585905518360228019048299075827297467124215898582792669646796228434871360170462074237380854400766150734133069564437469115878931396919350261230783417175971686269788020244440921749040189241885285821090508460410860623235224308644108914436403792734806806570843334517669190297726147856077706474736238311129975392091793162948271764048164265208493597535314729183983971741846818530343058027745540240573501005624541116141882512841086539607836032433716150852802277327543158033617712783922594783261625101594164866714868735197777319160804873998245824554118791753626483725153760159231589696061277016985506565574280810142629370331787404911067467339724095131777515274742726104224520081048656695917880319539181404122690738603113058883656333208014963730572479018266705805946378404236729986378573567154184806342707919412172219097399351366587553832997934253460351332153525085843838904352545785491724098441465652932769983216060803923697070433994000960603173023365510855607329866659224369495481614233814339139621487039088380584601235413745974922579925866924836779437161647315803064159821015172351719116053285051188633643630375806347662586393157090949439582441561958282017604328567748441280167559433843007837658994597240607670307700017779354733479507261198334163556254927642272735383570279132395015972545918911748268789144330830851598024698469550228950079133765879365306978432955111109829943855548173169494082163532019616269758540339685043500939879406888189598252882830494882604941620151228220896967013144875002234819067878942534249082207060665236412322285567581269325567890099553375608747298792419635037644401064242278384474121461064800081875413144689550165117271479350291523057123377122597444421773093712868859690230633697373272119784005818082989161378294847043352124938575704554555388592632699430955018898556537816691490146916316610955347366592093679221242887013355609743176321582115947299559275553849612948518874545712761739560676070951357200561329700232414326650272829201047514676215811615529735355198294440659289610974804930863152057883839510152545236386262558002312119083276547915259470413003149650818520476875736461894222714945902894949896619997140048158354348029236904685703979312433744063678420272840062133467778082836488022381882914443203682012441405228256327408538616814935945335787935618122027482710338687738686049283243003273525534035164898218446976415762599980953634486405650783926611241402834135530767217936825187514650391621349036331696632177168457119912465946702135479617990439119128458812349014623315612630748560599647021424062889979377321152872603079010099130579414700939084788539431547214494844856979201570086178412833070877859036555789682769929565636321914196116514257139436560186553134593669620376443169787104897278454950949232937486524034213632197236583795964015482472045215517903398036839586017772117427080803424825020877083653992465662283302902274047526325934952222202603222642781024319804055679514756926140280026902154943392685560773290578776808681309955238660268994771805103490497872297909552703035600889679564185772580656826508314442016844310853482551448986647068613153417838276692038289660142132018664535116329400162377091515242108859790744084696840460606232587525795498266987656254418658014961194392388297847928441553832105311743918276486683631160610081702136579330644173195442355814587729937699191625937443789054111956745394771843360200123071394562546975659248972221167074466369307006993826232804826416330170433919064128972556236684920960932734345912041262955577775509720929921228567062841491302452919529101974983968820715270756852946204962608764941173692568034539725445422143135644400862173225100420258154748482251437641469437456701471798392353578223798378142106905456004196437910057550160159014310547433152162707554223480565585595057623641250222903989847298548904153543736300498396403455722312007203709659604355548103107641869715855622706776142277613471586519875785099577416500527532098715549961483489685391197624480667978905550708677356834734132729997354254160629738749485375664118435005015563328009606759298214497577777771261420031525986605857860913965345460251224256295273798284329321023713672129507621718121681682575045449726628027516103046505948979650408981628143000210934492571631843369991749018290540115641827351272446785567695489633453845595956134277649154235093466282869921094690681235464679046964238388033405652324755677053025442481416551267966794431007846168045601522510720572699427294354385279584449026187850609225907755295763889263875087934640730810681099288468991700993460269689800880118149475704608972998217477188364865512620208182967328946453345219787735801043893290677153966241881355067803064785844911509408669305240162775461235994743616458568565122251652708660624224353462445391691125552629930670538839722502880412911874925164101129683335736873411461848470156222232040305423312408599050942928600369310009631528913314544249929706404157772396343357650266493263013967623661438911998228805386828964465414043605545050562434263994195950980848087378901862144539835752450541400969930242753765167595759991613112454473964878629600884984976124276771500043492324996996117698670346887439641404747100106399944038565708126782712185710823501155938443553003863351453275107827814277233786975333084984356843671778311486117021927974033399916977371114500826320389166654225653292326447257276066758967260323922831559308608661418000059974437324912410920669604773776749922078085089521238885794414928906693601560669845591345032136892169950581700680212047727569415341517316698349165833383554051815365197063514382086975069208231275070637275485986137000309723379977118382791383392788746636678585459857413698224767547629441153519633378941082131741320808296692633320625543169795492290956620488537747325525943698123689898021942215108015915835620661874291997847758684900076441832755528976969849100023648399614465035743309578825559388053585681675559821530937298156893669283414602709894859876903670551636113457671391706603745100435669034362834078291874637831760432710730746326580854354409612916930944331690056937788673629146536161151756619031279721529188997888869879416262395104209584962543034778821368970422335530987858300867478550807207984408474583469550646315400547779485047974569553178381919257966877351565229140066004967727340872053669701698762322417412011104417666414621050849674829244531545819494206638626181318381499262300692038638184849435185204919136853355910814485421058098480777912866565918735403986522836592909177591870355994681101857137528732216856110489433196303249546656997584942480045405781717975317293152732587610154546587028647445383246127282046791017484946820133419512428102933758464901952954635877619387958754891519945511757265624597877260281919809564612562631688276841147546346770195089740483150722567463712410199808531132265789184679261392450994302596841397265340611354543086875579122185713734654039699879559653410061105803133823253312053162552069209244901167058947775666023009134324995238224349391626342775170016579068702507349968880310006590395336889024072674067825058170811087411026740833625056064593393545934262445362831616378013726614829455498842963524625141914620520150520230139356930110318396573799610162921669061333009524145177944561610741263690653633839685529207542028046765231114859837716304559646545901787822322795206173254320847989490952179888017139149513367340389297062179767838158400172197891193660048615001009526012061007976472360019601448567528330162736490983056700978668968337361995583545154916207988011479090429769593050122580542789052000510492160617665321027531811703911575135308642395974084050576518273303129649438958498613507909771037177559188870422766612066852682189195467257897134119486820190016765940328173926614205868342550205436473845743869934489167679648933069623515687049657504180194115405096422917184748317467708754733341929515284378535638158236733036827872950816839104900371115958825186582203698233719197709306929452967293357343976339936505974877056658730858078043910325540895662535331754808017910149794680203888188560265746624502469805956729121154408503690447096840201337937194660737306388197912348209711904976315925809034293972286149773817813692911521525810949833189407955200741295390454372908849758048719885055629783255693422640917298191164206844047063763288147735476739828063106606108503343097035972682622885090998549238440080171419337159660178215756156335784505515374869921339533519194750111721037473783062579786071729160394819128514471320956945303034008974353941880354469150612431649668048870241656513317805780527097352362630195397624692219679392808519952162539130350303142173532731647431453214654037513797753110827229734860643945935026609227207385824034061677926946516005527767387242924855173369040747154705633521379615867108623226808825479284648718364147605801335780661739634201419012010124276819698226432644719083730118392427651258718118086114229105512692025122385005043036422048408490523611491400511553466636833279677082410227669214700436471392318242231469669175406430633835517892204095311504200642091613387646397796493653701320345537451381619689012817082782803793854321886492530667517216518369831679184256776132630534676572952392511530838463887046800009767341669390394313544826780748439266358307675025559062370720113788331098264709151396512560340767585227344323022524568713991913347838780002405888503827192213960227217788949816718884113619924521715900525394094310286662468717820319384400812273787296105097641944164456793113248896872154839655989592140289294959972266911485510639587429896364935185168359820363042918499975787507042427833435145677693797439986671532387049810335988229659078846075360133392861169815316622106409094130240279048622354165652478427229003282122559241036057896696001890396214663885846280594583692940652905403448461221160818846278628694310951425851832104909044256463814305155207430045239291459747497865176249682561848904251763554148099809949606861377228802402863399469025117969873549388402251037802720744125396981855606611352356258363237422561698579349359452578209509813954965909826518765977934470705972380125985330688590916909530835618749707432939679939633841685820079604684736797091978997726357927924731029023115267230704888680067813494803114945854235105353087505679391090325560508525605208538602581988249007394825492399101425064532406774596130381389872437156840216564402123164735162120180992926430492396099881568009179201146952798127884145095545851196769070290365167148050241097339517999109097539078076013106447048871915727807491821124869668642920486310296259369119517990442944311815203795931370331430217060817636536156225935093702084778832471209414779440168615678151169465944503574750342216986206580106686353232020971844634966893330801093076226056966172789516055722655014149899193407882249338135442448729338810731700564984755020821749903012500152330822462843130240807691201890717152953055929923566698557256972593709147788793407310824025154143675452307535180843402358230790841452098216397607276221845155141678848306841961987233066596888511001370694567103884841842493452816562998535460920726422630986813468676762826828272637158241594926225274277008704801192746373082621354426711144176992394366436421452861037366577679482772780543217472139495751944242544985715825047492538761581881693480272657028786712315363661814649599965226781163288937061795436243457242148166481038037891145695811142829104877140036127085286507518060513199807338778979679237143201792782412213306705901370850027119998674675636847758517558016661432958951270124862356439931510552461828555411095079592220539425055164143421478905393207650056310616517444219604946375455593438889252754614221594244315450377114305173381464693827225424738295008697098483025235309202629391104913578805654804254155099991796579743751136007904791498641064997874098558129445932243733957688783861152740763828399757729452187999856990805391050726144945626592391410358924991203109020063120455482589674849747033686235632148120816837930398079635701211498256373148190104786713038384586297273519551115145307268903410989091697605701086768532857478235062759546426317335380879287211843118603632259536510995416400611071401236133253672334034518275156959990660338226094800850368076180843144831889568957227785460987937352779730017945720409739413626395612930657255549666467887168177064260153471209369252068337061602878034202348631837471049444360140376032700494814352142225404038526372214960972820996071053536285962020807884283446209503420865422654319862593520130796034183775070624198590614683993129795725595031721705389974216643209467634169716769613516868616521572209718291978626417662523590426268775098426099396842389126061402941464040955507035793324244324154693824443388688545868011667795906508405223487774916006478779791701597886447748773295798074415229559203066500021877057242323689827515287983100532348988666334023069038426515730211724725022294594290743822457160043723080038970039400047308388366998165454041204829876333324418987823192817123249305650620199953575271534500059021711381737935924416390524059177226873498525710108495938493033017617483932214879467125592095253592780126440787202625845814209204317882058884388468670951628387315096071514175244311727075173358918305012384997263335878705129725843618191321743717612308022707891962877394499757435318425615862781301782067374563400480030370318696151400589531634491346872254630690990273329034801650367394131028118020929199843565722460042325634713044510101090411680486179001116791756633956861316414753667080324368965158187344007009848882481328251097550526710388969932004779127109896100631197221146968660387612701457229254882668278101044554123727345093961567101051895664478972443350266877712966461489180204142513501410311950692173771176316496551238651839940388864298272641080898767501785657068917514299038991097893207545502427711625068427358398872179679432761495458744025793337534382140458882033514455743693362098532802099959777136302292046336090087528579694086993547314903897822269334931196676504786663094822121277546400939465194137587502968852732823710764385734465898010931338641926331320569430838947374379648964799368126244842469889832733304117039041936104865708631497801313480826341940636461095947755259531753475085857675688385598576999635671879607234476718109968340011991943230864700984458583477457937154320961903754935591432941202972409699413123091120744234829567542262771029841610705607225124887612511273150717143202914667842456029966744897561374013443039009918486623570324389032275110679302722719882949161557818363164876330831411377213727476821755075215607730287972238976208250337629886400944895907602210791937191055062738617454991163262284253602082154808544511697611633294465752706363146531238567365160364685878589202089456712380465898190510548642457657092109654685406513809553247208423772323121949281382441043521062815802862948656031831520700118379376334731057033023735539863134142022627612535781946090726953213065975130074968487173969167784120762536270810096847194079902527845613673576088818469898645465389888185890329449891045758420735290592143699494695442402135336572344683985578205897578477903835791672022315267962749406785629983539647887470320207903066366312499128336159834686860352480029978355668946304648869094004024115473185775655334324744727413697445602350388617199664874823243405057302018183610590888379559410091796413684362377041518077250698833966572189893363951217066891052264684330148221434942863635597765942853491363679102095364831053179526701035698030495541457796267658213516188316569773132133253294230430948300019616118991482180122346027802243487632973236793484680850806411069682783459892844963766290446729484211023925734515399861387693557770574651220342302471260418379838304028564594718597596359078425990356712343534693852781248579774549483766946318202840814110739426632436769883615453514165400504428159198687086000935381288075704447138683758996242615841174908782192899996837750973409167966645512328723039436577443461913579626748062527433012345057892435280631691159436932451082082198612972426275170996410124224475408517753613478897573066086822393612367448666272125531519310470457003910533343593148177344637215649338253843666823925273204384711082887833346371257876950876892849410959448308507658399012824088362167134726244350958393039680723794831915350839541246132464349456262725642294752435315795373096982958662297526172677034917715349291613999269185145326611586898347527149355644986898989089525342948656501713905386107328152246156852467880279823717665732188582920887321685729550305578952389017084899463448831810329865185314992281541406024870722865856784729648616905725553148739785452079730743502080310360024361719487507166226475931320974151037991815300155855723078913105019485554459857043008366146896375967369854204619766969577751724391570998022831092918513350064734532891002292045041139119465660495524271455579359670336543271970341133777871353568818234425370166458041433861960486382621996080365932189459297178833764840056772331199132755136434099462893110990807816528493501056004335543100398849616273678870923624394275501439391537164832361817782547161279822487312024267179012698204787159210631571774387142745334358117568337812637063731178747437682401031683050399093240294488289838271151479289929394695926675065950958696603545971805920589857100540547967466564805934402498348035984232746786805726349277789476297843638178023650382811612157012727229556095654257525718795424568289598031532449797023720205099362818346313542186460014631348811771778780956555904478913344339841360856349832999892939275503610119849944485535721477596495776227536057191622526793596027379700285118755167668397882283309138280356144955070004100129318166472230383606112690897350588131242185260398939452589945354400169145700511928879561790800708009170770178039535471820147780921510561759273239034555599694072079666863529580863477725854143598321754075218102034536429902357363367582438737999319674692862334487398207066166461721548493448489709173789590306626336609270348452763195857015783771067049626738530803530949804118831604919015255120762520250142750795512045354970003503978835125340861461311694256906989694029721281473690385534183335719527055199653977702579286327881676967950384514855613237561253139482293580983708402988244506601442651701152403754458108082815299316828613558108310412825223347110983914528311808804069086941775123916250731025213919279330097810293580975459329552502452183593801252341801829392145809536483386813802088390160356358753964356969874311607102781863232572749307074576164062474976457158236370504958844025879989280361504458493667717419479302653606972424621439769828394967205809497544791600759703896290380190410927644282903358109564903215796383245427354810192273646995633765139076482224003651092276098853757954963638454798242677777042591900714416675821428554277036708875177933691530515315536485548275818462854370004950728862094408511448416916079568557923965054730063101031572932706162376938056147825759950222113917100720200356013743233283790000981655935721787581111200822483821215582388484215897591710584905546727943208643902477102594698840742503847924229248459425588745720958784481744983009443150808455326341566241502963405041766896579672429825613140471769441623772594124700500310098003891330835980745129402571252930500813500181625104902643057060818301691102057762638047803449869294259362960873008290969383422058275321940473788785785416326971281121081663642653444042842171237310291071540816044781636354603922562245572369708113567931468968183919151251423812201067993145423725444465637982725260254319808827850236672148042472151297903984880680640203765570655695640658469706948320543993104022923445174521819154352289755542406781238479434202587101846086840987364262851694509682094273360632140787126643064457799602397170319763453202359606720406425526649067437749396785780621088731200593123137254492822688900715437166694338566358462950912642650140102402678093615564942677920013475457514259290657175894677740164002825124323382004010568089819275305094200976516144225188345243166081860788522785794888242974425609916248757684178252710129479017727619544618544466829295585719599787404727338190558108479799017267340793757981613740297023324475910513607515053838406861927509481685294547716726975863994244096324993132284138178293296627367130723832585232823862673094358656865979995857232428069217204446094044204546613275062398261057098593476209672170082884569534462496196138330188707555635033799569083941210903216274387929419142099521525470221771318480665631722026493344388331439544728002620045993772841885368698053178269231116624947860706923734397324810642873660220733842070369421555116943227808671187766315934773267670024494521785360303198435163195423014247707437447460133397653003716348297285785630067052647724234486878827248671449346407481173516883574281757786782636252450353505995214625940376137095536060399815975735580331150316211534514161499289259952767555485093636494491362766369903519236317536586441238228670631035585444372926648975892600826263865622770537359393379819208237357223819386310698242881177398647531574767711142040557202324433297275704192832452971777600300733315265089730316834469175577719946379138221389111486993790731782587816850709634371283941573249845245252365057780662157978403261560327888832673186437088790526806002337080456322314814844873969383246268855995673980246499737842030252157202874077904780927545103065719868207857413414836853467486862541857626168278805725000551717657788265736158617835669488324406565735035814738652049623538162969575574831558247312300558893506008291828630569714406146528752803514461264131003114683118821209759735672243763055539220023965356548221571268023209161033651664663155964125232616951048915277402416136642738753558721837412197010545882955137782058264521742899977246749992362831411076422445968868949471403328338658417635711164399633757351793649622072436870551656856123806659216133664134520994959355477456774757393981437169167222484391751148298893533329057302586038152985271559143361386621084951196088153456329990011873957100119969730021187685021041280656565870432764650855171856929124707186460808202120881595202752180744414138853580886557850760976732568497718479809027019547302550066474855493294193215773510627991116566647957992379887526449095319415713707565991891439534369207155247262798385265605502704680134734720337972417560525997884467312894716569920059621461912978435124421602391169889216306551528958624422784591232316211753562792055376497498659902782532740277926429829626975549631985803393430674142022862887210079402409055375993307874963185813652957022303340395764899002936142319419300673185944626003286216336420013143109116712941480311755481156106278670700885774087816590604075093895659425777092774423147066834993958409564430792985393662445286560655823605826546230760470368002530298658819441679289501033397376319801881105750927771828712857054730465328340149390430277622938204284545939177078166701791759621808720489867658173770637364154319990263110716816174193300463388670369627293759277653264903615075755470668187472321250390403962665927763326248504512588569809221239436023565655662723111343412990979347386680013916150889927449416815486195455771442132961837819457557205243520992773759970275993570199714455936589953042184897823845291878209091075744502962683265328288422537768013431027538725004465017645075243068649436652643125053839500454770879379024312474106270684278794285644955109562137762983577585761613053306643509609413882897843794977903642426594779859335764302937192129770230914614202655628003591088335255885234326543230881440141776872361233762480462451145421644773670606598023432700959549671857841708342600497927801007909288592977159755926813823039656827073492239822041966097288111495940282686093429698501781464057715455833930808009294550037708362550719496404150921824197375721113312232669014878408874743449235202578001167084556531374630322808965234352973559805601787507104129322682678764924452125112196999985919763334062032315588130906542645753205701487056242419015234143616261379361048298612696131034524931775906467623851550125887583605658323671077122426054604121537749079217929296583041577246641316254378781516507032925357856919552439571074573890259578723924010563088486108290774976039986143876663149783659556151336266194715575297257233384688795057278902270258705054558703471600191113189850031031062752883467489159330770455765409624241619476256335001164196742802744355483727633883233914248376737545357665039710393048491833757459229871003696567568315146202520045341890930725902316976007177630881201941672154917825712003581905468861832761711505036856813269959352946305037551777991512960336919369090796791761901152761209080837764357779686982800110996529599778775739901212831405718895806500003484553499009507281026481597092772653479565359357220787219570803215355622404035787966241563578631538339278830348901365966671163615970081978879574085544742797633817842019925990645578514325404393304871841070271408445505137719153325584148904639095968137623007492185310970871284449249936644521538917537187478266659570025249615909843629558730183819854224730644966418387665251427262693325275520738171011292891383193254126498338039053414413383635928186256199099295546925975081050714965806368065020071202854176659967994898374530304685477879427195813100124334216548929871538235619914944843919011511653969408071514454876463731594556554853301634457701106049811614139615970207157326125676200927566346723680064131111218344646106343215687601171462803018903428105888343676603459450731373307781853818495358697701414204600052696377828579482353277201582658345945983090638209341105018568065092920668036021914106763928408247206823029812564266248697701421129769729219451997359831541582021107862553099702560623728584747774410136479606055948528816744195010607829904482038028790683326202465986513245487818444971038196837196007814519916622521811419683415385984761705202870255671712934268065986489861306258957941227922527166539537888774441882832610843021295448828142657085457413756307592344147013022395442696936053483741852346142267753953530113128086220560332173807159535468797629004056960846471151546401008014518803091861039795961257177496808601630764646882433547761810734673602316089988725209633274633340630742487525230973460466900592522445046927316150798329668994406167974578193082306020491747189584393600763561682574680544455491261497853713974620174516653756854527205080533260648467640139246930956418303111355420883207936176607517819232944543534593238552524921826177373372272677960715800864428179105399275272154440283892291932128039205597869112963033633724773924502377465511939352228894520155464352559560938510409762924904826114126465950982339484238405702340850399805746623809236202973684618782471447616333495940519619337928424143635560764062644762517495529377762560049827747563642792093504543980252928109838556797796780867046187552440908762239194545449275925375044714399342840668829476021954438847384476544284644601580698439582285295238622509389840465818126119238577451952800953862861719543397592409905821619382565905091851009397885711092108211691114296587506203034275726145361423715120560588442428039599690565153525896487311897754794845411063318584161706735649381754173315763950544284435858109595482807056858951247317614551751228725840618373096556168100034093274641523008657557170768700570985792455395557015286434983431995678076976179303103532371689508230799391165842755092209351659603145285605259222303799987369945893866499291295483333191246342332486004778778765795001003873128345419680690018006705026224095368770646401190928427218479537274405117642708909943020351588858447873715134346589690203649575399940859222729737549934779529991573615246327732669370140069943950745631083929261500453347154800876439890846721302452658242935012944905924619477162681769421344014600175096150221187844165174968579958425969389804390769656079642380597938059102521482231842303905974575637467444429005063376791152808747183843752802392395118686625075233187765019879760984189149527131168087587285516083892674198274739696693555119645867042652689051839432987898166248436638409568499747183499810159925997930696474516817017752008618092209123493292756746489911736669253562392318476300459703261176972901532986401433076383675713503654629604843397599096780868904551696994788484169825535208196942578835361917068678906241349329639473233449208943990595159431802976728333443325669745880911658776672541330688941260377669927470834484854123711543628466455407054210514188849562519117058797630969864824998188063267227629872021227505322100207730716433719601834885375687661200904039248043298888609456027874210302216803091292184553077218094357579632735303814350948502332470911595838866954355890444653730278419216594624329497496146234172054150208042995820890928961916269969870662338124563505291759600256160322328395561985292531248840219288597048521958423383948797997998326431955148554298707713833145007229471685200960956018869664137641152193348633005590608417466957994821638682798804504695828493597934425413538827265758393942284567000240463897713518193264354446230919111521465796588362649324765456471570827876991469571120974460306941393942288422744952023161041750449820410576908098632585321336559089164831993746698604010277599916700546570778247822377506636939692944531106792625951873830521902134504248100105548290718168026780800920150975805552870914353006144756582456733452070023116044889112862597709148665800503846290636769473814038450856168726840276255886047343067717015798086036200633838516141517427352421554384267447273133049147513121275840869888752599082548541224403500499426834134748099550223902450902286850569324038275644183144970012545311055820427876161812539293101003299854597170279314603325741126584033907950452386584178929949038866943810285713128646858011509244328992425509785079829929593291006670049481342133470723292678378495662632836590276065054621145586112943771493246771927379514644102676763309942103117715008594107724919528056080236619471436861261307874173367204309341603822676487748580419843458069096798391337985880224204169405986941578650559918469579372564509471861793886787984332040654032135208938208097644541768404335437035492231500461545313348255189754248481375509820892860881232194247938740342087775698896210752173798026761216143194236251865842753001440820783533078511758134274851844213336783222364162537630023778672839544281273089895553912351131874986289424911034407420657532771074677627468885670995618355628990417100349601114058776442605500061743304255286013271373939876213583794181055318557716626305809402921351068705833083489103674133457136999120991618372214202266676361244304055949111189212938276655121384000432275891237322290460647326522566512320792286094701026166219109172262424751022906112313803480682150214085648553824719543623231440871336303889832183786264861092179687869376909246843575086110797504856666914063828891015634132829366171430637254183958226460806938865651773482344176041790901766963446962577475218197558929779977126158132299707166659816866214533243051094236777568054770358415073009368423039872978731831675505788971226886257426401081966551933503841895621748954556707167047889401303203372878835023215958113768356652117267470826268009062378597590328504102569786012503471290717268037458569823316434988794713757279850061124378423208199127712032203177576770751251124151167059146641899863910957705774258619328924836253511010978038351461719609605618522452944449541355846863577249493721263972070640500798220920532865679508099875041826946901776855957755994679460983113971295318270826297034420137263403504157690054618582558765489291242320136224471433195823829448681405254824201688954310271142684066016534069896565402204109767697835082997997588933037163648927260649542038709002374913004692643102966693991641584851914128408090564663130799158893816269079674964693496158207531865277300799683097259005875081356548584705128718880244949413404183019709126951077068311857896969185321830376597758539541724564339771395427247657876465243165998049625046328088368341152238326188375037896025707719451358446849588455970883059250578685920356877442066824367881110696102884945787401089632646609574670890424745828033777450678332686370299632762160143763317404845305884847700592453596767972541508524526764758306394099843643243576241885683639547082330691916765146583247916366923713282621862723483093307213034748300340895630197497152879402483777345511831209870138064351156120055558535781601381898269965020043779289316478201737405640670332358597718909578187585778912208866159982414287880865983580332068523530027586352865482597519348649366931064435281007885534610347960374258914315979968710351816252474333999543215117478902619339736798068608101517371762432828225092370654591392254046104816626855972415430449343039683389840545985976535731878110983748688371981463454501025355157712908975532306576960939624904561675069650746335290012959425994997434480703223212981824362292397764945714193972265123767148901766595605297126955842849414390868962253860647636895099508298042995849739181765352739353260317241754120926469264777568619390341120301964670461485013901255663489773704055144921237683007298721558800394345129868873351571601822537982651020028986461838098235077783289225525359227564076398496723850371713012384403054718685943928929877509853007692404309159825497456496157696204102793751518684090638045492808239655002935730352272787783449195522754792101005837587600016113070176354471339762526245735666397759068207490800286567075969741903317179186026456988395099000799269005524217649945213552515975406968294017147232206122158042891790238502348470881061294880701907248743646767113473583750787334181529897861949672553711217273857705098979303040117209896821196161764346884122931396404608643558782172923630259725458960263150488727094917767702565569516010409596262338313896452993365294087514287717202516596536437838592664150302458923010398247384590460936300726379174504614061099916423286513347547415221989046953260402843983590450735421734519460746983639677528797970073121723974848245115519969893886419023779113183728308846279230304178081025892041125793195292505229135136870791439645306094548715086694087733137399677922970040716607031547541898774366652540770893732046509121048854001572126936859651347615401234324330653420409762433008823547103691637501146549038082542459397893338357268921338332947620033101512940719693837805226866848703933940460107691792031782497506160392708247280915082358665351775133385818708436298470688828283099813293485771500631593560353551078654410606108035573189274058696470727601874450469187843360570347660370744070534694371261725921860598135579998028363588793607538173545923230664196856226992110137101785802337705124413267882983080837906630555231065774075070927554309795796040320591400182964825531979538642303282138654231690387250064346290731727269723291655254442989408712307567527299120416061223547769143078582345714894896157105054229867607271897090180751690017919045076000513742725495813411064630331787491958124878143265525328408947810071623680098283849327002812311134229539851475033407706040826274484530958388242426986557780317069270747097775285892047334075036427758503701206274538792329812757043492440408538832166964254993477328496877902306858614918439443680368282166354016011465950049915965286999643616331703679763132128843290489471207904050343137956582865266976691884033205932958277853994935171398939216804132860449526326974297826156862260880573637369922215442761840358138735006675020681546964086825147859146120720517735556945870314590931771121694613265376698469211553575111080588495069041564711040067262840470594442635418968114088417899817329387258179871388002736529539697286133691520684105024702720611030178838124702901195786678473016567399836773532274044735108433547116631354377167644754431242453823640934308353571633110430594289460318837239623757811054672676360832326700714978652490470171476912429728870778415376948783207437116006608377052288038487670078621001278343186496855407621219914231154476088558142297269432694884868092334202310612583479073593253909428281831496676834888687518635153977810237024515229665639313305725274009813335090828698075690671002859182478010606076109776103807257161960122608212549080489239875698022724194161823482562908236492391675412906484787240704571793591447005292503435337465383557694714756253681889140749526385412667326118198195643708867777555874558628252249377208275164518834533510045977052667067113778509521957897025554201784723992252054096993132612102671673219132128979861324466239870587162200819256275189686146014526042557551239051791881478088693929139988773266504938756610423749745237170392914454179774064071089066961542418620655130268271783470868716358725511600714590993476731209421777707112970710148222692362721797092970119875660466666087126302110116880824958750248039997196098678910329244023198500794155809557033668804549811238896590696542532425749767862614191744675979469613994596842321936525543356354905820384620354682887696158128071538349642135380230718553660580359342279201282859735287048468486291792071632597323872781461291010409218637681813480039185378791317578150836842544622591090646977432770359840491611494618614995444597639872209212514393057804604649906565654690302946202172662585054556788374248051492449699504398250920931402240279675677493577493378479701795441541408676767523506518763499562153191479870947277564498286579056701889482892683684227580983991292738043433127659530680945538839858712239695425085215663102034978432130091874110134131919198228344096958572941009837338841770535089728952220130799520975323453287502036853759965519869732210615394169450885307110840395423402341246411471654558035934851517108692254026677727684245871515244224941136147446151236206439365658363374149953374039369796048881750830594153421045879895705187823005292569358932906617569934515471548159940132271108159029870553005469395110855024293916327179168746492650649481266651886883485092790328338520048095214547915051179538907815846615148353895564394709406163480691417725929379528872982646136149537209895060792320973476625317520311329831217891439238082540097166073319024563775125968613577380083623953320749933064452984723623947340128575232605914823555238031625473560051282257560110827414070695511557718303439663085034448767291762295405418421008796584230448754515322954018992235990679941039605523631665172950583126111914299900536358842545329310066909487462329729739096550574037659769187344446791944449853732543467654793727251744968778461351549085092629806255266743748995215950414583274976132001473344456258078959899828649975576879567696227827125772820241252904392025225908748248080363251266948798465658732994094289431926733767851751275366682702472552225165184933997910328880577612562429527684430829419282325637005910100455804892891134924567412780908222007508276284020311882575774265027180739295280354174170492202946958601509761009156912988578674799139023466747603743082858641267335453498435892443838233687942325590665522716246221545865005326628822485077845597982607269517734186162437137440304733100998686825281094994085566032251823278708481861240086670879476835637494989022182609713209908510214921459514821038300685023936708289724294916237238838478461250812719050667379227194303853081683850151725251563255567486169111813961863964712093889795427965362401389895575732477443623442228455967523184753146309789120259999293082553112749095755912680026620820480551881286814008237745431890875344161637905867238133585187264857339653276488844650014712113797317623487138072294226150204848989947423179608012666761041667348183166653835926670378550709387501984697424974782874236082240895793019817961796587936896989573481045445522103282976407001471324382720413977693690268414158290638143807187249424148274838108205046376840641033657440138117251208981116943113275142327119106011496419271816650485597490994985576603233633890092094610169159111117371367673301113632613544360507904856705025314413409148914456534941060259755305760686878703610275640676692175525768264652965830844338503804904176109977244108796127469022495893101255764474771569058401995496193155086573033924187385116972331436253209023757586446195611631764490185577253111650488629510731460282381695127616089062784525417516720746937830140544892395127872800110382386136250174155670787456255390522039866789834814541787046674064343023017617188280902524024210780761702287963299591731237435221340479954574791897543846002888823771437346495973082757652235892594121057014100956563827278654834638496657263138484285861065004623396689262739151295858225771747047812852029034271674515724968301800789765517832702862441023210229841732798982005177735111684802673322232013586714417782293715666344352354173591923217459335912509409527040093123267815323511296943864420111455232611719690588940941656929953508271734953254964922460642774402428726499899389247892969332700611581372997511250807353268242819273161664919528882969344847015632232902873170329822823617410150367629820335316402728054794635921877930151525552760412576996883542112680686607900496376397240232890192404494569714008361333447618353728605617967136460691249754614240336954008616474334790635306728919840728108206597943330245236375048413403804789373982832842964376830626396368132892143867344349697407745637720256953877343063213498551409402663269612806346343752727365343995269401998083014310747656016820224084133174864870189239471394964707908514784110933099597415318509729069231969335919998694592652746814369128667293773922388551034895431124548916233444297893965280158688281842337367387437869360416279943075966984750805743747794588571891708114979675825601357338643031731557596126070731029729326412797345544216876355761374319150908738572402531146282866018669965855186454185647716838974080205370743867702712859519442650068625394703560423270120946036268519096010585710140164184776193788827266035802229797645559223175892376244200404898559167046629120473721619646944808255710532842794523374536406217068741134130183770814577801663386275049710323112027901998635767405726495862665275402762564319456214178772280020285618037884648798247838688116482526850114857453462375377684455020939322131077341675919768675493886934882535128499982711353864241427367020531144403718118764186824289789237551474299177092175692122996479228941273075789202808519153478762852341196630470304156618751445433531132094790280537914482482499799868434237508763905052704417130641644375916768687051342563137378065707073712657384456656144344414872438870186330424987917681281135295136286602487966740251241329829880967424055679775481021828568223461727896838616887957907084092760853216695910051033765698428677604069903274352809303512221529023056556926840202295258062504941340194963828615920566552873535044002780303831351214348260417168532331460384510535834593782685268756071960621102422885522938708073234019541902261614297960973115684627033289393798145655337193938511452245895861317548516830363885074487297036082048462255994074066201236582317839012614882412223868569823844686011706762307477525358944327068584508627886680756485829001828459986049103925845626865694539366315251560070673290532769356786863960698966887466621030201076969699356958025814948227203218211868349707016948485175703147911702940277023687017459535493996144617397649005829078524756548206945713115167959819540082985606968281474411623304476764596810849499657078001010038073244366636432108799100969109633163153331425825552644479921253163270409255731851181414454255539539509854762910464615721681602818801388721059727594645869261041722918593624215669369261366709622753570775789656885084783890647787290488980127207768978286049575024258402212377923010909405617142932077114011059107777678646224424354609576609451184305107849005532485769495924557911147059704193035831078606984097790716890617010473367703761278213393724790305632489907250356477289468451281538279878753586166088494761938910428683828439003165615281721317545747029340797444903480995500446081034371903082662833965408058538300858783181143966136819929016267206348199499223196448282897072203603977320050483348570618701154308475151810565923151071802052266349658185138228519640714712111383910992216876227364580123239125593968170051851387453775683016269747073625981577442070507203014866695091183161002970979783997026120047702721544791447541958358986989297364625580074409918591167928450492520602923562849646408367177926604153703725464535434679295336411203886775479556276192226367063700926681487684302121328924535510542987015050087439583048746794160432748610713713002615259589915662844250466117805033052192615618474842653400886215631288779966944220980289868571154066159305735484197814777114038017004023736249481088524311537231973991484965819186001709283417995204441771988702455180624667465254878282197518420167842923332098705696718531740826154688047810422204101985875956780903869722139901448110415951262323582800586566018207761844909275563332648285363751556623435729694402576036064174731081428891962875982174303110705266855160200462067117412863563511470393882505916048956462565535136835928881677938606345392955492571357307980034470312062942746522559207989454378453318589160347875583733858770144271184981451279820714834936372562557311668786251790932136676296406547446071975477467901933706596860743654285314685604217175371283500818349251094959471657768501879491807191271113879615687935924844080892032608157675817774371135343711621496876846437078802914150233539560003027648775072090214244908169444567353749460729703508937775008354310541134044368832438094749028618959865258086263714244470592459851784689074617063105638084307946391948532294047147149329748531699853037467000771808917114736381975357620403242186652557398393200685117435678123585653117087509325385291556768148248717493032030248841995157858295590761700035937190791227028822094748720620163806866465078336401762792049364481597134556684785075281099320293353878560139312525796730756758128391301073002831033877626379700774342613510037689297182972225131178877793360243992945240240509271508079847024390548247785216561653240730182142873772822293804319127109517798927503183454617550148675794005027611914000649333086585047798275865811310964862852229029474605436067467552487315820169830062491188346801266636913132041917522332575385644317191158846785401720772680116528436155425567284898084224729883542605852751850073886156681553936649773700919390774404517166989846377703024790584437912588678955106521072027440603458280779490151497062507888117952997422298536155050221220221823834203296218264062239235909971452088003806875902386493660840517439427530929012877335684577074183008083216815564893986485940126697530279378490796013831317181327285965471289686080153637395366233090412338342998601627021741709448707354350704645557293139723370307098431249999291157649223613612682899149077577000309082491829838760411370713965955827767573026385172455491917871343710114278586111211434661579712200494011490616522376982169008567189434993641998328545930604776319460263045991109966554642130240927648978330757340687298987158174040533436188741677151928646962506256126806026230824446868216007133866838329314148439378144098872072991335703832058783366180234378172691667450256747000287236137967644969834528721111675371454223498872294944889792173070799701828784605778307245374090979948271074956905054949828772533427558238834310331847060067918040848761136262440994255984396609789739861070323397445264272531458004840255424327969721370517886053455452562611913411338310701127256979814962174344723603225545229800461991329453076735788195687703694242429429720096010046147779184897038628884887164233872166740780532191654350327182925876921982576507422972688325697645995201180083576010636498157773978558630214100019564069858650804837810706857256933978286651213839669815679837648928542971633141202595650398456363782793144018901257605833201723230632199946117776893439172855700023250546021950584455486255321019949478953025613355276092644836186268290757385322445066347183155919213574543002889401030720494062677384853520394577411132548587417880079049842971262955936759415948558932762887485334113419768893391473335375913237261941656709320894999916196754861077383888893285294969955615721845903519065976172397123631244462106381492740111294162712593537642359703511516212352599428485336360494136892504432799352671820888258719185027166747855646591351258036321589833720172821772989407377550083831537408462570024588196872050287299961049679587873252362181875307962775697330550152484491859984756078053003702817684966141626879028118273791813533698430569961299871798697997040987607850703362132777896300771449195198366708837490334619521596139465266764087968435030380325082315218552440136112668997863705324390100527273135673118646021155050420815947070760054494780347986838253635023878860777781076729791834687997894584781724995610793956563980855874121750232424878698782269281642262706746357138349619166713733099338097015140824736101112278318817989152465624476518619944001075227815153202387976542792525133538049301041033135422051730270906961089261502675645614799663271584440867198616987422336538182817903076572607573651491825552752450691006777632756389625682869153224176724108704484045799469649283652995782399651694381339663756662357585417275460230983604187299349239236223855138680287352233032747443112139118957300565647384039196659917198726270575906914107963409976194798710681035023055631445459540100007945422400977478951208153127955923628728519288222793842788787076536860739643615694690892474149957225327581394506512077567241434073664871454887766670925213322652250718647789078223136270744516991258570890653431714656071073865509979980607778440635984354609170298007290555847916347780158361961728525219245980508562700378599543893171986717793602678409590194839349193426100880814831127956279933302670956605798749812631471979730509482111910827585385153933298586053633800686076703587901726301393733262449459439923412346944076166863158166596533875904665576653629317512354026030743051215312347289845259964468559874030448842052800743873526536181367664856711687604791953674953119810878113644898675005477538204365706242507181775304716451961114714442348730780349059215023074080167824503813053998287967287638553529157829595106266939209793669312213343863938597881813395529848960067365416545872684199042297196486749681635214144459621419494841697452077310827508383198315999798306477894386259301666169472431692389586162572267306782312033153790135083587456295392514174429410776885269278335866712110929697309453157228452687005241583339191970867822101442782438044222343655999610363449300285139031592094334770840058762595727176254641601160651541534338376503959713124129334882460104038114621017191911743159274474136442968998337757419601036610622303719597450445750487140332632146760335219419001708057452399365468537055231193158662022041931853904181890804045610956493127816475187144859307331354885046190457154964548816403719131599487597287138056258126732040874893627593789406673602049203165246239925606782280585999060196004883682246875658190475961335982332775544046602441089378035938408889661202925054120339017224069992491037259426841317360173757954026121320966756536756238124107147973686611800382348167333161914534304648019450327059507627675374337244439905919953994860446378365140127245603000342915507586959894510421990286289579931579881379670011154501822296635912947848804170200344410914970473455273842906900505076285005128980378960241128047583493172421221985103661311996954913709435576468445180895349527159417353421148681775649830391490297310415304926120679583009088587579930828060675821367960140668722204403813418925856872740641470760393261920193920709314592292732180253988635890041035706095219432849723152818889284443388547129795281294180196754964416398930273844291576898923119956344381973312623694566924053468739872049828197690790894333790720709165572414944412428089566071243378781666928507821741522964152297460116597336776523571341728839780209157097309988629069604410100960850958151143415207685474623349825697985295429933909026571972740360974078386890846011036468601166008154788680977889028491055498053169551576859255200973510997382488241758089530958598299579299469737247739498454375224183020007945987783648490216888824235257852806855188164470805680899411700462272575987155880447946062077172258556608601593210183823568541452949965183817131292577805455286288159746275751343946602798066179516943012644815352456750710194635634554973724871669499340795993289751080937835787932984089922244283792647805869979758140362246395953074280401605121965777180882895510824548197781201901988419158117639608985556610248362366749474974883493144163379935417611980537787826193470417015114212668943036703741431663712733605492679338616779178852728660914921856862818803891526133234610315393283024223260688962192574293517078529735785764761771991319108698892760980366058486698063399363660651497929732213158698851932322455927001772629205565069644564340789553635988369865372964215121784481430368539063134251423718793027701236296036591941573209128362363448387850187149948699536393975591767568621552688585856064824080798294853863950003113689158142858553100571546127409294926592433955501566269992616733929060774080202883931990475169376589267922604006887657368083059490349125151577172319804898591211609045862796352756112865740315283583308015595365378969297167334487597228752070250821575982313291033693881280922666146610754464472463595523749961315063958834471943769553764752837500229630372252088765018716945775201348350563286214479609273780557314635443549804189057405360289842383648236913140567244518354488640098348078753943574857986637161097795225527695350765518990446799125422611323060898842818971749933164988163847035055592729966571201852256734835523732869185394178849230996107020525940918871218849032369572028950303394305742332470584391600443796748127301280046181409185588110917114718401933357956018117759247354323719695469553246787681636031024163256830127754447764812897559685822380491447165464561816037760566637278319196920810821819813406934145357426554276963253138513733567389518449619190681928321630599143109808602646345359403395568287325458721574722759101120530376792577906288441699294158896913239637052864695135492588459506503966375662758114143077189677655827735939747874627799635940717707826996650754880193448793746142384246373065890428498962395335809867462037544481057016072505288223478659107442972714397042435954513601907521591515372554087997091740206366321830561023157369786020496393721073464733367718041507081968330725038482088109988226447082807097579325829123352571687070181838618496254695640520706300550472628540158806403424468839772779822424162729956600057913612402862597969925823540353154162624657145594259180667743335235720615715902053236900053127286356502406201504315462990338680694479904119210867219327415173369413658683408238010076450103031051069290441046653732328942315989655908815879038920917470483741537180450132042009122323279803270868815167985457162166193946490922971817453580659536229972598905060060406318502289760394796315862721487439876293994007425733248265098020872446606893290488912461629656153321062885533211963781006672344708357641784204474002992844488669585188458041191118364928505662633367689027318726222890960650878673510646963036648566732082849362852321843075152883063878344557251122756544672304025132248474775006906352421882423783673234340252834383459125361696079953846535900258151672477749397817121432004108493936691029533665382629567743701528019766585306672042811409286041121515656307407387385103455847877922888160652428494858044825857239479659908099572781720078579382816736723962248547554148321489599702793461663884017286891501890331679659353930820709362471960342726915656362216913345465697834640317172924542913357520671598090816828626574336823495099316386060399520673828581484768619313833353179173068282409724599106317634753780658928837613057519684351130164024031346878563362399736061716147941993183000337938946012532620225987838913002580150677768727589523007503113539556504213915226344526124536993364458897058575451879389457163231697277832028134800457993562696467617305121506470870255769394184809406732442296299733667817885529160445093091017090131940185713354372077542941521478586428490325012030012355552304623272468809000605678935907278120110664382279078415963857820931668786359323599062678406254764687500150195742686349152407550660119074558345623619958581545497118005135473766209572306944,
     [580612001957984, 580577642219616, 580612001957984, 580680725629152, 580612001957984, 88236951144544, 88236951144544, 1464356230722953767981429428604622335286845115810, 88236951144544, 551485161054599252787988895017918044733462245858815589912980910746174105318112906017684354607936516, 16641875742412316784231367965586808976709091425926981789136221745565389600382828527746122385388270596, 53052580104288, 88236951144544, 88236951144544, 158605699516640, 268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796, 291962732323023105016161381018474482305508768725846788929609031616708031115628198849315309206434820, 2108619733444055736040073891616489864368968325111015578584936645033550915604687535029340383113180164, 268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796, 580680790706400, 581093107467297, 580612073392352, 580680790706400, 48526606668269102587545057650434698277275838370, 94198707059431611313507970450807273965348206498, 185542907841756770742224858991028576161439950754, 8337157961126915040399697926093429867676917339950111405565199488100261075607936967580425491974212708, 36834751054881, 36834751054881, 731110419564175286665820176719609388776009803682, 564600567268385, 1461596415840937830925850615735519189187623921570, 36834985935905, 1070530010783380518061108374468429168074762601874704643645948715347802131957314092800724998615485540, 2108619710240942818105729504726730330420949364844807885078727694022144476941968104298302564686966084, 7507745940037755093449473433490120066569316925435963047549644266088334985627070674018151057723364703318869058744863574757487271702528508778255655289174157542076430767966104496607318282072176467364452846505397701664871612080921084188248301921498452874756362249438760, 94198707059431611313585341998410515416177194914, 30931396034738014376190465486022130231392233066662287727986142085845502645105290083969916831113652393928535040318878703072571130762908244190892245462824040894441730991793958, 185542907841756770742302230538631817612268939170, 185542907841756770742302230538631817612268939170, 185542907841756770742302230538631817612268939170, 83827770757906992197027132560565223727344151818176841190108093235568687796968320851787392748709577092, 36834751054881, 36834751054881, 36834751054881, 731110419564175286665897548267212630226838792098, 564188250407969, 564085171192865, 564085171192865, 564085171192865, 142388102202401, 36834985935905, 1461551824907269542626679691847602394153183872418, 580646329190496, 580612001957984, 580749512214752, 136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516, 136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516, 25690556470693892142321573237587390457493065122, 185542907839929074642041993834789134438127636386, 7560670634477546039554829970952216529291147244499708391564956530749636980267856197212295711345661052441883610296435374791084934987324536281450616384569574533844712175087069066643469565471625823492928040373201925559843339817232355508944610847034492059674247998760, 2108619710240942818105621310079871561278143002039008692250637211138592345828763223419839621856570692, 14272531372903247213731962170041678100100025762, 94198707057437761713859239642861664601851301282, 580646329190496, 580612001957984, 580749512214752, 136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516, 136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516, 25690556470693892142321573237587390457493065122, 185542907839929074642041993834789134438127636386, 1978658307756457001175676491339305053670083847336631991890751242200445304622619723136463140379294878323507745156405545394747867640609410686176502672026272454447458402431489831, 2108619710240942818105621310079871561278143002039008692250637211138592345828763223419839621856570692, 14272531372903247213731962170041678100100025762, 94198707057437761713859239642861664601851301282, 123421290727520, 88236951144544, 29555348843892884114554473451402638121131523654446667231592395477128364502197077268405704453502904162220488783707752929799721486676883488619329283366442905385010136057904065122085212699200065715817115431943362478996418824129215566104977506432962768404640084393161, 3879633372745541415433854513852050427088000117636720104180501520882363705875575086950881571382111014117885115789965009470225529863325236900046457883608445097515589106114343, 268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972, 268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796, 268897676423098020835754222784629449697508914397199707173454007144514416875423302826728710623033634116, 268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972, 268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796, 268897676423098020835754222784629449697508914397199707173454007144514416875423302826728710623033634116, 580577642219616, 580612001957984, 88236951144544, 291962732323023090610657254772178293171664489403645248142160383110305540511948644479431920431738180, 8563518833978308804298379707902786119182461347, 269416721272826801985775785432765670043568572725798129600296712030446645944750525532875624888011926852, 580612001957984, 580612001957984, 1461864025142214023833124976117491504732488864163, 1464406309568469972113685397546951697302909617570, 1464361708078072910867402326110406400579897656738, 1461529513368741919844010188983178934685372791203, 1461551825077410726087148923579325797035099555234, 290829688185121, 290829688185121, 290829688185121, 294849918909537079143611153333285870490155820079071965399734158208058396504680399731268051561222203973, 2108619710240942818105842851499629993332460792546121325184346295138245333466923179694351232165555524, 568487512773793, 1461551814188374984617118092751338359201336919458, 1461551825077410726087148923579325797017919686050, 580612001957984, 580612001957984, 568487512773793, 88237152471136, 88237152471136, 158605898811616, 265751980780613625436517173604054780705892322982543114378925412571682808317443788163698077847886391397, 368229994557999773226442495693887441112220059042, 2855889187304084711713420837306850823379633570, 368231298520029814262634629016377605737362769314, 368231298520029814262634629016377605737362769314, 565253276699104, 565219046984032, 283950497139040, 368231301242288749630142336723374465191508460962, 368231301242288749630142336723374465191508460962, 368231301242288749630142336723374465191508460962, 368231301242288749630142336723374465191508460962, 368231301247605681895691603866660117379881125282, 5798215880631800410887509447884956026183788963, 182777604896386634544130681761837398258129873315, 366090429719180606605203162546239534537992848802, 290547566905696, 290547566905696, 36843609662753, 45639702684961, 37943121292769, 45639702684961, 125665047919343617216252820948522021537792395170, 242005340505767904011487671634643433504737492155277540854817659156418760284083539250883594019534248943194269591323450128441857752838164609771224652997163691932660042562599, 217009248701668776644989052375788530758570215330, 34610801486660014261534719139200947406573667746, 45639702684961, 234839012131501401984529677125161640868286971066506092906173614941987112300637658334319072332966851951856592571976177619657059476285360865382242941748921385367480977640730283563607510772615291597911566352553207775176758638527158372739003740724802313256962123098760, 283133106988321, 283132972769569, 290829554164001, 22925253537925832852677935695346407836603647394, 145274589710560, 286431507653025, 145274589710560, 36833912161313, 283132972769569, 265751026428841163594421611852727993497435433042382902114557289600231982615179209489328552577548176485, 45716702072969851720940281905737890841555380643, 1461596415838943981325969770728713084899701591458, 1461596415838943981325969770175310762688415042978, 565219046984032, 37694253304160, 143350451931616, 283950497139040, 37934262682657, 37934262682657, 37934262682657, 1461596426727979722796000601003298200504997809570, 268865485614847297792796352618851042197989992187417771103196579790859561048805964678854012970336342373, 45761303733508096427692585073970491280451447203, 1461551824907269542626679691848757567449014502818, 37694253304160, 144449963559392, 283950497139040, 45390834698592, 154345568209376, 290547566905696, 45390834698592, 154345568209376, 290547566905696, 318318418601249, 1070533963046947539657058221526342712726549979971262112255902338339607315857488093891029168167079012, 14272531374897096891332229679021916181357659043, 4184803061419635131295651447518274647129661373965263450336255496782421733566623013410378740736740452, 480730579174438581968289717475574934246283507193188650921838329547458500783809725172236344242044307581129060692063852570225903715140935782121298180541471278171308631651145319229195394362812112943829387097248372370167317197779482519332162032111174243005235202123098760, 8337161859249885253480418372252480585866386038977688922054852126185349722143133516704324194581630052, 45639669130529, 17729763672097, 318318586373409, 318318586373409, 158471546998945, 155307641014752, 1877108318433376415123696540511095199556284909275800865975962824642774281865345166102571663492141783411060540956141567038009918954340443437680983201030086935470987394415240521841366667917993850899624577729302952924479793796509737288773023131031878376620289106838761, 158405042116833, 158405042116833, 158471546998945, 158405042116833, 158471546998945, 158471546998945, 282033461141793, 45716702072969851720940281905740001911933774243, 730842809590311953894439635834997302461081357730, 45761303733508096427692585221546555215384160675, 45761303733508096427692585073972602350829840803, 730753606439376647941404261230219405299173328290, 290307048737120, 290547566905696, 283132972769569, 290829554164001, 145274588760288, 286431507653025, 145274588760288])).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1 : (checkTree 8 (baseTable 1 true) 107 startPos
    (282265669890898913633593402361782728149423676800671708359340025235707139517385487506751397758147345588613189937114649037908483244172527123275971871377617473288134429123038200231539901593792691253032548840418760257657664727890679482804871831859023150555540158335083649011824846387114579279190832773976938263633000782422196868092240495126301497240652233611853260367695997928964844823880941694052641043804121514037884056937061634078105454129967804995434647030071825708250723812533917848992826587122710199734546721546579944654463014929685867682974616291702451672818111836852759467687384921524820926970896173319048374659838751419742207690766051852411536409581195759950411770705586593473523944751443856111090765511694253410504930073477498562855271500342490708500342008156464231021409803289710377069852871843477659420026211628284303107326470327105004824575288414903064900741787475416083087698532331944961915124985650739858177956709625999914805092206117825039265545222325290778234038685055793767343705597379121856285289754440043888076521190110820502531513474431198897905555975798296531673371166843274513147510195193770200189388584126110963033413800789165458392683430616176263565784796001308680967668487210394761496652184958577939653875241085710364882621497043408129351733798438211750823894822889543982333598484329459009542120351608075591821120431271059945266928008268315114533961844839922729257435054626403274439255242784187607456375354354601595134209935356670069518622983200917953409348050784808152611798972906847770653908340179109224630254899564059927363901881485302834955361298210782038185262459692118533545822099018794702690990290548660902034664531281352608916869970940102295612402562590690270299497671597507861361145882425247810865867701006799603407220106157276291798798637885488392752853486983756681905993073192666052553375087892043100692046286698604482607879991193458070587289768271291208589567199063249344256417106746418100622596452944374650779065148070098757065070865861573932577499697566841624922662778533585195734079662363602709697312058363502942798493214295440309269189448117501490853633625131776850141477042632611167580393842515042429205821945711597162604285379293575423771709131200809971142287457947821735499644971301992670993586375388489126990641435418889562364954071007245537299523973270273065610456540621039552232140195946328201623773393739840093713471168658674882750990320336543620441976733308057338996987795389909182736616907580747092744263827763767215386819974607453026125640974871714682276269771699859158161756286924940595989341524436906457321350333455172746242906642112394105706441636657610989706376502574885467441525469335177880302420478146118165723441881541693865902502306903783620429009984944653978372903357488729843019184567493869652937801496942393030643933521503636944769192642495881832672220852470660114464660174066003197989539547573572122648560263106049990194791620739670062995117074817642491115975966117324541032200763055038809527180793936681897809166485394136790503817127059941934569786779593837845213181443702485400260620703727275496004696847173743805719387490135116888489703317264095394280914420560020411474970577426765896181855397590411756022302570016794017315549317687196246846694382490182534330159010169935399082215617577219934571070364973332322614402321830602576735502930100984175682950529157077735343172828438603827348117437931883988016410211218525047284773356928696638874170474026405600146577565776552631263037732614997367118145798739376142594634256964405543348710992528855516753818186194784134813423507785432461227627066276120667200706394897068449197197762738089470127430805379670680807429252121041528191590522927671470207635077979431057678021154688434419253349104501871457426023129757009269730608179013619799566650307448700716259129941014478687597435086318171249642857836592230260084211212162495866467280481000101078299061946185118498463070642365868817466958079556299793462626284004733894216372235956698012764228198682658452818941994608803089041730481969146545561838899769826750382918272669346359392252859303579280371382549856961741255424865230360477445930670031438568430398232619927831740848358013798775688894018743276294296616211328164745015296044656580631740179174025918056147515753774755168352328429614916537716348919918612513148452839146628373198790491876426782774984782743300330747330452647961633406439349700682487116496005504399483651124809898649020314949593179779672520195087754815036251329586394682769148923221681210104080837582731919047221175780763581354233904874332734013877743223686351508270199425888607569917284233873334215178458756710499249589612548703858713320889670829742758676803080974483590531965030144995151583071388105856666999045537447042238847186679147487811864676784474103936780841293276197141110250054955760444634103070000484471241837778551921342167141747053157198071376744487177953470514180624870261212921031217359559639168964776521420713962109666465904257597295393091537083324896656432454967367048574999771584203807441805012693773255032377279290830903784432368140111078681365712674423678754856374995478960708321954883125156247873522287448691184604853861679104840519498755546174290574433555356851397028008995617459388473343984117174944062352191345869331921831059977790554958293152663594122618735631973015124999717288366977804604892147627397470918227559412675476314452516889339726176872073922002659974908379178060748769424105308726342598421388573667852346236657782091295004879354264331337248833033904663375227334084793303154104429117560544131392601474192753511571376903724407547940546497328192532790361205430699584931592586623312832871477777558284187987235838807438020461526480017571934872122494149007404264766741042042901026720390317465559765182949495417694012990694275928940476445870371349708369957766720168357686951629868120841635940938884411110455359416833137719745023598328860815681087349485733694908476634913006523526160185507865512343950255487878538902703222134419748733591147694290795864830517433705140060181774677924049667703585924558212851735257548211589544025044835882170424855005926734452029688477930470180677887221254569026996133282419198908774728061058955060688709874365444212362983612888259425533258477131137999043276433069699281489050375509826599318177355887319410764416882369120262987319850760205820203110384217287293748361437714095573306171760994591859349576990190604091480750185611283398504225542288044328846145426082578371526936770349106723108874595341384616976242892255097097083379172369153140552779636708327430831694165006103301293019235742082920246704114858764475750573601045728632401629285269712524139866619230448458830452328066526827134559409970027819481285878552995520509666240142348482094358644185971692558988171008630164630573403004754658457388572941524613680057336383359178969510641277484955321497727003004840739830789932735039157683785721254962966613473306983075877530155873459771119657859952162425674564606642248101176270679265771446808260062511902969335591559733008058161820499351133177088173261007516856155511477615694421780235469018320222046534372617191936065182029650943157612498709986442725770909741173497798163326747398316934003665643186574002136396630231881493081921650636171224792895222235943008616387593286567805968497321048729847044745266016225773753203724017550657095245304727179014114143141636442947393040559294585241529982176277945210199947125147683224002139634342521769815829933800156160715552844639218713455845278437594156954338390222716116722435730579662837836618713944338315704310709281021860915402715133806972117179293084164668340613488623121209406428558346813609448955188577847982503838144176346801905788371369386998037969585027622611006612876850467316827842832535617310775707707324152524464548761768593995278193769330155072960843225509227964305028756710799872131299313522619446289210115530169712846347153321334740747275308504934572626782062241647639077575003828742203037868172747243333222270883272837325995812668411367784890651246392674650416199620450243779849847055272245316658948776804589410271290625307208915182820898061836472835158406231814817023404134703653697251082603749689177960812725203099475136895162997886359600317137999418753566798956508078432714628563086020131465540913693222636924175393013357657709306165032282782331442202622075858648713954159926128653990712561286584870564178441975918044932137779260209610529566098520391497816442962161641278899525504456656443589353166989476016870728435541942243473780508809009930489335646271007639746565995286122801889236711395954834275305775108632711426793113025390839690459962119447062208413069286313389472208375751041257547408182767164883562168618390621979828993723393276045695923368297975716408702509747929618209965929960588250346261462055883715381020447011213377982393426563994122005225214459671484370300166843507188845642250209782652238814579642431542296773681970767896470950558730787051691353645463481380601448283896633337730571053955026630513844035480335594718524515055342202981332941764985561703740463301065214176351209098583100654478557117461324228499015444516141150171295864261420201896331102996118032057072490033446913634110263053996545871255524757473638683611734841519297829205014777178492401842650725952076387182013613163398740052997859776998819701069154257597665037952351416542923321399187474049053983020167765275406717110868567965450891671039993884933923406409716798625099446925416013220018191433154283969852010989899189117362005743354165786782908225297986823912850060867288342792065405637443734406027023565198463659981139908367329695833047744558380442274359338225752773332333630875494307938969344996688824520685834709590912924532404224817198786496911335321946457565535339175275771462816063815765211379187353010797737955866036996149198703633338306918154517113280374901077819710347750996731057710917678434846510353065859992294477082756914341658218269716047186031587902083666272824316047325895431478161051500923017392247518670775968984303644230530237973961912842035244419782850190765395433516351550520100446894587504813572032050877562044764199100759657338023486162842640979122619318365124354900589645654960641981746537855879818145863123019484829563419056031258458670311942964615915044379091954871689327824455595761623643013785843416525762163523739568825543519698246067009542933113888591348400200241733134272432472285224626764993486936885029303266792926409401737720474022923626952135072923225823734386561676007020099473540040950999796986868218947934932526403526718289737068225924079319177287562382974096977801422586824816642953113360859583380719338281248925056544717872185428635286543131459226342533877918893604849385788670302099091584598579879819213948492669463585645287273081573080341874787577058930293474485910703188624479980753868233658935181403044147289479189356163212070506995270419993391011393816316107761821136525226516907601834093855851506941488554687176625763993236650507706256504243176920082051177596127025888325001405483944317509266355782360559415261055538876327547185006036899563806109019757719953747619582024707665995342786594949190592132047954894957449688578473388348576471122924597560780825042880946490694960566854761894257413492299181750358095739847513999511531199271332192796476941176008841837507643283757014664058467594985922374629504216040225921418363474509770834350061649443076486270952794304800978981890155684948998008027037652137207966625258742744107140969287800013568818987549165059069937771168450740282265277643673294318007493709883983485512426495876675489242645821796742919190533053482368637374770403084594250908336477860336615052634512637460410895025088583160084423000412002555869139140589390337013821113896503596869292036277645831404078481620416983306073669971642711102549080913134483512804314084533064367552982442320152573837579997533890228000716568148219705536571173035618584486533757795359234438440804748216193519060436039573167798530879788644899097510235108203272166526787174277814753062783354693194189763370660925233668648970845646617045918208806337235539898609686516359604962173371829625145983163252791756431017684336536507401196417264559140681505053009216813169513389488814715033496150647082596207034298594529504715545417785277304458675584678677545351715509650192885801829890560996347884166644309732765540780583687311919707856375212539959300999878864651587579026363354359524121851750589371254397959489690672972182417832031144534193649491162771550302163883517081073523521151436010797706829674905321918323714576853732220885558601716838379409052447927916461345860012631884327892752622372932785240891984631464058094978210483747462351484146639985424320856435129078999212504458978382584190974437840704665209575927798439402366196412712883241328686626326264015135810398993158120071363009059197406358900996030119022384230820836652652104003846236378304572098822926452574483899468460922323875361454514583520591583905386499630376466795190659205596243950057715711188208601848683730548257890193391177464921944414172593089515149016904343244854646727831691655085917054966207579184859092300340892139794985768329164690151281106141480536333169338634152148595648993817906219538445670375828784444707295854969578241198736545432659667728195142933987170343972815791749970808669038467414998606584980020794402170114792020537193327589648674545786586435184292601820723293957859153785332141688389307711201674145076223899232056605566189746543978220193654174454981394241166112336783369414206784335907669745761427497921000988288284883176069724261767543937515726138959166865999337523034038776027115446566019575970107091580534771412740248763180428720523887952843200889168320271787733603767818193041803902794973467151741653642012496721951714037681565034512264346528960467840564881737235843788428858625921200182896911478028631510308098478776346246124873422357261217052274927988689538349993147708102974393738556648646700761836450036161842372967460982806107181289079586098360390872239911557403924200583818100026718027813642020584901077057434326405750704537693825030774265346938825247400675788980504970481905784833526588411747871512508795565279914296453077347250126426480999155132896531250082839550533356171347305694467454660097980643701419526071173636518282030372919990009020508234388250009071131959514360878288686315209733305796170480730003345504385897987107068923134644723506900521635468697480367497565749366903761172259287519289262116693832114095377588142576026833498520243913316082330430125513842388767469518906215389395495650678534078446181282106492434113955905982102679978628895114856267057297166797707725676666204748673470100838939271470245233014937545237897846251201976100174320419154029575185051042861573097395844130600432134329366950948534536419069836845357223130259142684575205454376324900813114688671502615437654830533579222736696044803604156191758995555644182397056630653212374523581484619768876182159901878912222746114283099597772844197957581673606942985257430986555703613912261791527386771960559789121994294729249356884933819814025286385062402935497645145169952939202967656598367401388747224915602534416893920448213996867471394240315673237476039483221999318214329521343660479462514518252208148103479851580755692799731801070138198812791437050658181599082752681533492052523762393305627736025403663658269081067835975696185545908016295200717292051814294223405671266256347721145057983048552063791315328335618747872523115655694675212726467631359907885679769184269885665391984681522014360925331122872554345028930866399673708857807084842386591564107792324487230312060996255924037961362931453812633838633152448019750669413706115918990390230712616654581010822498737144355416073377062206087276771465382389624108397955740402911483775637519874569917073715663205854333390568205771692723830041121104079271249803259997696892492527319035510698383188445811045838950504903297566007370355469659533821550601090333734436445181699824423846468288195727625808029658366391052189833477514917969819193819989224078845671370958229359060957612225485123379715412921579812058386197564565446400062336941733633325420314234127614499497243351397888681903454850518441241863690104761089713852778872401438161629379947767741034238909845247448088776058857578434800909854936303963673851432981153154569489392633050431707110839580848601929859847269890762556456565735866681095548452434300341950988657277316111890203219232112176563971549819129033199445403192688762442185195360987422857687545177859024210481981345793617577546654021546225527515137814191537261273929017142284432723865307562989786198577644742103865245272846936248593525549350693199595368400973047257956162964698066053075598164200210980312080179011073657031975834339318944436911162512515625768869800521149790351306931566125129367506002235917621851992834979933215943078967601029743306886253440978398960031620604856262227712298797940716541717284365734156570022467548319296725548458787880130469424361277333487841224782383276056283031137402963308700546326761644801620410900667334926671251750766732523556445385945856507790799630545365725205304122970238559582225988867137081362125428697780554747961914480023776011151927680697905864503516887226080079060234043344510399750029157642545188476469003544382876872561483824081050952498839118632453018922915665636376601861669345676569657785342991114682660272096217416239838676059913062858758621210231372075437666464600502238877415756474313204120382139258847640968865413498922465922589278956175534001372297750036417669371245715388201162408045458433198991591705018520216445479504643130029332946924060002235165295482254853960784285043409105131292348846229138757168336406940844431292272098842513836875216358160864785441092940177267265233155461862747234246245830185766337029165350949744586703877728264286439030328165519588231057873012753797040234003199583606888826021133443514374013831013916402217155865017798026507064802220092125331402873376129788249862502313858731966723205722909242735630706933110066237772052690914177531900028197652296911840429371461375259245044830072207877491187652982572892737378702761183113076800926439115653747949944664891735795529194734180990428593476001574743541471229871098695080967451666495575611903464489853967965702633776718887637980526700749466519675727153745559256384046615779974722391004457590280909617305227344495486076833018900956416161056935966570619775499215082451469174740395182335491984809313051637499479695289971719995321180426559593802829208028974991358912985242027834511387416056265950136324057552866290348221158422513680576926046500599095902902675955705701069612537650079837776600817972944986807575040926918996865951440700163103996001208890037050309960449916997046349955277692847585430171754655142627127975242152934196018842438559853520104457524159385748876172916203269509725535353641976802366644559932669473770611272588126721080023872201461227165662557426850549461277070763261671368941338395329015613455349426695720686682016593939358041065347345682553127240968942676645773526472724610948011324989455349315790003422532905797032734255922622031339193696420075931802016663370543583961043032496835501837223053991260865305478566301557441691002249807249495979613740240438247196410963193347517619323684057777632464707308770922425112632528699884903316791971622840043842640263692772526983939218729491753078846742603754733903035583506492371149760911316129263517905419610916424919543921148447605683019755233434045954842637117954918417989650833318714756673362311096869480119138782605646961850646322039491505146565726944712371056195195743801769047348874490384863389722946775268724767614933597049372904884191962038473145762338491446419825510712875512188195206475816704737681676614890352714659016434256511182483667263950946209464586441719050566948546091506306574754675169168784912482104491482193636087942469554155919723136475428043474905020296344989022648717157470963213081340885044177880352695435509272220355544473294819234866720786236568644905009890775321292340870071169520343594413451298609733877161415793292421365022683507926924403133858481942704644053057101482379150568324158614492427098031576403267429909282182729908898485635786521468012501950754662005974779761465456962332222185321884010401528171342253791581423475883172998579633671462232056573721109380207995212323169442706957633226295192284699918530076742895465683084134025377901570939308087018816749601183034967016899278288010224763898379777185281037977790143236335505032563406145525171202130721713162242516142127506262140441948972686439441795909646866329362817689603950177166318431804974142840959059258141782015933543592436771138256923968143544695525723620364233269956047786545661975016820344806446574652930458028186492597847274465406607780011566629959138159856854689824595603466033215432437223036770286683056749905687928920280088922649591351666153738221832249511014664105868663327441145423122862069197522152316991814033531561085045141066740001552801719887436856334557359160216816923591127077467428369286769861633866306186735518354359641854197900573936813269703382427677939193955115069070430890226345010898793216223104090621549776258525271925584247855080765612818528888386086213462245708213818416160805320546790087528090504329318919506441114286355914634604947386019536386505458996720209626742606291998561743763565494163154012888388914156636270642557620658226411742704423816579283259616070876855352067968840357827180598425506523132678702432993214352500632252553635373687412129843156170362941188917694611276976424778340946478569062206208468839970439870060852949614182174380799001409101295501298248270198039489504007269596344314032243708892615120098084479688552343200364590499987373307799379704122976004264062297522915320256932488171273452465884539906609373210033407056429248661146477498283385686643317437942340318212432164330803281885734596097280785496524227107865912280911707813524971345991782991482677585138950482734567713992373203712640535528733620039134474767185355834902846451505034075421158708181337232980956275703775352511516555980282635823671170665420675423169131436156365094297184718228671217720051583363185858594929084271598773564652535941938329639643065125881992749816009205526663053074472414765132189570289080049683888689772974281186172009316110938844575292703834293642487000054473863521541991589694779958678558294820635057675228277622057063960542086485464210558983849444897216672353467389758659534288789429719970523677700598439736181995053444456825456845611551146033127289519534998875812739863655311115873092681413776682564093398748949279146292969614493186001131830811938213970902679670563218773104577003179954658163333945293791755959315380811143845021003109673579973568334483499748866479058143618411038284824059113314325394559587592862267555161086169010808739064881066984705823419800256837946107605223980178279777409682580723915617451204083499650926457157682192622470128782455174937305784882049050404826652385846913998351181590990606294385996878493966921583659064688494695482154589068726846541370829599996421150850245396940793570817686592246169268880386035899011609957152793120054322957955631141034471801375545127928572520533514646778662586355117564942904879870303250416469048766484530661131518293434172327501818143118105828816311406780582022913995122899460460458730730483681820759633871875391089433134160124351034332405084227188465330141728568979792346268446850719687556326855694654521017459812403904898009153180443644377829891068195448949282478760395836348189337823761536926497274103093921005574838087114288567205801893409817995593573102575148469323414536993225542999380621593178958847443475357752102775370505775039843995106528448152248687993855160890961017721688101554852377261132405307864190673903939765993519521926529105948164631169778419501324446059558510979393972515275550052322464962046378709053840220022892414932290122701127449375933296465013359104495228466536590729440274108416921100320512152522849733527700170536436790435333833491607326790774896611585233406020188866867307922141487192440296292805649767326258484874727301715107745275118727304405842145009109357850870292266834730287600130461404468230361694508683857904874891351875877058860884058008958045378244746833787983691125736117345929683459299784768193690306018781575499985530272271426829943064636072137954279416540639073009381899238550716851830822835359103429999240357779409578249666066457466412538462512466332657463828207016041748001729633498640152012236796662417827216798011791353600052782207139198710413844089441260416241811642180310648767661906912629732119195640305897589384765010500293004900314781133038324885521772374064238371452210276705151598268674601743778777546768759330461791328269292312757464963369680099907845062721725452119200605801647994575360090630017968342882520141481370528622656416049797103696456549561413220818949283458632642991387170147917164759838182191803743082456809829476330797692542514529247131163723310507972995168468958473471117676292852755819508757902602077561951521813333958663987233465078212235919891898114538985644620544608467496513310852623452422885512368440321861730935026303843196359686970329791465852909352287309008797982946378342708140386378541922175203608183762516426988293199772626015991929374510011511018113954095626294539295879947517702234214220561091742718005044296458332906900272569607393598906707895278787975364542314713598638697912581893257109854400453820880454029075325868785682909988805297161138943949624050926130696713792766374381684745075254756161441086301580632978834292002587851077988787397395485432676891813494202491558134607060845398906314632818286170898575096562258384593141587890517891671185767186048862685245447968684774788152466952371331637148215597319590795150274621797936777659348258254975214513160002001594040219162151131324796249448166013270322683087607310932933092078891796657893730031048493418549289652699061156949062469480375790786699685637692884361362070476601962028751825096908871653102752207454287523858216072954302375348609923767248900388056656754371949327793302453287580492700096916017033980647300976062700283326801109800862465575119104368631673674715699153215041457920411282470431257006236709543263003736846835912329637924369182684375639038249608623604959772471810572092559801040457128443813196306907546137028392628601560584907852822848857094628335397710292093614098005378724803700035743409822474533896453808969964410533588828880105859596309296740661001173157029405459419222413617656920165264737828947931496997005650354001229243471868013597765536712594384203733157363053540999284644704374176793927997317590049539220421785404485114775312342074786238583814646578842837126635190973814960098472108976127242038658408013666518165203251187337065919765396365772333289818717465249278436212357715968058691625969757518693088358768861569763910064974652783714786722083760762952344718057677906513536269336420936625462463021512807065600351402438733590356539836498742601047195615098837306154262176983828196331080898083421467472055765368637564531464540326602326830834622596918510636003443542271363690339085594592249098695884486716783193678681372120068254403602743430032026739771200727969111576403865691047091555625431167040324660344410598129324119400234014596901553060802037404382485128225349694063203505778654191229481671107662363002867354937982766698293180456598152818125250399054554313808193321852082351909144096209142303354854527950791824453304404569060221882410692384311789226739522098957907135585963141014568819455140335584703287460577929154610912864096243596949590657568737913037773195407053799725946579024597865652498118494319591353160792907721681660405069096774216698137720641192968087985827596516793410041758611761846077020033865356702603790718409496539860145979842209661287036587622412906716775579485167024388862792721970814683337558173993670898591584310820969498192167668520612605518299474173157032305703298054001654171432183301462653931707260863498103728837100214986621242630116168939268828663130310621734362704901171010793401059693382288553368136467555896430060189025291994248445667235256948125781436297585747673170929565232470383159744128851760110896607012428842468376118546351443241617403886819151097906717784153429105938073869426992728333514581099961181015498320381183060584471304609166711750605434262519558225253341824826635229320096236135850762156336508844689764213593074978320246457286166178572082014641938510140243823189488987105778725531767127201636049723766830351415720078674247657614624852340260952198961384721754467207759348241501767861881635235425175582944630760132378441448202655518468470941689151270082686012376607760734258868382298036724233559167498293478011632078687528133860675203337894843451001193778513168330893073158875349467576279953551989462010900239758860020163829152167142547723949891282893156795540422926622257566271806697181261678808847945748505489046545994772820093422366957807676892393107095931115848023237577385963311188610212755556106660186101537846235175308800405734464551467692565006502576021169040226147797138388172899050296896728056023469518849804406619524905111074809889581710621251396154075260757536395185226248327935830669714175246469955906054133660295176561830376905807412459514941052959672781033793515996652497652918660352099073864719196433542251458481605987576800595921668608025032473865782292722038574669851317359844748353366117270496121814505493293312277000001537912049185302128807937245667380957434747813725939211153298956455695769303521196999302018118261740817483742974512108029012590271706415307475762579357793874651312116044416273928201430171095902076465509718174858702944399857967954519612941531165843947183786321089032352420804837747775030935795185608743585567363670533671460086215924767677200248799783576196176727667197073671311263155701794432134386133199656101854389556641982650478430273081446785781505245015439574628594563731185602952212652815612674541401325455529226985425244372316579218272381276123874327748103582532485201514991354296328390606095351049355201086018887450694073927896066947801106454039802124290829331087334982245160161222066019815022694898945270925219633721810557237995820193495985561093973364284298457031746511824462646316451532257946838942938296857848673678428330456972917331869111498048233122740976912332721842539782894083849683122409469717839406257029246041656195192057956552926845155252811419248236312758471356614365883409620779436348509705546568470853879045542540246458961843060637247188084023782351591937197539080959928719799518796375310962530089427203162564063605069956271858705866954712024360252566202257747584232614026108267535634012479459207959821062470373341117422072679096020365639067743477309345989770464539211215078293707772438896617896734419608847847257255859490483481250182980350583926389533317257512690369442388559900636344420463020749682123962332949721091692247007295290831566596119522067321608741693694576054823096567859840454541203179429962811396084696357297994188284238899183485797396496914980269953799577640809663554685219659328526256156755508490057491691292958687063800752960974807021402026402725576372217306768978306174670026918770094703192845687724106895211341000535675523390486881532182426801176748977294522336068629845126772110548762550637530752821779116565405770201199091969408683591221546683794019079850978545059157490358398951673795263621857565049929276990687673938462203162204697798011992989834704459179334246703019372894297323975037245646997691221360211863275109245733807758896551377340482434528849828377020098745969530766123184681160656976551791887507259984802427218814812308422548017101603944492071667395370092385047050066557001873905277373961024996458613212026555797549928255807772201072742830376113014424311132097683393852153403573454458397207135887284994628494257167866630602834767911876243001493987022645582585308298297224725681094189605012232149866013345727490561071020116270769611429983828679783497421796632454257160474300280929607421329788542542467263971251476887119386865455427831635530708348183697766077946776088731319586559033597122300381875552597074072633365621870134824054860888268877238179787063163119277991242778563251019409627287758029483202018417779474023768576144030453534547445610070621632123815131316295080386789472151824187222720175087705480072302134047652058412317739124988257569281936760651276869568745725378373785082002872886404844801894649842761649341977479354383596404164341125185341938192828182276378245706643794052620994820479728806602345070262804572495334400729505367378656181463645731248349324085648639146552827519313574421672661448724985566844038025876627402416231210606484200369083678425204162413984757560015093922679637813395366626309083111389158438605095664852519248257888337062428662965083858877279532864322343348645313278389619289627754637808566241093444932168726478627114972315501256559419680680884783498603454365357429878762498318035913875699028517610958466950965707652045732504491835410507988248670719958730735738838950919457218560244569675082190039271681665295005022499472518064400212701508671318745472770562131261562335661686293993303151602374806471847895484427235950028944018064008581993983352811025364440961775761466246213253164204283765912168627695249449383307676898290911872684467598181542953878461097911852239040162665519036643269370184109069721975516072746553683962830592861358827962480294250070820898931584021148659025132388832363680266240156879701180139613271368602596634780820920362298830252231360779547347199018203304143453402330920868039983792803272294770290180064966431182422976074305892711060960410151240964516903628023208776371148168198577400344727515450097620661326691289167950166213092235524621148314831994753614563932144311447967383431031510617800627289214187060858297246627060929759345989591434685669655938348453991700396313796201559084001574133086762259388443409705138544369210816468731083571588017347222345173295980019283982422529306182010203674896016696827996661876959329303332710059355804787392761076224382403924655735289035948118012312052285929180373723248629164658967970887052487329943681505887841815455767825950423639213860846710710936384719926048223889664928282686980856124928973761576177704171675185086662314296081042501426734987352547074491457697146083470350019659167588948515712126064761606708086642528648483996936090233206863843946955444980807158521197612781810730360555654645834441312476121813470850970710302657160470863971648537093306353923225844181597937290442703120409037019336304320673523120414886129266245077186696371609833161292885118994240603680005349471299035953975165194510539972046784911735919777849345719354715550900251272399390165870703026123469130117661901968438608702443996974351855076972078567126154358020758167330157280266988181240123002560382911565649176878392495740882971600165427417364138480930525050082441234956341661507173836954254617128282901660493512038304973385055395262612615197728495889239266140574536030768310671653585039571683661375952002329865177480547874710525808467161701842026466292783829015999342249877484294823549578443084053626847056514253496324753694186383263309223801093823681450487510356209472958996215908499353967850361756152141291006843340991230687756445673452729059690885725842400588809580295183570095657337980069764200704588400247638547558210751957127461865802820680330525910450246840925569362630940703002266837830066126977126370395367057612985965710771785322702514433976327017216502046962101398096021806673971130675909657562268339865437806151994468214887882729873013201724128056310570967324392943998628481341465980198263935296289011197978522620882840657604131890337726745596636552112807876640574355497418070272903283046248150260233854730790485759020840151791059254749415974708151243581297326082797136514206601519780152817676213234823432351122368661591158390536504545747356951632109496744368027277093154875722241958197663192036982006772033497099013621867116421690820733964328783425934936889703668897852531206895228163933098043136778124569840589726852551419772886857762054885391116173295486640669093164984069113453002144400308875213645006813485954913792100285916064050919198307073245808876747480463941004083483065113514850102431893914241494247522252776215644851634506642879726944304240223869763702600241741944484583564366738781510789843391709419418374281802931020501282564763726401789670247351670644505361724813094653392824213656882227183519559960194419773591457586431097929420628639836355799304191084687052152480458425383719237239352055675100681532511737364612885002560271228552308253664102226270122996265095009220722092227944495350842003408560479549598871699454256211186971230744672927189141994717217817589869544413587027970181087135394149908427180381996123104101695447013589139062749585680313665618849749352275011926281965411827635498253835555647822612674511316562249563964834862617787757001385535458295844635281555900705803284082500610191199994236509088812424250481866160015907723383889437777306938417742336168174464676590210938621235653661060718959224360233760669639119963423460703948906723751483388392804385055619074074415188655432255777753969735504830037416733156297284027545222118973461510181027567838682175714906363697215384800771815651253121216005324646396847178749594947302301009205359593894370376805527263214895259788272636965349136119810456803311981233830147665617627145120675754826386689995114513815222579740634618233680344797746915512542715429523633538847720977600555100338923670607071883661412186833492873983810643444023682219867427831217840916867221012481241426875980131699968560617243682469993058679110598428754190974469485268894293728389309559930217119152322278986383894445128893225923598116862003117443411273627266124753980330738734895422010351598398774868735127324886135133987991653608146706181508119541332879868115179062978048310676332010483587610398392681003958802354680371785298068045787753591707712755301637724418698373864702932402055445533553092511686396846462391456614182725793986740097817795143188759273200624913258404686968726874876400210730937142254550628076485676658730969520326324404672956223714687856234318670651855725862272753787699487319480921629710291317570932954056658313816960472465639612512270673168153219349937916133342672111614778979368601235216050627945627484758282607759447749583042780612994611720423891205097917455812559938665293486979655926653866889680746950473186718494388747978120935482367453678666738561427975659841310424015259155010455903878135124017386584632344879745661615922735692643687783988348104363811935018583057309703857547673852284191927390881648822062927368556086051501971607973954430716435648411854574702617552829488068840000307783106737196979668561876476842848238484146647710755336138334099095844113863403981117237874613496132328598652562780308550446483274500688108570880118669465786867105998508712429424894396907166165123345353479088064380515733821384398722567414696984691283894074330418747609496758535042591569527277857425986236939880792996663868844535263012142073302221458213893020791165207234899105786478174238415398639668990248101023213760254176275124258523643958805208091064564814121126389167695767215837443555911036099772827707693966093314972919153024746015270074003277763247735390931941659669884111911078941168511546769579140544666257127007698881999493733323656122611467794886899495375935707937020354096581242160346776782725823294015115442415975937677649755377889920187993707927799683150929636426128649908180975737027957562253466526837796119780294574888163159496920562820891410088381143482444909028629421661121151068439112237821219238103449784694275878796973329130144578600689433356475598771549327395011610338619171804712377345505674108781087197037164286202642439850742443094972909078661292971339479167577716749076317632356766526482302786985654635809128871686902618102269412682393004181205696099361010703726124796615405679176642103028102792939968731389334544743173938779985424229813455045494184735765287950067846613809776368953684020966401162319192096453235212535021705475469148901284462500770692728108132513000348427513497707593436591978555556175386831070351010041000931374446249071265733331795504188713878456417763131065602489179393261318476806940578318912592724478677356459102554459702509062231003503953348686064377506308860702376215792127788474097963574808648612811625750823681460891622064148156968840448226821268128578862243875393780117413241401549788381770595221320836650473424743183992263563159242391461120293747586412533380512300067592582693970802554686837770808575040096513756874095051165522535744955317036522443268269545446018187360744202026421502243289582650464956137027916106821002720255443221090783344572345178763346604239885678459736192919398472069953169638352438959777309026057367060698963780161468682547265009413447226498421953943363373820327765320611964014249944827433685527372549109234221198048070865982664159386210211492495109335420463426638695230046042939237291851693643799205512872850140120117440013458053740034986179281219761679042952244244308179122983373140098400038507376801115218550876356025956019382850835961450554071894620185131929544697640953351327688278763363914868315304846086998961232215594925832377483492026427126955114736135946740004177975977190131871694892982051244054323587215823051689873256245927345839576357929012719814751156195707877781076059712373779925392571751301301102111381136045723216070862792599611026427674704540022776861372469607860025374996940219276223456543271183357310685288255706186332206618668240208898360383080706388969857922210322279185773116270906439997333654936357173853688051261051007645489246989744192917752222599659319220867788590384603761845081728019282458531819933178691984047214139195733073234274876971328023029640956553811368816267565535273927892047833450046743490569167016417859620254975543285778647186429042517806501253900656562574444959378261457401793492472196112776911947416055875424662133557112564218543040459142864433368017905988526521961363940826702813422216075634844264523995119548532560279842993632740807282534561867470879246133732876706342440731860004385417545766929711618416057013288479128555393961973921738314614623713642939988904818819746243421888599856746249773212451983179634586081309228482148467756859413615891025085342706555053966244618183020223125319175933259856744483036470686259497314677147806333759043777815120702307242383242772547085008013541149034437953449553565110674606285376476401706948413757266132210408820165454963880029139588747975869243850463019587040906770597101900411623267951521072245135076600547804706850499075429434526666032224287858911091058621555547626810861655810337411412214848977160844693109167272720322648080071352267339247950416720996062237920445760486084418464409764096672131488539273777020735778122668529720264730669593305752016737853678305597464176413693917932914009447847101375166382403740778642038363947505575424208337971112970913435817638620719690906358063239170432816199964281579883779901148267747003509436915992977814015914688534155931026326977852291550728634481809584326626576402749738995112726361231580754545883990399859541585373079066522265278896601923070010522740983110763194869565791105654135838687864350589158308062654190842707865560218424095217637087966050122556352171644621391568789154309793938593378125469522286594805529591755426396098345550195271286412891071361108985642386426571658502418656945530154253362817762364447846287533826827422895701905229052410643326998011814851690474390802228279428391111693584728597705907023497440626896881339650110811945779667061342244795165636541513328147787750756293926628164796574449748291894208449713363690168952713059775857338919055446416020085356812761501856306784368304171867797930280512523025142680869779356830235365727530372046195195407312119527277445645563527896822859110450208043971140569008461862373086376773185143387686882858607592741322782016621416781653484586126656407759481922514667494903032012577800487165633028554577354752365868333040925318921934955244324924149153748836677945572069304666241126582018826294137590273129655628245579874323132236128630138836595738665170957508030577866117992100017167429433425203469635958294238404676089009221949803029579817930034669150574836189212289455664449404145951690287972276561625025158223109678384759246327153163222680807332184778107615486999682089968761632075677738779967576818409770020752276359444095988188361433555954007476966136623068577270156399688088861862398779852171458811142931001620439577518373562279573756022351448730006245792479152317426411479564180934062717044043294232008747972574485627752656193482623933089012954491084599857040460709399813831168452229059609130498469963235498323035304464542425021112810472020277546725414489745109730742740599421974559244398256370473267732987972232646398141552760537199498175726556275017042268620011426055578448074266159665892374326651512534519794839403310204143008386528611005991317909394681680540207926595538246186854373656243464227702451946139413485767952245431385639198802574971838348083277323525116358567426429274942838239819860297517799558596181138125713920525671139638152677948941361318364139193324459822754358713180749469830731444652186700384980612694766903685820481391549443199200823440468512211325772893129069049163090992423103839958858676978906487240775238124299568451972419146503109688898296091219243003400674646685437783298607048355126544337920487826044184492171824052522699155351896897172884138279504967237724403074831330678094614770662301159678827602219935955764707412913745251855474420173104597286808744841910080146713263135750468152250668769150903494763762301812921758022341349054436471648823782336869661550153686660418400837859190149726526559877467378401433573270287264205517456082262693238131072259008747953033163241550134128341547011633598966450056606549549761146287913330123736516526865651745164717682023015412487681401832428387253188222257398007423662967098923684304433309261063309220430670694859972745909230211398525395453244773117165802178773884622534950920772631048921821470561090799220384511182564241636366530201927322353900132643765596286432041482613221679202415120608824468324515889240753477244775402133429236380851125894136142607971456560794203108742977490843527257967271103488083602858173319248544699286614931516105589984389633070825994259581626334984267606928055869206586413909720627772018153943565154794151601797881887184052969473936121368551473343024234127556806468434918800366935334693338928984129099121989418754057493011617298259557673004374902088498522941502595968965956505235835695705050323574990168978494399140331553179142455285404751223612529930354176113427500121961622586910531738025457627533270480212725551740963809557316613425861873282825159442430429835995515264044446808119707205355217952462284482313847976455872416172338216575674334204583000202820687715871279607302523325319949970325514570212527756755428428068796866265033073092161538067857836188668708806290332328156464611004790310960029208710293597879719064759974492212083962437696010955641360402732815315963191818088016539357920244936046660780031777672220225602719690312349071687260346752350187428592728349150185674025681700887797611273048095921628525218004284270974252581455557705979865381694026407032500813476346064980814961655209411085271587215936105525823886453084521831416274967838943621938906865903277036087433996521157549325165758487676560750469151053344521647146665352366312120112482119170652944508276670519361659206419205344600869362542198925756353059229748867094937816423084656841026789890099455706593140347008074187447487644939508455528919684575726754725730123623235664513441706610621519670526069902931604271005404815396069163169535253678840252340688640965745864387796990084715402461528260193021428205560124382824848129219935233908703279987519195254825105455448523313517530664901534514487355680442022528111581154543465107830760976708167215595407076702181624711774317538232069388867060951435401795194173214402300822782600987871529266459968494974317219196658839504614682489599909707639144263826234924192189727314756476534477915074245421360964357685548744551657388850705143357572979201906427248062749791450258829657021299836628830894205610121918391508991243019936787315342034400145928353178617000644091196405734106811602595293658327361703107527012372360861362841677162606010147429488861388706959142079020787658498898582643697450187480751342957026177130062601733766708663393202026244478616603783329205499221138702166481987411296096554300936627793052785977486234974916387560380275961918921508411929196795846750679575724291399394653758302087653754946238403837175403169917602294339920888801549362630079016006537329205197191188785715996859335112188880099494060167107667516782686337039291880286005827717888241608243654638029420016524959457803239342184997506325406333220999021955249553865557306390796885055568819243342884784567597633864071302575013317425958117545191988227405770914725815000556440945391095522571371423855476863886933092857146178611701322711880120889479962868372259234302939545683821298371014313584140587605599454735161489805979096301827191777906757088086875837043215927241147704574431092986533685245522070802194157338513331334878130896391511975942469147353953413955409831826503087125297001599980824398065997570272429536418469773368134542907289216252383930676921300787048369802948406645590188645814305478825159582289773463476522075460373725867618587506741511736202730419216630421270924683851757062461601587807062696614416695058594566867245866307370073060952836861564067932140939965202391906584804762200432537331314238485066718146104624734572220135531981501868642154088792954821053331656982768478564844897536598476757348891867483719426236589891613255244129837822953344492177196760320550715914525778900470740942285767750540784981823562640107620277363030119400977958082691041812672867627439646831361192837538658028918003429300833071120336231228520242098224793785706849887264972284513481362546585934148617362229126124143707771689814917805204714545179073657817349078763117916065471508908391112923819515294569702022440302161642694409964000111616495136786739329374450352317759260913714383175509427446106145525128359595888761556249871130268650872710001582723720630140450228078933600988743713541089491505391737464586604922209317562966984682302530880870587959732191683195613122644979785481866829009144344873648520341783959278900455812842174037908191155303505951146845562643091209846660913176963666595241459421450450380540674597073856851655730590701442100862993632933833631239723577781812899760849317642267803308232380201326821998095746287259657263716087254849305456480582754527853660821462502611851574999216037517465559911124774650237870481034263649820993622634428365565339207185956835656986856906272892885213437995425199467064904765444751442284247314223145962548473336567093255276077904309403941610265008105933549549172046735137332717996769958305064284042664506749513938925618740894160937862091467047946956455873516685818980875443877903339675480175671543753564365293211445927523502629367541399802847046823018858721462285852274704433346804545186299583982154730202818930930162722911273415930332792187789045944706491265698089610901914942480487549623586857601356699686591889531079238723815308530869039509150696836553232840395562899353660818141444450673256695557033763966093295899163913580412152062103087519817557835181487985996320928742030938766194899445646333640580286306472571415474942533225704069509653641357019254763416240683954470509027088060196604379428416787654956369889870878598188882672275491148906700022431928335131718258103711192646176548124386854735148992622834800727920934880649345731787750064969097463521863899847619270646860605920552263762765367195058341139638589230628103394910304789037760682245510445069678448474455222154131880937996989867563910757921861178113005652648519833601285103686630925678091033431356536776235878283416813698708803822181041567430779410147753413167796435520037469986892260207805432513309571722041700655623455460220466299305835847286019863904142395852004326998467915205078261462013906963673112000120159431347939379173201877234823642126626706522858373421908313004157690074355208052169860049259484533853249469590433693840797481293990419942501398170055445392438396303857964002689602325976553969449030178739200986920137486828631734620559912472022063636439315998076354488665128958995088389002560469198722917281504881872905601076358904320239565655482922871530037410161593846562189927017166793182807720556897899562199757876045275135411462513705929823472074269237082436534956217055997139421591210618937012119312259174673520473366313142025272334223960762865884425812221884947863426062573293732698806288641158878489221832691455376717150221948801912619201599984314314827673855520946583487196604757304697446443826427870131568803451828792307818680990754442838158887502223699085936018638046611971208219302485609499463744655835906795520846566380345448574138231413265586009088261044312021250135135621588107890814982788895089622111428004694768104471098600356710315783496123557682313740996601952678719989961928574528580034832304868292049469590034748640204855741455673526836475132554024790431816393028892435406458385060356857988449316024301755412640669455902920979363317688671519539696249586550793124226090327617770135303466325005247339596567808755142797438054456275537394361037873047229324292177621032222878374573704280574611868135820094184640744606548079274075362693038623644881599763003731286280578249222105630952920612912193872275487565410217532495946936682835207028191213296932711158241961755823131987703895227570709944733785219654813703458123752649267563640311784508559143023853065997717513052367982026442436007736924863637747334723762927905131991440040098444284405220376240938548029119487388694020007979890415782664327636765767651696995011072379301831118052284129623768956540096730676661105422754956929140301022841806314398582976553370313111607984403743331584204041160474445267013383551276134575789392569202644123081058533185278249929859315984225401354021387602781356683149944310421265493786791484884597320500396043220243810035225022147016157676068993770109502645421346191508745502490447395142316408058582882778879439021536850691853261146491707968279745407364485402632934664005814491015446964249646425680433250982292463055393325510964869204570474577112267372555880219011048576227363270557170898079002756583918742840938103881923912091669796133441931852976447785356013681537728371549541301805777119084053986044920538663874905804274593792415774505287288009485070649900380851730170142325911035189746719903578635102495736717295333594853927620765649352340383968392676672958307155273112717503455551289772149232497975884289682714142930469015094388053649184203236464845386803508668995415578114599535064897040853023776062280242733734078597490081698241538995300128508545988263477071822618355869227396608459600567573168934533880545382914673930898930137416701432113298829631945346393389965640112235965868557002553427745301707903895019556677815703567820298455945826420481897180623434314743437129619115836502907353778277359827646012539272111057023592875084759168560245865110176021199663569682581646998778139069635543963488285015354145535125728066599073071830623562054816043353241414098472768841852868102608746200109153184371945841949536468073345782352498056755565721534586112493711682978499256143589834003794952649670737296840537750332865739323325653805250274864748512310718501563929345738470892814342365773149839809408542688189381979429952695799367599372381647192338614303049616615922317787547523705380512833558051761910003056176239457861741454321376880199989706379777618462222250990913707704697203843856302534088560117274672766602403508555115945082004351064813522157549193456201313996095887610739941773885870708781366619654441991439000518177760210485710777509492531304180871429089963532524564462488122465582531066002830948244337191890313312274687023191627410619751348509329940085200060678223206313040066361822864815637029734464278615926159984222608592493089410506930571281642427363553687798165288727627914204764005752035142737179654399435617559944176007517190403402019305473081352342344724785654398540899899569573063482671583237205061284510293588435018007944359508819101337562548369426345231851571992705347587206876408814245028998935979663746707550004601835299822031377232517140092249678525745174959351786925599909443334588466866127033026733399981021126767083644875322683119781815767505370892832119644184464326589021965370836055316866568880497194041372987387359575821295211111397610438294186703593765409606082410414963700059719000019678791135711297362937477994433501607221748300761120706891338202747103764806997015825487676111775539911921568442302003812005902539639499851676650523596249476855450315872870875643848433449263379492519159864128201033209948853953315212858541924471726443709675965542354730077331839862373108790814582918767357229796076846826574368814698539822217139309161985490932366525596683533592394828581312112509490493431793489107464216357683488807356758157257175400517231522622208027320737755958581988818700407414239085352858757174887424304188536459114311928317475843511730034186385319061752476223626481192267842173874715515837934850985633657974847002529116127119376263064684070277630704961870304931440596418055629436020353782476017322646416960217388467042902143533795054585231227855730686262777248916591914468047235316489151709053045032428315494792365738976856234954298627673248851406548304290894222306340825047874339268630489383843538843366279476950133787590073744060859126417311505392431988491976908350447777316730706129377077288651581730186964883552656427860773327902540028981568522458844854121589512007503654833783644000816472974414213028740484085822009102316050593230602493141945214368622959377531792757772533465008335442963875913331392386456953569026826528607040549565539078988497655018584830852291201945824598519463888820411281743431441356696825876325188584475481349447313175706327112410724400403672556781209438021751096423990163414472335929944475751899727021789775842996548372839018512926254097456601178862577734844053798418304521625076260291136379544840759196967533547771261923909689224460248834856366933023568928750413968244766374024580261570331968205925452894802883434043873267075040353811077909439582110697047143274533836875216966310382016441367569482019588982531696145756065411885531371265956201992103055881581541017242624290365582875824812208931073147366202500855849085086871243363574981240433242090835507188747439659528658916616465195181218850082565777393192680902293089072188655059836313284620675831028633283545858367308928580566358235417868038730487559135463595567459660115103160468767396792023551052657836688134163057568631853595106520084329801049966260844291220287716076585157003330159410310972527374992705638412685488500056081761421033038608458275345762327086020759271839099585270905246783984022294699694465700294454962981712801549412050808089238204577857003945324383258778326103081644449376902352642211137400758735743263203478636675464535209270540588935717015375870834932693213866106464388194042614419178992831230997079782563352250073901454359547611290724794095436372557999039315434376374154180714980369928960505872561416291610766397882854118281696272489575581718416673354485837513735732069705931607701306257446748586371994691351781013825810648100205579506347757072398791776038585366544658583052899779554857008948888996694101564919662376295531297137097016805073655837314271721014830767783850125555636499823460982526034498372262192585869376565114870134128291843258164424558583067747114193613108898098659676393373632390583179533153214276187620511191347174134889201461840018025739737610093321042912321899371342707014564585519338274962439481035120345268917126818710661765905450017058886225633585187428869669161788626061788763251927088093894063928756960295731148768345120064923438521433522526271011684083895122119583616048167069848200215231486900863977947931025655680707556968205089048467516789003863069848911662458813670142377615342312545818104811059207378475518379297143187480329910690029585693905805303428010457109165735051049061515742769303340398761680327885342643804123459087233348877207023351307622291445647656635469865832364437367927676548114993438781155022601636592861793123136570122693132128549355440487100265491841602912587410322589084132430775585179828641754907641670213990836675005189797088227886473592888146233728083622596395430570722270987121195475822080647159506223311204711773356049468088867378976726516011893273032327662652559063817048800460183881073282831396742738417449841833479965330674873607015596317616955151296992092495960206981074717932822732143905967657562285176689435519675205233077223263331350003763072698465344802619233084796776431702439426376986650408616954493634941060629673628513501761223372395887858655100724303123405820962210908694230045854005029140646456279146152114521004040126054838862504632499965471178941187255067473760754151284869482688408765204458882629328882567485871824306659451597951591547192284141754825004668240496748627778156373631722431569703316466668607229398575173853577302044773773536563385446430151819147743137891622710696403004273862883355859617155248623945552471205274854410501493396101732233438429082481836620825843059246885618226021043789721691785960881859266049848182174253518150768493313785344333229618156889493000013721068309678673114420809893503574299365306260457690147088308099728037290392502817318535658076745077865160512670174869992089313939545939188319666222935975030848125466511142951379788976240265889811990583300405794188211510432025505352408737823336719410652928272892830436732148906627407013994682452442641220268689622643835540313630286607892061538132853062303256541959560934436617067023838681552890057726561441283548686310840713218456414526315554098765004848020403303577625741220158118866882713513818062533747744279614805157656726686005576883449131508470170440887477447071741733261045548870817326838049118996916291410429448442669675905113696330715853466553466515113037759261794844573937665436703172917374004156798337007439957064335669188932716177257977338272104877765942726417240543498816389397593504735882900210153387047680812685036824154489846552493684861109191762071672791869198954743556212195028088302346776737910373709320977658733972275106532930703030993459285063688158926235435067048798444867486435110557749638832636292083703861248812347780242437115856529031117951875809262703043574960975144947940619629510897364582420176425204073727872395653188230216292370626604857144824030614833170936369570270951739667135343600070548856184568920879112982384640362909953486809699980842695251438412298859767736415724482200470716632988312604108401804436018253603999002936830669565276047887666862024988990536705129204002501600426104572819387005524810793995414259819740982345381100641670857420515901823046716557342058651673798732734055636998951662437814687413319983629403192368683554026045315671222783492803344997822354513385579596508415214111227447155737742400887069034630712172324167922721489508308587724383006110137247704351966711005625287239775771869696910971598326544906282263848602632828641010048249697598030263319916308756719846877100930759232782803301561260674026057212340613609006119384196863117678588651538696731462943970193491787317462020293463650139732742306432354443773536655403222862049117596191321516445601679178217667104426588569131969395919845381820110701340094079694992982868214183805944774447164943609925224550581701845931045092802644506896446777484595264329751711627537640231408366568928566508024550938014566863269788575882322455952598278922629058345886119465707923363073409721275046388010150123066171775666868096318683192804829439369442384859035768511831016961178909858902860555601855291682072461941703565778347881680551266555090153851302293098554948162599012745794897574732347714774526668504336459636360161827079950742557639962634861622177462352488242169604727734953732487059309661003172036668330187067159834228356932949301092634468845413013367544201234080392560309275522102123380121980535277669836052888619477976175826458997459734727909125681931625916614683292024941559848894826147336352888642931807374626046950752866209498835007315950015109868742581053485292665482392969440882327585409617031647322543047494304613379944524965093712307189609019204104222548866551864080530322675536711868074435526376900601071352082266982869930105880884035028948641958672144154671009395543232529891337319225924149548486545021217112439195049160342023732790454605498330670562405927834161301314800432966095274411413882038029298710760281541892313823180554701846314543264108643330653581765128545205738834967613263306290361458100637627096268450524162194353339654401368214654492575603235771643989934180416423747173068988961196605440,
     [580646329190496, 564325454709793, 567624123810849, 2415337909841188095370712234775366329940453084132835857266049504924725359055737824086313825244435698113625555515733320703791997618422932927130876340507898974831970862671654, 580646329190496, 580646329190496, 123421290727520, 29555348843892884114554473451402638121131523654446667231592395477128296782102949577504270720793929730252074967418573371453760774711516753553972491733492318378089694144822791812595758098738712190671594632690661952890282760813838174646507314074137506611328209393161, 268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972, 268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972, 580648478836960, 564325454480417, 565425436073185, 567624392152225, 567624392152225, 580577608665184, 580577608665184, 580648476706912, 580687135738080, 1461551814183058052351566407747190105717760066978, 265752994540108411252272281131948634137862342345329376603206483602215547622169549049995749800335678340, 564325823677473, 564325823677473, 1464361708588496461248882028300339658628276687779, 1461507212527836739910363371722207058301473523106, 1461529513358105862263739523306341408103803127714, 1461551814188374984617115674890475757906132731298, 1461551825077410726087146505718463195722715497890, 265752994540085751962200810330748666540694791401796776248839312137504071611063059066227675669033714564, 564325823677473, 564325823677473, 567624358565025, 1464356230722953767981422175021998432235200972194, 88236917590112, 88236917590112, 567624358565025, 1982749284860969392887280207987783610871466996499715810074701766986012142199930256843420905335557281536995470394971298990700930294072251032205285481135405141467279224284882726, 1982764410194750122970980988588570105092407386125972114495166369041701948151521137401203421325884975014295109256012642819327829699128722755981148234415443998050459234917656358, 2968221476721395911463059958353637030322414197924683716333860813541162146582843238778888601151044450904936008831456644952262218590266075805562031838614423566094237396703880998, 283125590787105, 283125590787105, 284225102417121, 36835019719713, 36835019719713, 37934531349729, 45631112750369, 91411103124259396610367800923972526316529911714, 3753987525634551472636854637876122082683768701195153515238589172864279899979552012551243447611881325613673866508246157304274748732751201142015427034429716945337859866652997345406900339875747082144916600661475431746059568716674567666356191966965489574346762234382760, 142388236649505, 182710702416187494792801618027792928452528048034, 283125590787105, 283125590787105, 283125590787105, 283125590787105, 2062153481806272082696230099498809485374663185562076457660896771723864471687240533595123451007167003469957402452784032660537998172102876044099509281235822902922248959058492711, 142388236649505, 142388236649505, 580578715961440, 580578715961440, 1461864025804167289658714133649602292448175063971, 580613075699808, 580613075699808, 1461596415838362441859455598862257813112626611107, 1461551814177824197152664610067797544538059572131, 1461864025801591910099930732245425747610332038051, 580578715961440, 185542907841756801165800578694734280144485352355, 580613075699808, 580613075699808, 580613075699808, 1464356317830588357568695271320917333352907279778, 88031866652768, 88031866652768, 88031866652768, 88031866652768, 88031866652768, 88031866652768, 580681799370976, 580686094469344, 1464356317832582207168276303168047247359289601442, 228842373646560, 185542907841756780883390975043062730293032256419, 580680791098401, 88238024886368, 88238024886368, 1464356317835240673301050880071292279017733361058, 48526606668269102587544453187528831558675071907, 88238024886368, 88238024886368, 88238025082976, 88238025082976, 731110419545566014228979025326678953383424164771, 132876499250053204127652857062343501514054441412196596376778551283343757072117136448543640861693941573, 551485161054599252787988895751659964160240593110359001461221882560037137441668838095124126113264644, 488939176371167750122479837506656181880713256327783968008718928137630499674157553141026467699594272342208380717694967334119649877412147711245273705106453586113949278238775788022828987654694102913814260144579999718710659035175260194100678821683777910097313920622998761, 551485161054599252787988895751659964160240593110359001461221882560037663875678388681061817867629572, 234839012131548078085559836105080199830132563338198318611022250068046974525065296633660349376597227498932487400348255543883611114902617517719545809388974783844475022006519385603974406137512067969002604175890734842711639481328222617932207504951225870188562122998760, 282850713142305, 282850713142305, 290547294545185, 16641875742412316784231373977134354840303423123443909307375798524182157023640718156546980745872471044, 61847696218876081133648532114025352445965965699128136345754243197869796781017837059089805213469640129870189656078346966552879686632455327101377501606759866467488212049706022, 239867512599282460298726820536461589501687638947, 368231298520029814262402438815419302682451772323, 282850713142305, 282850713142305, 282850713142305, 283950224772321, 282850713142305, 286149248029857, 53054727620704, 53053653846112, 88238024886368, 88238024886368, 88238024886368, 88238024886368, 551485184257712170723207426278453692238237792974056778249639716234397629292367806759544118629702756, 158606773258464, 730764756684370066222287342824270999519756551075, 730775907099504627398975418616329149663840306083, 730753606354306096775833882898056501233614848931, 290547294545185, 283950224772321, 286149248029857, 291962732323023090610657363470801025536376144116876581682062578581469852247580880010041601814506820, 45287664297291153648993808650978138268244481317250563670330160614406471449324272285505525987296899035862993609343178554740246496181212267370373719589899750409497238656807, 268897676423098020835753791724149516861767552324333036874781215910617549419682959670109645048299728196, 268897676423098020835753791724149516861767552324333036874781215910617549419682959670109645048299728196, 97320910774341044610083535037536984768479498633242057980421998012782913414220805353143576002760325, 2108619733444055966542291085149140100899869405817194885692192211412797122692729368549036842889311236, 291962732323023105016161381752216401732287115977390200477850003430571063239184130926755080711762948, 2108619733444055736040073892350231783795746672362558990133177616847413947728243467106780154618508292, 1978658307750130403652078844387023550925337190128941335339870008173111329784261698424267587418865036631653673914376007536767498120442862374124968042252530295595862118915200806, 2108619733444055736040073892350231783795746672362558990133177616847414474162253017692717846372873220, 1978658307750130403652075570996415654783467132576529401807680038276438053742805961390967333919391516468557901239719110707364130424259195728813801516938705951306234377877935910, 183045258415733431442659162770716032405625643939, 142113359004705, 16641875556787413440751762143777470093037922804221074878260175784881357109795955222746260086824122949, 282850713142305, 282850713142305, 282850713142305, 290547294545185, 283950224772321, 286149248029857, 580584157186272, 265785719963038019306933667855116887407957207679802917800136637640007690955765678458397693222433418116, 1978658810821847388679108615728090579101047978651067971390831864667978036068914964279267975461877719973145713458247487217472370067234666897373050072632793955033044407770146598, 580684011931872, 564325454480417, 1462220837730002255269132840286975734142606771107, 1978643241384089909763846640838663517566217621753008739587996067383891851968163714416576312575760263035096576365305019323099566474405700406895824989303594373791173648048973606, 580584157186272, 580584157186272, 256629561980004568547537148242723635068352586470684813130995139968140735703653191367933689101704056524915884114980518457546403268038815154592510599874165501662802299475750, 256629562921964637577751621226329656263099133917018383194382296224208889934676538586616993256519272046398497064536421679184748467731469186822593655338578177267449182443302, 580617442101472, 580617442101472, 228773721278688, 564085171422241, 564085171422241, 580617442101472, 580617442101472, 1464357014728881003962411330610203687763667594658, 228773721278688, 16641875742412316784231394584905083586404828919108361468810981153902126270517065813883039218458996357, 158471546996960, 580684011931872, 1464356840506301691967284378834157612050862843298, 158471546996960, 53052547564577, 368230612510778101650421410878405158918483608483, 480481077044047058460496429904277795407798509343849979714314828479431432831477821907328034907369388972818954627793929173716324220077973148534746744653711691297655496429169955457383881138911814796775579111820433041201476338578400001567173185396421427371982851077250760, 1978643215585518646978916083887156159871267932237536735174074438944238569036254857207932212696333830359420182067519764989913271592453338160472424492767452828466360228944434982, 48526606668273970384419034640617149741071345058, 256629444902802611661739412627240199085161552244778173243235960756986740629479012524466927876685169630196651010660950068126077086006890664238863144024107773695580581127974, 256658928973702200747542086469917423923579749103233441683948161990923798346693511671057231103149319381624985341298556766003577177861368323591714707605544658233161775294246, 259775868603384269922686089263728683130131485468566016744427326236565791813395494038655170418665508, 288621376783731252276945334416367344685631943167213647335793373173177097307585339572461144268354632261, 283125355906081, 286424025007137, 2967964847334094142790534565495942894290806081588745824760363666416087143454039040971400032281964117562013341988928980736524487739552181626804592627772791707390608062505008422, 2092399566058740735068065036014131628472055539333215595492349126397264093748269972767056759030486116, 2108619733444055736040121984730598892290064572253298904587185658392444794017452800824077821914738180, 148985071338529, 185542907841761638558905876609777112021473961378, 989321635434085677161180641965087114300653893817659666921525389682807852426274726002283072800574735964671661775949301924111670603124108066973411608864548411697693072246684966, 283125355676705, 989337291481332404209881939008396062211879005391383602411860134193903078962917949556422555324710468032677051326529562112872707714154677459508402106120736003863141542740884263, 36834751054881, 36834751054881, 36834751054881, 36834751054881, 17160510691429025185760866878542165099105616675, 2062168592398009454738483073582752505135686806555657344191751879816041378989950389955011373384394234210699757771692549331437069259438179541574865077308736997365389976064212263, 132875735960437393561945257729544290316199400617296354943943213104411722037246814990504141715744265316, 731110419564195731373076798821243516127178958242, 145274085835809, 145274085835809, 731132719118385533065640293497218937665729332131, 1483982438409087793570614092836927756076648413234323876023726887110886219417453821481492099791862292729260962945004370035641778919709488547275921178719928762804513259320753446, 564600567268385, 22858351047118790312341079409045840127043569058, 399673823145441, 1462215438485637117535219554264088352308708273059, 293021195251169, 564085171192865, 564188250407969, 568620656759969, 567486785393825, 568620656759969, 568483217806497, 568483217806497, 567486785393825, 36834985935905, 142388102202401, 327106055906593, 182710702416187819312595634354685742761533506978, 45631079195937, 1461596415840942698722724592725701640651419428258, 365767153431434634298232246806513907940846863139, 36834985935905, 24263303354094267839379794032493113305297618338, 399673823145441, 327106055906593, 145274320721057, 145274320721057, 36834851816481, 162201519890827817511536265787101897056688430089044941540925893613117369005752599293441561715644260, 75479248504339073950171048391661825880178811269791609704816428123630267173093951473673537873593226185371165783743980864686518509561406950282497291308893924052517132064550, 61847696335397948412474441178007984643761286017757892724673968684940390188545970188144983989892317162768855476436659762011169273134032106861866621906454730554745890689216807, 36834851816481, 36834851816481, 37934363444257, 44531466765345, 36834986165281, 108303241972961, 36834986165281, 72019123143713, 72019123143713, 72019223905313, 72019223905313, 72019358254113, 74905442321441, 298937397101151230930536545322285907068455008716405370289812855926230733386576862681559111381363210821, 88004150495328, 2108619710240942818105621363643031080818009042086879280656051476713042161879809224100738728112237892, 88244668663904, 145274186499105, 149672233010209, 1070530010783380518061108401250008830808941323650020090672272810615024616868070985346791216033844324, 290697560111706829943434310504335278661232069711091651872526776330472898002617775934295241476430117445, 3586305919750701541234212408986282653494416724026249989231212031609296238720757737027692303870448132424045724578932622200554339875146230200919171805792247704931411192699681063, 283950224772321, 16609688693064941272390051504078365796348309773574930072459219318007600310722599722875078786511161028, 182866808207135930470836328696010979763768533923, 183045214849288909297845541368941381519352800163, 183045214854273533296870515141649719302077817763, 154207986922913, 185542907841761638598597329414512522271222408610, 185542907841761638598597329414512522271222408610, 145274186499105, 185542907841761638598597329414512522271222408610, 185542907841761638598597329414513085216880862626, 36834751054881, 36834751054881, 36834751054881, 36834751054881, 36834751054881, 145274186499105, 145274186499105, 731110419564195731412768251625978926374779921826, 145274186499105, 145274320721057, 564188250506273, 564085171192865, 564085171192865, 568620656759969, 564085171192865, 36834985935905, 327106055906593])).isSome = true := by
  decide +kernel

private theorem all_sound (M : Machine4)
    (hA : M 0 0 = some (some 1, .write 0 .right))
    (hB : M 1 0 = some (some 2, .write 1 .left))
    (hC : ∃ w d, M 2 0 = some (some 0, Stmt.write w d))
    (used : UsedHyp M) (form : FormHyp M) (loop : LoopHyp M)
    (hne : ∀ z ∈ excList, M ≠ entryOf z) : CertProp M := by
  obtain ⟨w, d, hC⟩ := hC
  fin_cases w <;> cases d
  · exact tree_sound hA hB used form loop hne 0 true _ tv_0_1 hC
  · exact tree_sound hA hB used form loop hne 0 false _ tv_0_0 hC
  · exact tree_sound hA hB used form loop hne 1 true _ tv_1_1 hC
  · exact tree_sound hA hB used form loop hne 1 false _ tv_1_0 hC

end OMA.BB4C0toA

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro M run hA hB hC live used form loop hne
  exact Or.inr (OMA.BB4C0toA.all_sound M hA hB hC used form loop hne)
