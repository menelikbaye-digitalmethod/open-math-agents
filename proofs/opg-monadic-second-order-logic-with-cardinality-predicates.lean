import OMAStatements.S_opg_monadic_second_order_logic_with_cardinality_predicates

-- Problem: Monadic second-order logic with cardinality predicates
-- Upstream: formal-conjectures statements/opg-monadic-second-order-logic-with-cardinality-predicates.lean:0 (declaration OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates.main)

namespace OMA_Disproof_MSO_Card

open OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates

/-! ### Section 1: Edgeless graphs and the full-set cardinality formula -/

def edgeless (n : ℕ) : Graph := ⟨n, fun _ _ => false⟩

lemma flatMap_const_list {α β : Type*} (l : List α) (c : List β) :
    l.flatMap (fun _ => c) = (List.replicate l.length c).flatten := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [ih, List.replicate_succ]

lemma edgeless_encode (n : ℕ) :
    Graph.encode (edgeless n) = List.replicate n true ++ List.replicate (n * n + 1) false := by
  unfold Graph.encode edgeless
  congr 1
  have hrow : (fun _ : Fin n => (List.finRange n).map (fun _ : Fin n => false)) =
      (fun _ : Fin n => List.replicate n false) := by
    funext _
    rw [List.map_const', List.length_finRange]
  dsimp only
  rw [hrow, flatMap_const_list, List.length_finRange, List.flatten_replicate_replicate,
    ← List.replicate_succ]

lemma edgeless_encode_length (n : ℕ) :
    (Graph.encode (edgeless n)).length = n * n + n + 1 := by
  rw [edgeless_encode, List.length_append, List.length_replicate, List.length_replicate]
  omega

def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

lemma starGraph_isTree (n : ℕ) : (starGraph n).IsTree := by
  constructor
  · refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin (n + 1), (starGraph n).Reachable w 0 := fun w => by
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl _
      · have hadj : (starGraph n).Adj w 0 := Or.inr ⟨rfl, hw⟩
        exact hadj.reachable
    exact (h0 u).trans (h0 v).symm
  · intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    match p with
    | .nil => simp at hlen
    | .cons _ .nil => simp at hlen
    | .cons _ (.cons _ .nil) => simp at hlen
    | .cons (u := a) (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3 w)) =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
        List.mem_cons] at hnd
      change (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) at h1
      change (b = 0 ∧ c ≠ 0) ∨ (c = 0 ∧ b ≠ 0) at h2
      change (c = 0 ∧ d ≠ 0) ∨ (d = 0 ∧ c ≠ 0) at h3
      rcases h1 with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
      · subst ha0
        have hc0 : c = 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hb0; exact h
        subst hc0
        have hd0 : d ≠ 0 := by rcases h3 with ⟨_, h⟩ | ⟨h, h'⟩; exact h; exact absurd rfl h'
        cases w with
        | nil => exact absurd rfl hd0
        | cons _ w' =>
          have hmem : (0 : Fin (n + 1)) ∈ w'.support := SimpleGraph.Walk.end_mem_support w'
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.2.1 (Or.inr hmem)
      · subst hb0
        have hc0 : c ≠ 0 := by rcases h2 with ⟨_, h⟩ | ⟨h, h'⟩; exact h; exact absurd rfl h'
        have hd0 : d = 0 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hc0; exact h
        subst hd0
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w))

lemma edgeless_treewidthLE_zero (n : ℕ) : (edgeless n).TreewidthLE 0 := by
  cases n with
  | zero =>
    refine ⟨1, ⊥, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · refine ⟨fun u v => ?_⟩
        fin_cases u; fin_cases v
        exact SimpleGraph.Reachable.refl _
      · intro v p hp
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => exact h
    · intro v; exact Fin.elim0 v
    · intro u; exact Fin.elim0 u
    · intro v; exact Fin.elim0 v
    · intro _; simp
  | succ k =>
    refine ⟨k + 1, starGraph k, fun t => {t}, starGraph_isTree k, ?_, ?_, ?_, ?_⟩
    · intro v; exact ⟨v, Finset.mem_singleton_self v⟩
    · intro u v h; simp [edgeless] at h
    · intro v
      refine { nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩, preconnected := fun a b => ?_ }
      have hab : a = b := by
        apply Subtype.ext
        have ha : v = a.1 := Finset.mem_singleton.mp a.2
        have hb : v = b.1 := Finset.mem_singleton.mp b.2
        exact ha.symm.trans hb
      rw [hab]
    · intro t; change ({t} : Finset (Fin (k + 1))).card ≤ 1; simp

def cardAllFormula : Formula :=
  .exS 0 (.and (.neg (.exV 0 (.neg (.mem 0 0)))) (.cardIn 0))

lemma cardAllFormula_closed : cardAllFormula.Closed := by
  simp [Formula.Closed, cardAllFormula, Formula.freeV, Formula.freeS]

lemma models_cardAllFormula (A : Set ℕ) (G : Graph) :
    Models A G cardAllFormula ↔ G.n ∈ A := by
  simp only [Models, cardAllFormula, Formula.Sat, Function.update_self, not_exists, not_and,
    not_not]
  constructor
  · rintro ⟨S, hsub, hall, hcard⟩
    have hS : S = Finset.range G.n := by
      ext v
      constructor
      · intro hv; exact hsub hv
      · intro hv; exact hall v (Finset.mem_range.mp hv)
    rwa [hS, Finset.card_range] at hcard
  · intro hn
    refine ⟨Finset.range G.n, Finset.Subset.rfl, fun v hv => Finset.mem_range.mpr hv, ?_⟩
    simpa [Finset.card_range] using hn

/-! ### Section 2: Flat micro-operation TM simulator and Primrec diagonal set -/

abbrev Instr := ((ℕ × ℕ) × ℕ) × List ℕ
abbrev SimCfg := (Option ℕ × ℕ) × List (List ℕ)
abbrev MachineParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev FlatMachine := List Instr × MachineParams

def headCode (s : List ℕ) : ℕ :=
  Option.casesOn s.head? 0 Nat.succ

def execPush (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some b, v), stks.set a (tbl.getD v 0 :: stks.getD a []))

def execPeek (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some b, tbl.getD (Nat.pair v (headCode (stks.getD a []))) 0), stks)

def execPop (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some b, tbl.getD (Nat.pair v (headCode (stks.getD a []))) 0),
    stks.set a (stks.getD a []).tail)

def execLoad (b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some b, tbl.getD v 0), stks)

def execBranch (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some (if tbl.getD v 0 = 0 then b else a), v), stks)

def execGoto (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((some (tbl.getD v 0), v), stks)

def execHalt (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  ((none, v), stks)

def execInstr (instr : Instr) (v : ℕ) (stks : List (List ℕ)) : SimCfg :=
  let op := instr.1.1.1
  if op = 0 then execPush instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 1 then execPeek instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 2 then execPop instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 3 then execLoad instr.1.2 instr.2 v stks
  else if op = 4 then execBranch instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 5 then execGoto instr.2 v stks
  else execHalt v stks

def microStep (prog : List Instr) (cfg : SimCfg) : SimCfg :=
  Option.casesOn cfg.1.1 cfg fun pc =>
    Option.casesOn prog[pc]? ((none, cfg.1.2), cfg.2) fun instr =>
      execInstr instr cfg.1.2 cfg.2

def mkReplicate {α : Type*} (k : ℕ) (x : α) : List α :=
  (List.range k).map fun _ => x

lemma mkReplicate_eq {α : Type*} (k : ℕ) (x : α) : mkReplicate k x = List.replicate k x := by
  unfold mkReplicate
  rw [List.map_const', List.length_range]

def runFlat (M : FlatMachine) (n : ℕ) : Bool :=
  let prog := M.1
  let numStacks := M.2.1
  let k0 := M.2.2.1
  let k1 := M.2.2.2.1
  let initPc := M.2.2.2.2.1
  let initVar := M.2.2.2.2.2.1
  let inpFalse := M.2.2.2.2.2.2.1
  let inpTrue := M.2.2.2.2.2.2.2.1
  let outTrue := M.2.2.2.2.2.2.2.2.1
  let B := M.2.2.2.2.2.2.2.2.2
  let inputStk := mkReplicate n inpTrue ++ mkReplicate (n * n + 1) inpFalse
  let initStks := (mkReplicate numStacks ([] : List ℕ)).set k0 inputStk
  let initCfg : SimCfg := ((some initPc, initVar), initStks)
  let steps := B * (n + 2) ^ B
  let finalCfg := (microStep prog)^[steps] initCfg
  decide (finalCfg.1.1 = none ∧ finalCfg.2[k1]? = some [outTrue])

def diagBool (n : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := FlatMachine) n) false fun M => !(runFlat M n)

def diagSet : Set ℕ := {n | diagBool n = true}

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_headCode : Primrec headCode :=
  Primrec.option_casesOn Primrec.list_head? (Primrec.const 0)
    (Primrec.succ.comp Primrec.snd).to₂

lemma primrec_mkReplicate {α : Type*} [Primcodable α] : Primrec₂ (@mkReplicate α) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂

lemma primrec_setStk :
    Primrec (fun p : List (List ℕ) × (ℕ × List ℕ) => p.1.set p.2.1 p.2.2) :=
  Primrec.list_set

abbrev ExecArg := Instr × (ℕ × List (List ℕ))

set_option maxHeartbeats 800000 in
lemma primrec_execPush :
    Primrec (fun x : ExecArg => execPush x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : ExecArg => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : ExecArg => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  have hval : Primrec (fun x : ExecArg => x.1.2.getD x.2.1 0 :: x.2.2.getD x.1.1.1.2 []) :=
    Primrec.list_cons.comp
      ((Primrec.list_getD 0).comp htbl hv)
      ((Primrec.list_getD ([] : List ℕ)).comp hstks ha)
  have hset : Primrec (fun x : ExecArg =>
      x.2.2.set x.1.1.1.2 (x.1.2.getD x.2.1 0 :: x.2.2.getD x.1.1.1.2 [])) :=
    primrec_setStk.comp (Primrec.pair hstks (Primrec.pair ha hval))
  exact Primrec.pair (Primrec.pair (Primrec.option_some.comp hb) hv) hset

lemma primrec_execPeek :
    Primrec (fun x : ExecArg => execPeek x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : ExecArg => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : ExecArg => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  have hhead : Primrec (fun x : ExecArg => headCode (x.2.2.getD x.1.1.1.2 [])) :=
    primrec_headCode.comp ((Primrec.list_getD ([] : List ℕ)).comp hstks ha)
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb)
      ((Primrec.list_getD 0).comp htbl (Primrec₂.natPair.comp hv hhead)))
    hstks

set_option maxHeartbeats 800000 in
lemma primrec_execPop :
    Primrec (fun x : ExecArg => execPop x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : ExecArg => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : ExecArg => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  have hstkA : Primrec (fun x : ExecArg => x.2.2.getD x.1.1.1.2 []) :=
    (Primrec.list_getD ([] : List ℕ)).comp hstks ha
  have hset : Primrec (fun x : ExecArg =>
      x.2.2.set x.1.1.1.2 (x.2.2.getD x.1.1.1.2 []).tail) :=
    primrec_setStk.comp (Primrec.pair hstks (Primrec.pair ha (Primrec.list_tail.comp hstkA)))
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb)
      ((Primrec.list_getD 0).comp htbl (Primrec₂.natPair.comp hv (primrec_headCode.comp hstkA))))
    hset

lemma primrec_execLoad :
    Primrec (fun x : ExecArg => execLoad x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have hb : Primrec (fun x : ExecArg => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb) ((Primrec.list_getD 0).comp htbl hv))
    hstks

lemma primrec_execBranch :
    Primrec (fun x : ExecArg => execBranch x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : ExecArg => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : ExecArg => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  have htblV : Primrec (fun x : ExecArg => x.1.2.getD x.2.1 0) :=
    (Primrec.list_getD 0).comp htbl hv
  exact Primrec.pair
    (Primrec.pair
      (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htblV (Primrec.const 0)) hb ha))
      hv)
    hstks

lemma primrec_execGoto :
    Primrec (fun x : ExecArg => execGoto x.1.2 x.2.1 x.2.2) := by
  have htbl : Primrec (fun x : ExecArg => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : ExecArg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : ExecArg => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp ((Primrec.list_getD 0).comp htbl hv)) hv)
    hstks

lemma primrec_execHalt :
    Primrec (fun x : ExecArg => execHalt x.2.1 x.2.2) :=
  Primrec.pair
    (Primrec.pair (Primrec.const none) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

lemma primrec_execInstr :
    Primrec (fun x : ExecArg => execInstr x.1 x.2.1 x.2.2) := by
  have hop : Primrec (fun x : ExecArg => x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have h5 : Primrec (fun x : ExecArg =>
      if x.1.1.1.1 = 5 then execGoto x.1.2 x.2.1 x.2.2 else execHalt x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 5)) primrec_execGoto primrec_execHalt
  have h4 : Primrec (fun x : ExecArg =>
      if x.1.1.1.1 = 4 then execBranch x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then execGoto x.1.2 x.2.1 x.2.2 else execHalt x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 4)) primrec_execBranch h5
  have h3 : Primrec (fun x : ExecArg =>
      if x.1.1.1.1 = 3 then execLoad x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then execBranch x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then execGoto x.1.2 x.2.1 x.2.2 else execHalt x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 3)) primrec_execLoad h4
  have h2 : Primrec (fun x : ExecArg =>
      if x.1.1.1.1 = 2 then execPop x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 3 then execLoad x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then execBranch x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then execGoto x.1.2 x.2.1 x.2.2 else execHalt x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 2)) primrec_execPop h3
  have h1 : Primrec (fun x : ExecArg =>
      if x.1.1.1.1 = 1 then execPeek x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 2 then execPop x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 3 then execLoad x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then execBranch x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then execGoto x.1.2 x.2.1 x.2.2 else execHalt x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 1)) primrec_execPeek h2
  exact Primrec.ite (Primrec.eq.comp hop (Primrec.const 0)) primrec_execPush h1

lemma primrec_microStep : Primrec₂ microStep := by
  unfold microStep
  refine Primrec.option_casesOn
    (f := fun p : List Instr × SimCfg => p.2)
    (g := fun (p : List Instr × SimCfg) (pc : ℕ) =>
      Option.casesOn p.1[pc]? ((none, p.2.1.2), p.2.2) fun instr =>
        execInstr instr p.2.1.2 p.2.2)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    Primrec.snd ?_
  refine (Primrec.option_casesOn
    (o := fun q : (List Instr × SimCfg) × ℕ => q.1.1[q.2]?)
    (f := fun q : (List Instr × SimCfg) × ℕ => ((none, q.1.2.1.2), q.1.2.2))
    (g := fun (q : (List Instr × SimCfg) × ℕ) (instr : Instr) =>
      execInstr instr q.1.2.1.2 q.1.2.2)
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.pair
      (Primrec.pair (Primrec.const none)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    ?_).to₂
  exact (primrec_execInstr.comp (Primrec.pair Primrec.snd
    (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))).to₂

set_option maxHeartbeats 800000 in
lemma primrec_runFlat : Primrec₂ runFlat := by
  have hprog : Primrec (fun p : FlatMachine × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun p : FlatMachine × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hnum : Primrec (fun p : FlatMachine × ℕ => p.1.2.1) := Primrec.fst.comp hp
  have hk0 : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hp)
  have hk1 : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hinitPc : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have hinitVar : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hinpF : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp hp)))))
  have hinpT : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))))
  have houtT : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))))
  have hB : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))))
  have hn : Primrec (fun p : FlatMachine × ℕ => p.2) := Primrec.snd
  have hinputStk : Primrec (fun p : FlatMachine × ℕ =>
      mkReplicate p.2 p.1.2.2.2.2.2.2.2.1 ++ mkReplicate (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1) :=
    Primrec.list_append.comp
      (primrec_mkReplicate.comp hn hinpT)
      (primrec_mkReplicate.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hn hn) (Primrec.const 1)) hinpF)
  have hinitCfg : Primrec (fun p : FlatMachine × ℕ =>
      ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
        (mkReplicate p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
          (mkReplicate p.2 p.1.2.2.2.2.2.2.2.1 ++
            mkReplicate (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))) :=
    Primrec.pair
      (Primrec.pair (Primrec.option_some.comp hinitPc) hinitVar)
      (primrec_setStk.comp
        (Primrec.pair (primrec_mkReplicate.comp hnum (Primrec.const ([] : List ℕ)))
          (Primrec.pair hk0 hinputStk)))
  have hsteps : Primrec (fun p : FlatMachine × ℕ =>
      p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2) :=
    Primrec.nat_mul.comp hB
      (primrec_nat_pow.comp (Primrec.nat_add.comp hn (Primrec.const 2)) hB)
  have hfinal : Primrec (fun p : FlatMachine × ℕ =>
      (microStep p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (mkReplicate p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (mkReplicate p.2 p.1.2.2.2.2.2.2.2.1 ++
              mkReplicate (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))) :=
    Primrec.nat_iterate hsteps hinitCfg
      (primrec_microStep.comp (hprog.comp Primrec.fst) Primrec.snd).to₂
  have hp1 : PrimrecPred (fun p : FlatMachine × ℕ =>
      ((microStep p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (mkReplicate p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (mkReplicate p.2 p.1.2.2.2.2.2.2.2.1 ++
              mkReplicate (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))).1.1 = none) :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hfinal)) (Primrec.const none)
  have hp2 : PrimrecPred (fun p : FlatMachine × ℕ =>
      ((microStep p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (mkReplicate p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (mkReplicate p.2 p.1.2.2.2.2.2.2.2.1 ++
              mkReplicate (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))).2[p.1.2.2.2.1]? =
        some [p.1.2.2.2.2.2.2.2.2.1]) :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp hfinal) hk1)
      (Primrec.option_some.comp (Primrec.list_cons.comp houtT (Primrec.const [])))
  exact (hp1.and hp2).decide

lemma primrec_diagBool : Primrec diagBool :=
  Primrec.option_casesOn Primrec.decode (Primrec.const false)
    (Primrec.not.comp (primrec_runFlat.comp Primrec.snd Primrec.fst)).to₂

lemma diagSet_computable : ComputablePred (· ∈ diagSet) := by
  have h : PrimrecPred (fun n => diagBool n = true) :=
    Primrec.eq.comp primrec_diagBool (Primrec.const true)
  exact h.computablePred

/-! ### Section 3: Compiling any polytime TM2 to a FlatMachine -/

noncomputable section Compile

def stmtSize {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtSize q
  | .peek _ _ q => 1 + stmtSize q
  | .pop _ _ q => 1 + stmtSize q
  | .load _ q => 1 + stmtSize q
  | .branch _ q₁ q₂ => 1 + stmtSize q₁ + stmtSize q₂
  | .goto _ => 1
  | .halt => 1

def stmtPushes {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    [Fintype σ] (k : K) : Turing.TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push k' f q =>
      letI := Classical.decEq (Γ k)
      (if hk : k' = k then Finset.univ.image (fun v => hk ▸ f v) else ∅) ∪ stmtPushes k q
  | .peek _ _ q => stmtPushes k q
  | .pop _ _ q => stmtPushes k q
  | .load _ q => stmtPushes k q
  | .branch _ q₁ q₂ =>
      letI := Classical.decEq (Γ k)
      stmtPushes k q₁ ∪ stmtPushes k q₂
  | .goto _ => ∅
  | .halt => ∅

def eK (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.K ≃ Fin (@Fintype.card h.tm.K h.tm.kFin) :=
  @Fintype.equivFin h.tm.K h.tm.kFin

def eΛ (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.Λ ≃ Fin (@Fintype.card h.tm.Λ h.tm.ΛFin) :=
  @Fintype.equivFin h.tm.Λ h.tm.ΛFin

def eσ (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.σ ≃ Fin (@Fintype.card h.tm.σ h.tm.σFin) :=
  @Fintype.equivFin h.tm.σ h.tm.σFin

def symSet (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) :
    Finset (h.tm.Γ k) :=
  letI := h.tm.kDecidableEq
  letI := h.tm.ΛFin
  letI := h.tm.σFin
  letI := Classical.decEq (h.tm.Γ k)
  (if hk0 : h.tm.k₀ = k then
    {hk0 ▸ h.inputAlphabet.invFun false, hk0 ▸ h.inputAlphabet.invFun true}
   else ∅) ∪
  (if hk1 : h.tm.k₁ = k then
    {hk1 ▸ h.outputAlphabet.invFun false, hk1 ▸ h.outputAlphabet.invFun true}
   else ∅) ∪
  Finset.univ.biUnion (fun l : h.tm.Λ => stmtPushes k (h.tm.m l))

lemma mem_symSet_input (h : Turing.TM2ComputableAux Bool Bool) (b : Bool) :
    h.inputAlphabet.invFun b ∈ symSet h h.tm.k₀ := by
  classical
  unfold symSet
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  rw [dif_pos rfl]
  cases b <;> simp

lemma mem_symSet_output (h : Turing.TM2ComputableAux Bool Bool) (b : Bool) :
    h.outputAlphabet.invFun b ∈ symSet h h.tm.k₁ := by
  classical
  unfold symSet
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  rw [dif_pos rfl]
  cases b <;> simp

lemma stmtPushes_subset_symSet (h : Turing.TM2ComputableAux Bool Bool)
    (l : h.tm.Λ) (k : h.tm.K) :
    @stmtPushes h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin k (h.tm.m l) ⊆
      symSet h k := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.ΛFin
  let _ := h.tm.σFin
  intro x hx
  unfold symSet
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩

lemma mem_symSet_of_push (h : Turing.TM2ComputableAux Bool Bool)
    {k' : h.tm.K} {f : h.tm.σ → h.tm.Γ k'} {q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ}
    (hsub : ∀ k, @stmtPushes h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin
      k (.push k' f q) ⊆ symSet h k)
    (v : h.tm.σ) : f v ∈ symSet h k' := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.σFin
  apply hsub k'
  unfold stmtPushes
  refine Finset.mem_union_left _ ?_
  rw [dif_pos rfl]
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

def eSym (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) :
    {x : h.tm.Γ k // x ∈ symSet h k} ≃ Fin (symSet h k).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (symSet h k))

def encSym (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) (x : h.tm.Γ k) : ℕ :=
  letI := Classical.dec (x ∈ symSet h k)
  if hx : x ∈ symSet h k then (eSym h k ⟨x, hx⟩).val else 0

def decOpt (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) : ℕ → Option (h.tm.Γ k)
  | 0 => none
  | m + 1 => if hm : m < (symSet h k).card then some ((eSym h k).symm ⟨m, hm⟩).val else none

lemma encSym_lt (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K} {x : h.tm.Γ k}
    (hx : x ∈ symSet h k) : encSym h k x < (symSet h k).card := by
  unfold encSym
  rw [dif_pos hx]
  exact (eSym h k ⟨x, hx⟩).isLt

lemma encSym_inj (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K} {x y : h.tm.Γ k}
    (hx : x ∈ symSet h k) (hy : y ∈ symSet h k) (heq : encSym h k x = encSym h k y) :
    x = y := by
  unfold encSym at heq
  rw [dif_pos hx, dif_pos hy] at heq
  have hfin : eSym h k ⟨x, hx⟩ = eSym h k ⟨y, hy⟩ := Fin.ext heq
  have hsub : (⟨x, hx⟩ : {z // z ∈ symSet h k}) = ⟨y, hy⟩ := (eSym h k).injective hfin
  exact congrArg Subtype.val hsub

lemma decOpt_headCode (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K}
    {s : List (h.tm.Γ k)} (hs : ∀ x ∈ s, x ∈ symSet h k) :
    decOpt h k (headCode (s.map (encSym h k))) = s.head? := by
  cases s with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ symSet h k := hs x List.mem_cons_self
    simp only [List.map_cons, headCode, List.head?_cons, decOpt]
    have hlt : encSym h k x < (symSet h k).card := encSym_lt h hx
    rw [dif_pos hlt]
    congr 1
    have hval : encSym h k x = (eSym h k ⟨x, hx⟩).val := by
      unfold encSym; rw [dif_pos hx]
    have hfin : (⟨encSym h k x, hlt⟩ : Fin (symSet h k).card) = eSym h k ⟨x, hx⟩ :=
      Fin.ext hval
    rw [hfin, Equiv.symm_apply_apply]

lemma headCode_lt (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K}
    {s : List (h.tm.Γ k)} (hs : ∀ x ∈ s, x ∈ symSet h k) :
    headCode (s.map (encSym h k)) < (symSet h k).card + 1 := by
  cases s with
  | nil => simp [headCode]
  | cons x xs =>
    have hx : x ∈ symSet h k := hs x List.mem_cons_self
    simp only [List.map_cons, headCode, List.head?_cons]
    exact Nat.succ_lt_succ (encSym_lt h hx)

def ValidStks (h : Turing.TM2ComputableAux Bool Bool) (S : ∀ k : h.tm.K, List (h.tm.Γ k)) : Prop :=
  ∀ k x, x ∈ S k → x ∈ symSet h k

def encStks (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) : List (List ℕ) :=
  List.ofFn fun i : Fin (@Fintype.card h.tm.K h.tm.kFin) =>
    (S ((eK h).symm i)).map (encSym h ((eK h).symm i))

lemma encStks_getElem? (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) :
    (encStks h S)[(eK h k).val]? = some ((S k).map (encSym h k)) := by
  unfold encStks
  rw [List.getElem?_ofFn]
  simp only [(eK h k).isLt, ↓reduceDIte, Fin.eta]
  have hkk : (eK h).symm (eK h k) = k := Equiv.symm_apply_apply _ _
  revert hkk
  generalize (eK h).symm (eK h k) = k'
  rintro rfl
  rfl

lemma encStks_getD (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) :
    (encStks h S).getD (eK h k).val [] = (S k).map (encSym h k) := by
  rw [List.getD_eq_getElem?_getD, encStks_getElem?]
  rfl

lemma encStks_update (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) (l : List (h.tm.Γ k)) :
    encStks h (@Function.update _ _ h.tm.kDecidableEq S k l) =
      (encStks h S).set (eK h k).val (l.map (encSym h k)) := by
  let _ := h.tm.kDecidableEq
  apply List.ext_getElem
  · simp [encStks]
  · intro i hi1 hi2
    simp only [encStks, List.length_ofFn] at hi1
    simp only [encStks, List.getElem_ofFn, List.getElem_set]
    by_cases heq : (eK h k).val = i
    · have hk : (eK h).symm ⟨i, hi1⟩ = k := by
        have hfin : (⟨i, hi1⟩ : Fin (@Fintype.card h.tm.K h.tm.kFin)) = eK h k := Fin.ext heq.symm
        rw [hfin, Equiv.symm_apply_apply]
      rw [if_pos heq]
      revert hk
      generalize (eK h).symm ⟨i, hi1⟩ = k'
      rintro rfl
      simp [Function.update_self]
    · have hk : (eK h).symm ⟨i, hi1⟩ ≠ k := by
        intro hEq
        apply heq
        have := congrArg (fun x => (eK h x).val) hEq
        simp at this
        exact this.symm
      rw [if_neg heq, Function.update_of_ne hk]

def mkVarTbl (h : Turing.TM2ComputableAux Bool Bool) (g : h.tm.σ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (@Fintype.card h.tm.σ h.tm.σFin) => g ((eσ h).symm i)

lemma mkVarTbl_getD (h : Turing.TM2ComputableAux Bool Bool) (g : h.tm.σ → ℕ) (v : h.tm.σ) :
    (mkVarTbl h g).getD (eσ h v).val 0 = g v := by
  rw [List.getD_eq_getElem?_getD, mkVarTbl, List.getElem?_ofFn]
  simp only [(eσ h v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, Option.getD_some]

def pairBound (s g : ℕ) : ℕ := (max s (g + 1)) ^ 2

lemma nat_pair_lt_pairBound {s g a b : ℕ} (ha : a < s) (hb : b < g + 1) :
    Nat.pair a b < pairBound s g := by
  unfold Nat.pair pairBound
  set m := max s (g + 1)
  have ham : a + 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le ha (le_max_left _ _))
  have hbm : b + 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le hb (le_max_right _ _))
  split_ifs with h
  · nlinarith
  · nlinarith

def mkPeekTbl (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K)
    (f : h.tm.σ → Option (h.tm.Γ k) → h.tm.σ) : List ℕ :=
  let s := @Fintype.card h.tm.σ h.tm.σFin
  let g := (symSet h k).card
  List.ofFn fun i : Fin (pairBound s g) =>
    let p := Nat.unpair i.val
    if hv : p.1 < s then (eσ h (f ((eσ h).symm ⟨p.1, hv⟩) (decOpt h k p.2))).val else 0

lemma mkPeekTbl_getD (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K)
    (f : h.tm.σ → Option (h.tm.Γ k) → h.tm.σ) (v : h.tm.σ) {c : ℕ}
    (hc : c < (symSet h k).card + 1) :
    (mkPeekTbl h k f).getD (Nat.pair (eσ h v).val c) 0 =
      (eσ h (f v (decOpt h k c))).val := by
  rw [List.getD_eq_getElem?_getD, mkPeekTbl, List.getElem?_ofFn]
  have hlt : Nat.pair (eσ h v).val c < pairBound (@Fintype.card h.tm.σ h.tm.σFin) (symSet h k).card :=
    nat_pair_lt_pairBound (eσ h v).isLt hc
  rw [dif_pos hlt]
  simp only [Nat.unpair_pair, (eσ h v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
    Option.getD_some]

def labelOffset (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) : ℕ :=
  (Finset.range m).sum fun j =>
    if hj : j < @Fintype.card h.tm.Λ h.tm.ΛFin then
      stmtSize (h.tm.m ((eΛ h).symm ⟨j, hj⟩))
    else 0

def labelPc (h : Turing.TM2ComputableAux Bool Bool) (l : h.tm.Λ) : ℕ :=
  labelOffset h (eΛ h l).val

def encCfg (h : Turing.TM2ComputableAux Bool Bool) (c : h.tm.Cfg) : SimCfg :=
  ((c.l.map (labelPc h), (eσ h c.var).val), encStks h c.stk)

def compileStmt (h : Turing.TM2ComputableAux Bool Bool) (base : ℕ) :
    Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ → List Instr
  | .push k f q =>
      (((0, (eK h k).val), base + 1), mkVarTbl h (fun v => encSym h k (f v))) ::
        compileStmt h (base + 1) q
  | .peek k f q =>
      (((1, (eK h k).val), base + 1), mkPeekTbl h k f) ::
        compileStmt h (base + 1) q
  | .pop k f q =>
      (((2, (eK h k).val), base + 1), mkPeekTbl h k f) ::
        compileStmt h (base + 1) q
  | .load f q =>
      (((3, 0), base + 1), mkVarTbl h (fun v => (eσ h (f v)).val)) ::
        compileStmt h (base + 1) q
  | .branch f q₁ q₂ =>
      (((4, base + 1), base + 1 + stmtSize q₁),
        mkVarTbl h (fun v => if f v then 1 else 0)) ::
        (compileStmt h (base + 1) q₁ ++ compileStmt h (base + 1 + stmtSize q₁) q₂)
  | .goto f =>
      [(((5, 0), 0), mkVarTbl h (fun v => labelPc h (f v)))]
  | .halt =>
      [(((6, 0), 0), [])]

lemma compileStmt_length (h : Turing.TM2ComputableAux Bool Bool) (base : ℕ)
    (q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ) :
    (compileStmt h base q).length = stmtSize q := by
  induction q generalizing base with
  | push _ _ _ ih => simp [compileStmt, stmtSize, ih]; omega
  | peek _ _ _ ih => simp [compileStmt, stmtSize, ih]; omega
  | pop _ _ _ ih => simp [compileStmt, stmtSize, ih]; omega
  | load _ _ ih => simp [compileStmt, stmtSize, ih]; omega
  | branch _ _ _ ih1 ih2 => simp [compileStmt, stmtSize, ih1, ih2]; omega
  | goto _ => rfl
  | halt => rfl

def compileProgPrefix (h : Turing.TM2ComputableAux Bool Bool) : ℕ → List Instr
  | 0 => []
  | m + 1 =>
      compileProgPrefix h m ++
        if hm : m < @Fintype.card h.tm.Λ h.tm.ΛFin then
          compileStmt h (labelOffset h m) (h.tm.m ((eΛ h).symm ⟨m, hm⟩))
        else []

def compileProg (h : Turing.TM2ComputableAux Bool Bool) : List Instr :=
  compileProgPrefix h (@Fintype.card h.tm.Λ h.tm.ΛFin)

lemma compileProgPrefix_length (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) :
    (compileProgPrefix h m).length = labelOffset h m := by
  induction m with
  | zero => simp [compileProgPrefix, labelOffset]
  | succ m ih =>
    simp only [compileProgPrefix, List.length_append, ih, labelOffset, Finset.sum_range_succ]
    split_ifs with hm
    · rw [compileStmt_length]
    · simp

def HasSlice (prog : List Instr) (base : ℕ) (slice : List Instr) : Prop :=
  ∀ j < slice.length, prog[base + j]? = slice[j]?

lemma hasSlice_head {prog : List Instr} {base : ℕ} {x : Instr} {xs : List Instr}
    (hs : HasSlice prog base (x :: xs)) : prog[base]? = some x := by
  have := hs 0 (by simp)
  simpa using this

lemma hasSlice_tail {prog : List Instr} {base : ℕ} {x : Instr} {xs : List Instr}
    (hs : HasSlice prog base (x :: xs)) : HasSlice prog (base + 1) xs := by
  intro j hj
  have := hs (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

lemma hasSlice_append_left {prog : List Instr} {base : ℕ} {xs ys : List Instr}
    (hs : HasSlice prog base (xs ++ ys)) : HasSlice prog base xs := by
  intro j hj
  have := hs j (by simp; omega)
  rwa [List.getElem?_append_left hj] at this

lemma hasSlice_append_right {prog : List Instr} {base : ℕ} {xs ys : List Instr}
    (hs : HasSlice prog base (xs ++ ys)) : HasSlice prog (base + xs.length) ys := by
  intro j hj
  have := hs (xs.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this

lemma hasSlice_extend {p1 p2 : List Instr} {base : ℕ} {slice : List Instr}
    (hb : base + slice.length ≤ p1.length) (hs : HasSlice p1 base slice) :
    HasSlice (p1 ++ p2) base slice := by
  intro j hj
  rw [List.getElem?_append_left (by omega)]
  exact hs j hj

lemma compileProgPrefix_hasSlice (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) :
    ∀ k < m, ∀ (hk : k < @Fintype.card h.tm.Λ h.tm.ΛFin),
      HasSlice (compileProgPrefix h m) (labelOffset h k)
        (compileStmt h (labelOffset h k) (h.tm.m ((eΛ h).symm ⟨k, hk⟩))) ∧
      labelOffset h k + stmtSize (h.tm.m ((eΛ h).symm ⟨k, hk⟩)) ≤ (compileProgPrefix h m).length := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hkm hk
    by_cases hkeq : k = m
    · subst hkeq
      constructor
      · intro j hj
        unfold compileProgPrefix
        rw [dif_pos hk]
        rw [← compileProgPrefix_length h k]
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · rw [compileProgPrefix_length]
        unfold labelOffset
        rw [Finset.sum_range_succ, dif_pos hk]
    · have hklt : k < m := by omega
      obtain ⟨hslice, hle⟩ := ih k hklt hk
      constructor
      · unfold compileProgPrefix
        apply hasSlice_extend
        · rw [compileStmt_length]; exact hle
        · exact hslice
      · refine hle.trans ?_
        simp [compileProgPrefix]

lemma compileProg_hasSlice (h : Turing.TM2ComputableAux Bool Bool) (l : h.tm.Λ) :
    HasSlice (compileProg h) (labelPc h l) (compileStmt h (labelPc h l) (h.tm.m l)) := by
  have hlt := (eΛ h l).isLt
  have ⟨hs, _⟩ := compileProgPrefix_hasSlice h (@Fintype.card h.tm.Λ h.tm.ΛFin) (eΛ h l).val hlt hlt
  simpa [compileProg, labelPc] using hs

lemma sim_stepAux (h : Turing.TM2ComputableAux Bool Bool)
    (q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ) :
    ∀ (base : ℕ) (v : h.tm.σ) (S : ∀ k : h.tm.K, List (h.tm.Γ k)),
      HasSlice (compileProg h) base (compileStmt h base q) →
      (∀ k, @stmtPushes h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin k q ⊆ symSet h k) →
      ValidStks h S →
      ValidStks h (@Turing.TM2.stepAux _ _ _ _ h.tm.kDecidableEq q v S).stk ∧
      ∃ t ≤ stmtSize q,
        (microStep (compileProg h))^[t] ((some base, (eσ h v).val), encStks h S) =
          encCfg h (@Turing.TM2.stepAux _ _ _ _ h.tm.kDecidableEq q v S) := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.σFin
  induction q with
  | push k f q ih =>
    intro base v S hslice hpush hval
    have hfv : f v ∈ symSet h k := mem_symSet_of_push h hpush v
    have hpush' : ∀ k', stmtPushes k' q ⊆ symSet h k' := by
      intro k' x hx
      apply hpush k'
      exact Finset.mem_union_right _ hx
    have hval' : ValidStks h (Function.update S k (f v :: S k)) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hfv
        · exact hval k' x hx'
      · rw [Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hhead : (compileProg h)[base]? =
        some (((0, (eK h k).val), base + 1), mkVarTbl h (fun w => encSym h k (f w))) :=
      hasSlice_head hslice
    have htail : HasSlice (compileProg h) (base + 1) (compileStmt h (base + 1) q) :=
      hasSlice_tail hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) v (Function.update S k (f v :: S k)) htail hpush' hval'
    refine ⟨hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
        ((some (base + 1), (eσ h v).val), encStks h (Function.update S k (f v :: S k))) := by
      simp only [microStep, hhead, execInstr, execPush, mkVarTbl_getD, encStks_getD, ↓reduceIte]
      rw [encStks_update, List.map_cons]
    rw [hstep]
    exact hrun
  | peek k f q ih =>
    intro base v S hslice hpush hval
    have hhead : (compileProg h)[base]? =
        some (((1, (eK h k).val), base + 1), mkPeekTbl h k f) :=
      hasSlice_head hslice
    have htail : HasSlice (compileProg h) (base + 1) (compileStmt h (base + 1) q) :=
      hasSlice_tail hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) (f v (S k).head?) S htail hpush hval
    refine ⟨hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
        ((some (base + 1), (eσ h (f v (S k).head?)).val), encStks h S) := by
      simp only [microStep, hhead, execInstr, execPeek, encStks_getD,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [mkPeekTbl_getD h k f v (headCode_lt h (hval k)), decOpt_headCode h (hval k)]
    rw [hstep]
    exact hrun
  | pop k f q ih =>
    intro base v S hslice hpush hval
    have hval' : ValidStks h (Function.update S k (S k).tail) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self] at hx
        exact hval k' x (List.mem_of_mem_tail hx)
      · rw [Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hhead : (compileProg h)[base]? =
        some (((2, (eK h k).val), base + 1), mkPeekTbl h k f) :=
      hasSlice_head hslice
    have htail : HasSlice (compileProg h) (base + 1) (compileStmt h (base + 1) q) :=
      hasSlice_tail hslice
    obtain ⟨hval_out, t, ht, hrun⟩ :=
      ih (base + 1) (f v (S k).head?) (Function.update S k (S k).tail) htail hpush hval'
    refine ⟨hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
        ((some (base + 1), (eσ h (f v (S k).head?)).val),
          encStks h (Function.update S k (S k).tail)) := by
      simp only [microStep, hhead, execInstr, execPop, encStks_getD,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [mkPeekTbl_getD h k f v (headCode_lt h (hval k)), decOpt_headCode h (hval k),
        encStks_update, List.map_tail]
    rw [hstep]
    exact hrun
  | load f q ih =>
    intro base v S hslice hpush hval
    have hhead : (compileProg h)[base]? =
        some (((3, 0), base + 1), mkVarTbl h (fun w => (eσ h (f w)).val)) :=
      hasSlice_head hslice
    have htail : HasSlice (compileProg h) (base + 1) (compileStmt h (base + 1) q) :=
      hasSlice_tail hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) (f v) S htail hpush hval
    refine ⟨hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
        ((some (base + 1), (eσ h (f v)).val), encStks h S) := by
      simp only [microStep, hhead, execInstr, execLoad, mkVarTbl_getD,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte]
    rw [hstep]
    exact hrun
  | branch f q₁ q₂ ih1 ih2 =>
    intro base v S hslice hpush hval
    have hpush1 : ∀ k, stmtPushes k q₁ ⊆ symSet h k := fun k x hx =>
      hpush k (Finset.mem_union_left _ hx)
    have hpush2 : ∀ k, stmtPushes k q₂ ⊆ symSet h k := fun k x hx =>
      hpush k (Finset.mem_union_right _ hx)
    have hhead : (compileProg h)[base]? =
        some (((4, base + 1), base + 1 + stmtSize q₁),
          mkVarTbl h (fun w => if f w then 1 else 0)) :=
      hasSlice_head hslice
    have htail := hasSlice_tail hslice
    have hsl1 : HasSlice (compileProg h) (base + 1) (compileStmt h (base + 1) q₁) :=
      hasSlice_append_left htail
    have hsl2 : HasSlice (compileProg h) (base + 1 + stmtSize q₁)
        (compileStmt h (base + 1 + stmtSize q₁) q₂) := by
      simpa [compileStmt_length] using hasSlice_append_right htail
    cases hfv : f v
    · obtain ⟨hval_out, t, ht, hrun⟩ := ih2 (base + 1 + stmtSize q₁) v S hsl2 hpush2 hval
      refine ⟨by simpa [Turing.TM2.stepAux, hfv] using hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
          ((some (base + 1 + stmtSize q₁), (eσ h v).val), encStks h S) := by
        simp only [microStep, hhead, execInstr, execBranch, mkVarTbl_getD, hfv,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
          Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      simpa [Turing.TM2.stepAux, hfv] using hrun
    · obtain ⟨hval_out, t, ht, hrun⟩ := ih1 (base + 1) v S hsl1 hpush1 hval
      refine ⟨by simpa [Turing.TM2.stepAux, hfv] using hval_out, t + 1, by simp [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : microStep (compileProg h) ((some base, (eσ h v).val), encStks h S) =
          ((some (base + 1), (eσ h v).val), encStks h S) := by
        simp only [microStep, hhead, execInstr, execBranch, mkVarTbl_getD, hfv,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [hstep]
      simpa [Turing.TM2.stepAux, hfv] using hrun
  | goto f =>
    intro base v S hslice _ hval
    have hhead : (compileProg h)[base]? =
        some (((5, 0), 0), mkVarTbl h (fun w => labelPc h (f w))) :=
      hasSlice_head hslice
    refine ⟨hval, 1, by simp [stmtSize], ?_⟩
    simp only [microStep, hhead, execInstr, execGoto, mkVarTbl_getD, encCfg, Turing.TM2.stepAux,
      Function.iterate_one, Option.map_some,
      show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
  | halt =>
    intro base v S hslice _ hval
    have hhead : (compileProg h)[base]? = some (((6, 0), 0), []) := hasSlice_head hslice
    refine ⟨hval, 1, by simp [stmtSize], ?_⟩
    simp [microStep, hhead, execInstr, execHalt, encCfg, Turing.TM2.stepAux]

def maxStmtSize (h : Turing.TM2ComputableAux Bool Bool) : ℕ :=
  letI := h.tm.ΛFin
  Finset.univ.sup fun l : h.tm.Λ => stmtSize (h.tm.m l)

lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (k : ℕ) :
    (flip bind f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma sim_steps (h : Turing.TM2ComputableAux Bool Bool) (steps : ℕ) :
    ∀ (c0 c1 : h.tm.Cfg),
      ValidStks h c0.stk →
      (flip bind h.tm.step)^[steps] (some c0) = some c1 →
      ValidStks h c1.stk ∧
      ∃ t ≤ maxStmtSize h * steps,
        (microStep (compileProg h))^[t] (encCfg h c0) = encCfg h c1 := by
  induction steps with
  | zero =>
    intro c0 c1 hval heq
    have hc : c0 = c1 := Option.some.inj heq
    subst hc
    exact ⟨hval, 0, by simp, rfl⟩
  | succ k ih =>
    intro c0 c1 hval heq
    rw [Function.iterate_succ_apply] at heq
    have hstep_some : ∃ c', h.tm.step c0 = some c' := by
      cases hs : h.tm.step c0 with
      | none =>
        change (flip bind h.tm.step)^[k] (h.tm.step c0) = some c1 at heq
        rw [hs, iterate_flip_bind_none] at heq
        cases heq
      | some c' => exact ⟨c', rfl⟩
    obtain ⟨c', hc'⟩ := hstep_some
    change (flip bind h.tm.step)^[k] (h.tm.step c0) = some c1 at heq
    rw [hc'] at heq
    rcases c0 with ⟨lopt, v, S⟩
    cases lopt with
    | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hc'
    | some l =>
      simp only [Turing.FinTM2.step, Turing.TM2.step] at hc'
      have hc'_eq : Turing.TM2.stepAux (h.tm.m l) v S = c' := Option.some.inj hc'
      have h1 := sim_stepAux h (h.tm.m l) (labelPc h l) v S
        (compileProg_hasSlice h l)
        (fun k' => stmtPushes_subset_symSet h l k')
        hval
      rw [hc'_eq] at h1
      obtain ⟨hval', t1, ht1, hrun1⟩ := h1
      obtain ⟨hval1, t2, ht2, hrun2⟩ := ih c' c1 hval' heq
      have hsize : stmtSize (h.tm.m l) ≤ maxStmtSize h := by
        let _ := h.tm.ΛFin
        exact Finset.le_sup (f := fun l : h.tm.Λ => stmtSize (h.tm.m l)) (Finset.mem_univ l)
      refine ⟨hval1, t2 + t1, ?_, ?_⟩
      · calc t2 + t1
            ≤ maxStmtSize h * k + maxStmtSize h := Nat.add_le_add ht2 (ht1.trans hsize)
          _ = maxStmtSize h * (k + 1) := by ring
      · rw [Function.iterate_add_apply]
        change (microStep (compileProg h))^[t2]
          ((microStep (compileProg h))^[t1] ((some (labelPc h l), (eσ h v).val), encStks h S)) =
          encCfg h c1
        rw [hrun1, hrun2]

lemma microStep_halted (prog : List Instr) (v : ℕ) (stks : List (List ℕ)) (d : ℕ) :
    (microStep prog)^[d] ((none, v), stks) = ((none, v), stks) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    simpa [microStep] using ih

lemma poly_bound (D : ℕ) (p : Polynomial ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, D * p.eval (n * n + n + 1) ≤ B * (n + 2) ^ B := by
  let S := p.sum fun _ a => a
  let d := p.natDegree
  refine ⟨max (D * S) (2 * d), fun n => ?_⟩
  set B := max (D * S) (2 * d)
  set x := n * n + n + 1
  have hx1 : 1 ≤ x := by omega
  have hxn : x ≤ (n + 2) ^ 2 := by dsimp [x]; nlinarith
  have heval : p.eval x ≤ S * x ^ d := by
    rw [Polynomial.eval_eq_sum]
    calc p.sum (fun e a => a * x ^ e)
        ≤ p.sum (fun _ a => a * x ^ d) := by
          apply Finset.sum_le_sum
          intro e he
          have hed : e ≤ d := Polynomial.le_natDegree_of_mem_supp e he
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 hed)
      _ = S * x ^ d := by
          simp only [S, Polynomial.sum, ← Finset.sum_mul]
  have hpow1 : x ^ d ≤ (n + 2) ^ (2 * d) := by
    calc x ^ d ≤ ((n + 2) ^ 2) ^ d := Nat.pow_le_pow_left hxn d
      _ = (n + 2) ^ (2 * d) := by rw [← pow_mul]
  have hpow2 : (n + 2) ^ (2 * d) ≤ (n + 2) ^ B :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hDS : D * S ≤ B := le_max_left _ _
  calc D * p.eval x
      ≤ D * (S * x ^ d) := Nat.mul_le_mul_left D heval
    _ = (D * S) * x ^ d := by ring
    _ ≤ B * (n + 2) ^ B := Nat.mul_le_mul hDS (hpow1.trans hpow2)

lemma encStks_initList (h : Turing.TM2ComputableAux Bool Bool) (l : List (h.tm.Γ h.tm.k₀)) :
    encStks h (Turing.initList h.tm l).stk =
      (List.replicate (@Fintype.card h.tm.K h.tm.kFin) []).set (eK h h.tm.k₀).val
        (l.map (encSym h h.tm.k₀)) := by
  apply List.ext_getElem
  · simp [encStks]
  · intro i hi1 hi2
    simp only [encStks, List.length_ofFn] at hi1
    simp only [encStks, List.getElem_ofFn, List.getElem_set, List.getElem_replicate]
    by_cases heq : (eK h h.tm.k₀).val = i
    · have hk : (eK h).symm ⟨i, hi1⟩ = h.tm.k₀ := by
        have hfin : (⟨i, hi1⟩ : Fin (@Fintype.card h.tm.K h.tm.kFin)) = eK h h.tm.k₀ :=
          Fin.ext heq.symm
        rw [hfin, Equiv.symm_apply_apply]
      rw [if_pos heq]
      revert hk
      generalize (eK h).symm ⟨i, hi1⟩ = k'
      rintro rfl
      simp [Turing.initList]
    · have hk : (eK h).symm ⟨i, hi1⟩ ≠ h.tm.k₀ := by
        intro hEq
        apply heq
        have := congrArg (fun x => (eK h x).val) hEq
        simp at this
        exact this.symm
      rw [if_neg heq]
      simp [Turing.initList, hk]

lemma validStks_initList (h : Turing.TM2ComputableAux Bool Bool) (bs : List Bool) :
    ValidStks h (Turing.initList h.tm (bs.map h.inputAlphabet.invFun)).stk := by
  intro k x hx
  unfold Turing.initList at hx
  dsimp only at hx
  split_ifs at hx with hk
  · subst hk
    change x ∈ bs.map h.inputAlphabet.invFun at hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact mem_symSet_input h b
  · cases hx

lemma compile_polytime {f : Graph → Bool}
    (h : Turing.TM2ComputableInPolyTime Graph.encode (fun b : Bool => [b]) f) :
    ∃ M : FlatMachine, ∀ n : ℕ, runFlat M n = f (edgeless n) := by
  let hA := h.toTM2ComputableAux
  obtain ⟨B, hB⟩ := poly_bound (maxStmtSize hA) h.time
  let inpF := encSym hA hA.tm.k₀ (hA.inputAlphabet.invFun false)
  let inpT := encSym hA hA.tm.k₀ (hA.inputAlphabet.invFun true)
  let outT := encSym hA hA.tm.k₁ (hA.outputAlphabet.invFun true)
  let M : FlatMachine :=
    (compileProg hA,
      (@Fintype.card hA.tm.K hA.tm.kFin,
       (eK hA hA.tm.k₀).val,
       (eK hA hA.tm.k₁).val,
       labelPc hA hA.tm.main,
       (eσ hA hA.tm.initialState).val,
       inpF, inpT, outT, B))
  refine ⟨M, fun n => ?_⟩
  have hout := h.outputsFun (edgeless n)
  have hlen : (Graph.encode (edgeless n)).length = n * n + n + 1 := edgeless_encode_length n
  have hsteps_le : hout.steps ≤ h.time.eval (n * n + n + 1) := by
    rw [← hlen]; exact hout.steps_le_m
  have hsim := sim_steps hA hout.steps
    (Turing.initList hA.tm (List.map hA.inputAlphabet.invFun (Graph.encode (edgeless n))))
    (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))
    (validStks_initList hA (Graph.encode (edgeless n)))
    hout.evals_in_steps
  obtain ⟨_, t, ht_le, hrun_t⟩ := hsim
  have ht_le_T : t ≤ B * (n + 2) ^ B := by
    calc t ≤ maxStmtSize hA * hout.steps := ht_le
      _ ≤ maxStmtSize hA * h.time.eval (n * n + n + 1) := Nat.mul_le_mul_left _ hsteps_le
      _ ≤ B * (n + 2) ^ B := hB n
  have hinit_eq :
      encCfg hA (Turing.initList hA.tm
        (List.map hA.inputAlphabet.invFun (Graph.encode (edgeless n)))) =
      ((some (labelPc hA hA.tm.main), (eσ hA hA.tm.initialState).val),
        (mkReplicate (@Fintype.card hA.tm.K hA.tm.kFin) ([] : List ℕ)).set
          (eK hA hA.tm.k₀).val
          (mkReplicate n inpT ++ mkReplicate (n * n + 1) inpF)) := by
    unfold encCfg
    refine Prod.ext rfl ?_
    rw [encStks_initList, mkReplicate_eq, mkReplicate_eq, mkReplicate_eq]
    congr 1
    rw [edgeless_encode, List.map_append, List.map_append, List.map_replicate, List.map_replicate,
      List.map_replicate, List.map_replicate]
    rfl
  have hfinal_eq :
      (microStep (compileProg hA))^[B * (n + 2) ^ B]
        ((some (labelPc hA hA.tm.main), (eσ hA hA.tm.initialState).val),
          (mkReplicate (@Fintype.card hA.tm.K hA.tm.kFin) ([] : List ℕ)).set
            (eK hA hA.tm.k₀).val
            (mkReplicate n inpT ++ mkReplicate (n * n + 1) inpF)) =
      encCfg hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)])) := by
    rw [← hinit_eq]
    have hsplit : B * (n + 2) ^ B = (B * (n + 2) ^ B - t) + t := (Nat.sub_add_cancel ht_le_T).symm
    rw [hsplit, Function.iterate_add_apply, hrun_t]
    exact microStep_halted (compileProg hA) _ _ _
  have hstk_out :
      (encCfg hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))).2[(eK hA hA.tm.k₁).val]? =
      some [encSym hA hA.tm.k₁ (hA.outputAlphabet.invFun (f (edgeless n)))] := by
    unfold encCfg
    dsimp only
    rw [encStks_getElem?]
    simp [Turing.haltList]
  have hpc_out :
      (encCfg hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))).1.1 =
      none := rfl
  unfold runFlat
  dsimp only [M]
  rw [hfinal_eq, hpc_out, hstk_out]
  cases hfn : f (edgeless n)
  · simp only [decide_eq_false_iff_not, not_and, true_implies]
    intro heq
    have h1 : encSym hA hA.tm.k₁ (hA.outputAlphabet.invFun false) =
        encSym hA hA.tm.k₁ (hA.outputAlphabet.invFun true) := by
      have := Option.some.inj heq
      exact (List.cons.inj this).1
    have h2 : hA.outputAlphabet.invFun false = hA.outputAlphabet.invFun true :=
      encSym_inj hA (mem_symSet_output hA false) (mem_symSet_output hA true) h1
    have h3 : false = true := hA.outputAlphabet.symm.injective h2
    exact Bool.false_ne_true h3
  · simp [outT]

end Compile

end OMA_Disproof_MSO_Card

/-! ### Section 4: Main disproof -/

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates.main) := by
  intro hmain
  obtain ⟨f, ⟨hTM⟩, hspec⟩ :=
    hmain OMA_Disproof_MSO_Card.diagSet OMA_Disproof_MSO_Card.diagSet_computable
      0 OMA_Disproof_MSO_Card.cardAllFormula OMA_Disproof_MSO_Card.cardAllFormula_closed
  obtain ⟨M, hM⟩ := OMA_Disproof_MSO_Card.compile_polytime hTM
  let n0 : ℕ := Encodable.encode M
  have h1 : f (OMA_Disproof_MSO_Card.edgeless n0) = true ↔ n0 ∈ OMA_Disproof_MSO_Card.diagSet := by
    have hs := hspec (OMA_Disproof_MSO_Card.edgeless n0)
      (OMA_Disproof_MSO_Card.edgeless_treewidthLE_zero n0)
    rw [OMA_Disproof_MSO_Card.models_cardAllFormula] at hs
    exact hs
  have h2 : OMA_Disproof_MSO_Card.diagBool n0 = !(OMA_Disproof_MSO_Card.runFlat M n0) := by
    unfold OMA_Disproof_MSO_Card.diagBool
    rw [show Encodable.decode (α := OMA_Disproof_MSO_Card.FlatMachine) n0 = some M from
      Encodable.encodek M]
  have h3 : OMA_Disproof_MSO_Card.runFlat M n0 = f (OMA_Disproof_MSO_Card.edgeless n0) := hM n0
  change f (OMA_Disproof_MSO_Card.edgeless n0) = true ↔
    OMA_Disproof_MSO_Card.diagBool n0 = true at h1
  rw [h2, h3] at h1
  cases hf : f (OMA_Disproof_MSO_Card.edgeless n0) <;> simp [hf] at h1
