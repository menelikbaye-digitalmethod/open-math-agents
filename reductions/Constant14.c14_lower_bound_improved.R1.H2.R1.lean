import OMAReductions.R_Constant14_c14_lower_bound_improved_R1
import Mathlib.Tactic

/-!
Reduction R1 of Constant14.c14_lower_bound_improved.R1.H2 (6 ≠ Constant14.C14):
1. Deduces directly from 6 = Constant14.C14 (without assuming 6 ≤ C14) that the defining set of C14
   is nonempty (since sInf ∅ = 0 ≠ 6) and hence contains 6.
2. Applies unbounded first-visit state canonicalization, optional tape reflection, and infinite-trace
   table pruning to any non-halting 6-state machine M.
3. Carries out depth-2 Tree Normal Form analysis on the canonical pruned table P:
   - If P 0 0 = (0, a₀, R), proves by induction on j that P stays in state 0 reading 0 at all times,
     forcing P q a = none for every (q, a) ≠ (0, 0).
   - If P 0 0 = (1, a₀, R), proves P 1 0 = (q₂, b, d) with q₂.val ≤ 2 from canonical visit order at
     step 2, and proves that right-runners P 1 0 = (1, b, R) visit only (0, 0) and (1, 0), forcing
     all other entries of P to be none.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R1_H2_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Σ₁-completeness for halting 6-state binary Turing machines in `𝗭𝗙𝗖`. -/
def H1 : Prop := ∀ M : Machine (Fin 2) (Fin 6),
  M.IsHalting → Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- `𝗭𝗙𝗖` non-halting certification for the six explicit 1-rule and 2-rule blank-tape right-runners
on `Fin 6`. -/
def H2 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  ((∃ a₀, P 0 0 = some (some 0, Stmt.write a₀ Dir.right) ∧
      ∀ q a, (q ≠ 0 ∨ a ≠ 0) → P q a = none) ∨
   (∃ a₀ b, P 0 0 = some (some 1, Stmt.write a₀ Dir.right) ∧
      P 1 0 = some (some 1, Stmt.write b Dir.right) ∧
      ∀ q a, a ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 1) → P q a = none)) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- `𝗭𝗙𝗖` non-halting certification for canonical depth-2 Tree Normal Form 6-state pruned tables
outside the 1-rule and 2-rule blank right-runners. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  (∃ a₀ q₂ b d, q₂.val ≤ 2 ∧ ¬ (q₂ = 1 ∧ d = Dir.right) ∧
    P 0 0 = some (some 1, Stmt.write a₀ Dir.right) ∧
    P 1 0 = some (some q₂, Stmt.write b d)) →
  ¬ P.IsHalting →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Transport a `𝗭𝗙𝗖` non-halting proof through table extension, state permutation fixing `0`,
and optional tape reflection for 6-state machines. -/
def H4 : Prop := ∀ (P M : Machine (Fin 2) (Fin 6)) (e : Equiv.Perm (Fin 6)) (mirror : Bool),
  e 0 = 0 →
  (∀ q a out, P q a = some out →
    ((M (e.symm q) a).map fun (next, act) =>
      (next.map e, Stmt.write act.symbol
        (if mirror then (match act.dir with | .left => .right | .right => .left) else act.dir)))
        = some out) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) → Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

section Helpers

private lemma head_default_fin2 : (default : ListBlank (Fin 2)).head = (0 : Fin 2) := rfl
private lemma tail_default_fin2 : (default : ListBlank (Fin 2)).tail = (default : ListBlank (Fin 2)) := rfl

private lemma order_visits_inf {n : ℕ} [NeZero n] (state : ℕ → Option (Fin n))
    (start : state 0 = some 0) :
    ∃ e : Equiv.Perm (Fin n), e 0 = 0 ∧
      ∀ j : ℕ, ∀ q, state j = some q → ∀ r < e q,
        ∃ i < j, state i = some (e.symm r) := by
  classical
  let first (q : Fin n) : WithTop ℕ :=
    if h : ∃ j : ℕ, state j = some q then ↑(Nat.find h) else ⊤
  have first_le {q : Fin n} {j : ℕ} (hq : state j = some q) : first q ≤ ↑j := by
    have h : ∃ i : ℕ, state i = some q := ⟨j, hq⟩
    simp only [first, dif_pos h]
    exact WithTop.coe_le_coe.mpr (Nat.find_min' h hq)
  have at_first {q : Fin n} {m : ℕ} (h : first q = ↑m) : state m = some q := by
    unfold first at h
    split at h
    · rename_i hit
      have hm : Nat.find hit = m := WithTop.coe_eq_coe.mp h
      exact hm ▸ Nat.find_spec hit
    · exact (WithTop.top_ne_coe h).elim
  let e := (Tuple.sort first).symm
  have sorted {r s : Fin n} (h : r ≤ s) : first (e.symm r) ≤ first (e.symm s) :=
    Tuple.monotone_sort first h
  have earlier {j : ℕ} {q : Fin n} (hq : state j = some q) {r : Fin n} (hr : r < e q) :
      ∃ i < j, state i = some (e.symm r) := by
    have hrj : first (e.symm r) ≤ ↑j := by
      have h1 := sorted hr.le
      rw [Equiv.symm_apply_apply] at h1
      exact h1.trans (first_le hq)
    cases hf : first (e.symm r) with
    | top => rw [hf] at hrj; simp at hrj
    | coe i =>
      have hij : i ≤ j := WithTop.coe_le_coe.mp (hf ▸ hrj)
      have hv : state i = some (e.symm r) := at_first hf
      refine ⟨i, lt_of_le_of_ne hij ?_, hv⟩
      intro eqTime
      rw [eqTime, hq] at hv
      have eqState := congrArg e (Option.some.inj hv)
      exact hr.ne (by simpa using eqState.symm)
  refine ⟨e, ?_, fun _ _ hq _ hr => earlier hq hr⟩
  by_contra hn
  obtain ⟨i, hi, _⟩ := earlier start (Fin.pos_iff_ne_zero.mpr hn)
  omega

private lemma trim_inf_trace (M : Machine (Fin 2) (Fin 6)) (hnh : ¬ M.IsHalting) :
    ∃ P : Machine (Fin 2) (Fin 6),
      (∀ j : ℕ, P.multiStep (Machine.init []) j = M.multiStep (Machine.init []) j) ∧
      (∀ q a out, P q a = some out → M q a = some out) ∧
      (∀ q a out, P q a = some out →
        out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
          P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) ∧
      (∀ q a, (∃ j : ℕ, ∃ T : Tape (Fin 2),
        M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) → P q a = M q a) := by
  classical
  let seen (q : Fin 6) (a : Fin 2) := ∃ j : ℕ, ∃ T : Tape (Fin 2),
    M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a
  let P : Machine (Fin 2) (Fin 6) := fun q a => if seen q a then M q a else none
  have replay (j : ℕ) :
      P.multiStep (Machine.init []) j = M.multiStep (Machine.init []) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases h : M.multiStep (Machine.init []) j with
      | none => rfl
      | some c =>
        obtain ⟨s, T⟩ := c
        cases s with
        | none => rfl
        | some q =>
          have used : seen q T.head := ⟨j, T, h, rfl⟩
          simp [Machine.step, P, used]
  have definedAt {q a out} (h : P q a = some out) : seen q a ∧ M q a = some out := by
    by_cases used : seen q a
    · exact ⟨used, by simpa [P, used] using h⟩
    · simp [P, used] at h
  refine ⟨P, replay, fun _ _ _ h => (definedAt h).2, ?_,
    fun q a h => if_pos (show seen q a from h)⟩
  intro q a out h
  obtain ⟨⟨j, T, atJ, rfl⟩, entry⟩ := definedAt h
  refine ⟨?_, j, T, (replay j).trans atJ, rfl⟩
  intro terminal
  obtain ⟨s, cmd⟩ := out
  change s = none at terminal
  subst s
  have lastCfg : M.multiStep (Machine.init []) (j + 1) =
      some ⟨none, (T.write cmd.symbol).move cmd.dir⟩ := by
    simp [Machine.multiStep_succ, atJ, Machine.step, entry]
  have haltsAt : M.HaltsAfter (Machine.init []) (j + 1) := by
    unfold Machine.HaltsAfter
    rw [Machine.multiStep_succ, lastCfg]
    rfl
  exact hnh ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨j + 1, haltsAt⟩)

private lemma first_running_inf (M : Machine (Fin 2) (Fin 6)) (hnh : ¬ M.IsHalting) :
    ∃ q a d, M 0 0 = some (some q, Stmt.write a d) := by
  have alive : ¬ M.HaltsAfter (Machine.init []) 1 :=
    fun h => hnh ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨1, h⟩)
  obtain ⟨q, T, h⟩ := M.exists_of_not_haltsAfter (Machine.init []) 1 alive
  change (M 0 0).map _ = some (⟨some q, T⟩ : Cfg (Fin 2) (Fin 6)) at h
  cases ht : M 0 0 with
  | none => rw [ht] at h; cases h
  | some entry =>
    obtain ⟨s, a, d⟩ := entry
    rw [ht] at h
    cases s with
    | none => cases h
    | some r => exact ⟨r, a, d, rfl⟩

private lemma trace_state0_right (P : Machine (Fin 2) (Fin 6)) (a₀ : Fin 2)
    (h00 : P 0 0 = some (some 0, Stmt.write a₀ Dir.right)) :
    ∀ j : ℕ, P.multiStep (Machine.init []) j =
      some ⟨some 0, ⟨0, ListBlank.append (List.replicate j a₀) default, default⟩⟩ := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h00, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma step1_state1_right (P : Machine (Fin 2) (Fin 6)) (a₀ : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right)) :
    P.multiStep (Machine.init []) 1 =
      some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩⟩ := by
  have hhead : (Tape.mk₁ ([] : List (Fin 2))).head = (0 : Fin 2) := rfl
  have hdef : (default : Fin 6) = (0 : Fin 6) := rfl
  simp only [Machine.multiStep_one, Machine.step, Machine.init, hdef, hhead, h00, Option.map_some]
  rfl

private lemma trace_state1_right (P : Machine (Fin 2) (Fin 6)) (a₀ b : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right))
    (h10 : P 1 0 = some (some 1, Stmt.write b Dir.right)) :
    ∀ n : ℕ, P.multiStep (Machine.init []) (n + 1) =
      some ⟨some 1, ⟨0, ListBlank.append (List.replicate n b) ((default : ListBlank (Fin 2)).cons a₀), default⟩⟩ := by
  intro n
  induction n with
  | zero => exact step1_state1_right P a₀ h00
  | succ n ih =>
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma dispatch_pruned (P : Machine (Fin 2) (Fin 6))
    (hstart : ∃ q b, (q = 0 ∨ q = 1) ∧ P 0 0 = some (some q, Stmt.write b Dir.right))
    (hnh : ¬ P.IsHalting)
    (hused : ∀ q a out, P q a = some out →
      out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
        P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a)
    (hord : ∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
        P.multiStep (Machine.init []) i = some ⟨some r, U⟩)
    (runners : H2) (cert : H3) :
    Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) := by
  obtain ⟨q₁, a₀, hq₁, h00⟩ := hstart
  rcases hq₁ with rfl | rfl
  · apply runners P (Or.inl ⟨a₀, h00, ?_⟩)
    intro q a hne
    cases hp : P q a with
    | none => rfl
    | some out =>
      obtain ⟨_, j, T, hj, hhead⟩ := hused q a out hp
      rw [trace_state0_right P a₀ h00 j] at hj
      injection hj with hcfg
      injection hcfg with hq hT
      have hq0 : q = 0 := Option.some.inj hq.symm
      rw [← hT] at hhead
      exact False.elim ((hne.elim (fun h => h hq0) (fun h => h hhead.symm)))
  · have hs1 := step1_state1_right P a₀ h00
    cases h10 : P 1 0 with
    | none =>
      exfalso
      apply hnh
      refine (Machine.isHalting_iff_exists_haltsAt P).mpr ⟨1, ?_⟩
      unfold Machine.HaltsAfter
      rw [Machine.multiStep_succ, hs1]
      simp [Machine.step, h10]
    | some entry =>
      obtain ⟨qOpt, b, d⟩ := entry
      cases qOpt with
      | none =>
        exfalso
        exact (hused 1 0 (none, Stmt.write b d) h10).1 rfl
      | some q₂ =>
        have hs2 : P.multiStep (Machine.init []) 2 =
            some ⟨some q₂, ((⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩ : Tape (Fin 2)).write b).move d⟩ := by
          rw [Machine.multiStep_succ, hs1]
          simp [Machine.step, h10]
        have hq₂_le : q₂.val ≤ 2 := by
          by_contra hgt
          have h2lt : (2 : Fin 6) < q₂ := by omega
          obtain ⟨i, hi2, U, hiU⟩ := hord 2 q₂ _ hs2 2 h2lt
          have hi_cases : i = 0 ∨ i = 1 := by omega
          rcases hi_cases with rfl | rfl
          · simp [Machine.init, Fin.default_eq_zero] at hiU
          · rw [hs1] at hiU
            injection hiU with hcfg
            injection hcfg with hq _
            exact absurd (Option.some.inj hq) (by decide)
        by_cases hrun : q₂ = 1 ∧ d = Dir.right
        · rcases hrun with ⟨rfl, rfl⟩
          apply runners P (Or.inr ⟨a₀, b, h00, h10, ?_⟩)
          intro q a hne
          cases hp : P q a with
          | none => rfl
          | some out =>
            obtain ⟨_, j, T, hj, hhead⟩ := hused q a out hp
            rcases j with _ | n
            · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                Option.some.injEq, Cfg.mk.injEq] at hj
              rcases hj with ⟨hq, hT⟩
              have hq0 : q = 0 := hq.symm
              rw [← hT] at hhead
              have ha0 : a = 0 := hhead.symm
              rcases hne with ha | ⟨hne0, _⟩
              · exact absurd ha0 ha
              · exact absurd hq0 hne0
            · rw [trace_state1_right P a₀ b h00 h10 n] at hj
              injection hj with hcfg
              injection hcfg with hq hT
              have hq1 : q = 1 := Option.some.inj hq.symm
              rw [← hT] at hhead
              have ha0 : a = 0 := hhead.symm
              rcases hne with ha | ⟨_, hne1⟩
              · exact absurd ha0 ha
              · exact absurd hq1 hne1
        · exact cert P ⟨a₀, q₂, b, d, hq₂_le, hrun, h00, h10⟩ hnh hused hord

private lemma certify_nonhalting (M : Machine (Fin 2) (Fin 6))
    (hnh : ¬ M.IsHalting) (runners : H2) (cert : H3) (extend : H4) :
    Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := by
  classical
  obtain ⟨q₁, a₁, d₁, first⟩ := first_running_inf M hnh
  let state (j : ℕ) := (M.multiStep (Machine.init []) j).bind Cfg.q
  obtain ⟨e, e0, ordered⟩ := order_visits_inf state (by rfl)
  let mirror := match d₁ with | .left => true | .right => false
  let turn (d : Dir) := if mirror then (match d with | .left => Dir.right | .right => Dir.left) else d
  let N : Machine (Fin 2) (Fin 6) := fun q a =>
    (M (e.symm q) a).map fun (s, act) => (s.map e, Stmt.write act.symbol (turn act.dir))
  let image (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
    ⟨c.q.map e, if mirror then ⟨c.tape.head, c.tape.right, c.tape.left⟩ else c.tape⟩
  have step (c : Cfg (Fin 2) (Fin 6)) : N.step (image c) = (M.step c).map image := by
    obtain ⟨s, ⟨a, l, r⟩⟩ := c
    cases s with
    | none => rfl
    | some q =>
      cases d₁ <;>
        simp only [Machine.step, image, mirror, Option.map_some, N, Equiv.symm_apply_apply,
          Bool.false_eq_true, if_false, if_true]
      all_goals
        cases h : M q a with
        | none => rfl
        | some entry =>
          obtain ⟨next, b, d⟩ := entry
          cases d <;> rfl
  have start : image (Machine.init []) = Machine.init [] := by
    cases d₁ <;> simpa [image, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk'] using e0
  have trace (j : ℕ) : N.multiStep (Machine.init []) j =
      (M.multiStep (Machine.init []) j).map image := by
    induction j with
    | zero => exact congrArg some start.symm
    | succ j ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases h : M.multiStep (Machine.init []) j with
      | none => rfl
      | some c => exact step c
  have hN_nh : ¬ N.IsHalting := by
    intro hN
    obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt N).mp hN
    unfold Machine.HaltsAfter at hk
    rw [trace, Option.map_eq_none_iff] at hk
    exact hnh ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨k, hk⟩)
  have stateTrace (j : ℕ) :
      (N.multiStep (Machine.init []) j).bind Cfg.q = (state j).map e := by
    rw [trace]
    unfold state
    cases M.multiStep (Machine.init []) j <;> rfl
  have stateRun {j r} (h : state j = some r) :
      ∃ U, N.multiStep (Machine.init []) j = some ⟨some (e r), U⟩ := by
    have hs := stateTrace j
    rw [h] at hs
    cases hc : N.multiStep (Machine.init []) j with
    | none => rw [hc] at hs; cases hs
    | some c =>
      obtain ⟨s, U⟩ := c
      rw [hc] at hs
      exact ⟨U, by simpa using hs⟩
  obtain ⟨P, replay, agrees, used, retain⟩ := trim_inf_trace N hN_nh
  apply extend P M e mirror e0 agrees
  refine dispatch_pruned P ?_ ?_ used ?_ runners cert
  · have e0' : e.symm 0 = 0 := e.symm_apply_eq.mpr e0.symm
    have hfirst : N 0 0 = some (some (e q₁), Stmt.write a₁ Dir.right) := by
      cases d₁ <;> simp [N, first, e0', turn, mirror]
    have hq1_le : e q₁ = 0 ∨ e q₁ = 1 := by
      by_contra hgt
      push Not at hgt
      have h1lt : (1 : Fin 6) < e q₁ := by omega
      have hstate1 : state 1 = some q₁ := by
        simp [state, Machine.step, Machine.init, Tape.mk₁, Tape.mk₂,
          Tape.mk', Fin.default_eq_zero, first]
      obtain ⟨i, hi, hiState⟩ := ordered 1 q₁ hstate1 1 h1lt
      have hi0 : i = 0 := by omega
      subst hi0
      have h0eq : state 0 = some 0 := rfl
      rw [h0eq] at hiState
      have hsymm : e.symm 1 = 0 := (Option.some.inj hiState).symm
      have : (1 : Fin 6) = 0 := by simpa [e0] using congrArg e hsymm
      exact absurd this (by decide)
    exact ⟨e q₁, a₁, hq1_le, (retain 0 0 ⟨0, Tape.mk₁ [], rfl, rfl⟩).trans hfirst⟩
  · intro hP
    obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt P).mp hP
    unfold Machine.HaltsAfter at hk
    rw [replay] at hk
    exact hN_nh ((Machine.isHalting_iff_exists_haltsAt N).mpr ⟨k, hk⟩)
  · intro j r T atJ s hsr
    have atN := (replay j).symm.trans atJ
    have hs := stateTrace j
    rw [atN] at hs
    have hs' : (state j).map e = some r := hs.symm
    obtain ⟨old, hold, eqOld⟩ := Option.map_eq_some_iff.mp hs'
    subst r
    obtain ⟨i, hi, hiState⟩ := ordered j old hold s hsr
    obtain ⟨V, hiN⟩ := stateRun hiState
    exact ⟨i, hi, V, by simpa using (replay i).trans hiN⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R1.H2 := by
  classical
  intro halts runners cert extend hEq
  let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  change 6 = sInf sizes at hEq
  have nonempty : sizes.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, Nat.sInf_empty] at hEq
    omega
  have hmem : 6 ∈ sizes := hEq.symm ▸ Nat.sInf_mem nonempty
  rcases hmem with ⟨_, M, noPos, noNeg⟩
  by_cases h : M.IsHalting
  · exact noPos (halts M h)
  · exact noNeg (certify_nonhalting M h runners cert extend)

end OMA.R_Constant14_c14_lower_bound_improved_R1_H2_R1
