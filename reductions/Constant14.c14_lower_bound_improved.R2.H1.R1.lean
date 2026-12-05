import OMAReductions.R_Constant14_c14_lower_bound_improved_R2
import Mathlib.Tactic

/-!
Reduction R1 of Constant14.c14_lower_bound_improved.R2.H1 (6 ≤ Constant14.C14):
1. Uses 5 ≤ Constant14.C14 (H1) to supply nonemptiness of the defining set of C14 and rule out
   state counts n ≤ 4.
2. Splits 5-state machines at the Busy Beaver cutoff BB(5) = 47,176,870 into bounded halting
   machines (H2) and live survivors.
3. Applies bounded first-visit canonicalization, optional tape reflection, table pruning up to step
   47,176,870, and depth-2 Tree Normal Form analysis:
   - Proves P 0 0 = (q₁, a₀, R) with q₁ ∈ {0, 1}.
   - Proves that if q₁ = 0 or P 1 0 = (1, b, R), P queries only {(0, 0), (1, 0)} before 47,176,870,
     so P q a = none everywhere else; otherwise P 0 0 = (1, a₀, R) and P 1 0 = (q₂, b, d) with
     q₂.val ≤ 2 (H3), transported back to M via symmetry/extension (H4).
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Four-state Busy Beaver lower bound supplying nonemptiness and ruling out `n ≤ 4`. -/
def H1 : Prop := 5 ≤ Constant14.C14

/-- Bounded Σ₁-completeness for 5-state machines halting within `BB(5) = 47,176,870` steps. -/
def H2 : Prop := ∀ M : Machine (Fin 2) (Fin 5),
  M.HaltsAfter (Machine.init []) 47176870 →
  Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- `𝗭𝗙𝗖` non-halting certification for canonical depth-2 TNF 5-state pruned tables surviving
`47,176,870` steps. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  ((∃ q₁ a₀, (q₁ = 0 ∨ q₁ = 1) ∧ P 0 0 = some (some q₁, Stmt.write a₀ Dir.right) ∧
      ∀ q a, a ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 1) → P q a = none) ∨
   (∃ a₀ q₂ b d, q₂.val ≤ 2 ∧ ¬ (q₂ = 1 ∧ d = Dir.right) ∧
      P 0 0 = some (some 1, Stmt.write a₀ Dir.right) ∧
      P 1 0 = some (some q₂, Stmt.write b d))) →
  (∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j < 47176870, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j ≤ 47176870, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Transport a `𝗭𝗙𝗖` non-halting proof through table extension, state permutation fixing `0`,
and optional tape reflection for 5-state machines. -/
def H4 : Prop := ∀ (P M : Machine (Fin 2) (Fin 5)) (e : Equiv.Perm (Fin 5)) (mirror : Bool),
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

private lemma order_visits {n : ℕ} [NeZero n] (state : ℕ → Option (Fin n)) (k : ℕ)
    (start : state 0 = some 0) :
    ∃ e : Equiv.Perm (Fin n), e 0 = 0 ∧
      ∀ j ≤ k, ∀ q, state j = some q → ∀ r < e q,
        ∃ i < j, state i = some (e.symm r) := by
  classical
  let first (q : Fin n) := if h : ∃ j, j ≤ k ∧ state j = some q then Nat.find h else k + 1
  have first_le {q j} (hj : j ≤ k) (hq : state j = some q) : first q ≤ j := by
    have h : ∃ i, i ≤ k ∧ state i = some q := ⟨j, hj, hq⟩
    simpa only [first, dif_pos h] using Nat.find_min' h ⟨hj, hq⟩
  have at_first {q} (h : first q ≤ k) : state (first q) = some q := by
    unfold first at *
    split at h
    · rename_i hit
      simpa only [dif_pos hit] using (Nat.find_spec hit).2
    · omega
  let e := (Tuple.sort first).symm
  have sorted {r s} (h : r ≤ s) : first (e.symm r) ≤ first (e.symm s) :=
    Tuple.monotone_sort first h
  have earlier {j q} (hj : j ≤ k) (hq : state j = some q) {r} (hr : r < e q) :
      ∃ i < j, state i = some (e.symm r) := by
    have hrj := sorted hr.le
    rw [Equiv.symm_apply_apply] at hrj
    have hi := hrj.trans (first_le hj hq)
    have hv := at_first (hi.trans hj)
    refine ⟨_, lt_of_le_of_ne hi ?_, hv⟩
    intro eqTime
    rw [eqTime, hq] at hv
    have eqState := congrArg e (Option.some.inj hv)
    exact hr.ne (by simpa using eqState.symm)
  refine ⟨e, ?_, fun _ hj _ hq _ hr => earlier hj hq hr⟩
  by_contra hn
  obtain ⟨i, hi, _⟩ := earlier (Nat.zero_le k) start (Fin.pos_iff_ne_zero.mpr hn)
  omega

private lemma trim_trace (M : Machine (Fin 2) (Fin 5)) (k : ℕ)
    (live : ∃ q T, M.multiStep (Machine.init []) k = some ⟨some q, T⟩) :
    ∃ P : Machine (Fin 2) (Fin 5),
      (∀ j ≤ k, P.multiStep (Machine.init []) j = M.multiStep (Machine.init []) j) ∧
      (∀ q a out, P q a = some out → M q a = some out) ∧
      (∀ q a out, P q a = some out →
        out.1 ≠ none ∧ ∃ j < k, ∃ T : Tape (Fin 2),
          P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) ∧
      (∀ q a, (∃ j < k, ∃ T : Tape (Fin 2),
        M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) → P q a = M q a) := by
  classical
  let seen (q : Fin 5) (a : Fin 2) := ∃ j < k, ∃ T : Tape (Fin 2),
    M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a
  let P : Machine (Fin 2) (Fin 5) := fun q a => if seen q a then M q a else none
  have replay (j : ℕ) (hj : j ≤ k) :
      P.multiStep (Machine.init []) j = M.multiStep (Machine.init []) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih (by omega)]
      cases h : M.multiStep (Machine.init []) j with
      | none => rfl
      | some c =>
        obtain ⟨s, T⟩ := c
        cases s with
        | none => rfl
        | some q =>
          have used : seen q T.head := ⟨j, by omega, T, h, rfl⟩
          simp [Machine.step, P, used]
  have definedAt {q a out} (h : P q a = some out) : seen q a ∧ M q a = some out := by
    by_cases used : seen q a
    · exact ⟨used, by simpa [P, used] using h⟩
    · simp [P, used] at h
  refine ⟨P, replay, fun _ _ _ h => (definedAt h).2, ?_,
    fun q a h => if_pos (show seen q a from h)⟩
  intro q a out h
  obtain ⟨⟨j, hj, T, atJ, rfl⟩, entry⟩ := definedAt h
  refine ⟨?_, j, hj, T, (replay j hj.le).trans atJ, rfl⟩
  rintro terminal
  obtain ⟨s, cmd⟩ := out
  change s = none at terminal
  subst s
  have lastCfg : M.multiStep (Machine.init []) (j + 1) =
      some ⟨none, (T.write cmd.symbol).move cmd.dir⟩ := by
    simp [Machine.multiStep_succ, atJ, Machine.step, entry]
  obtain ⟨r, U, atK⟩ := live
  by_cases last : k = j + 1
  · rw [last, lastCfg] at atK
    cases atK
  · have past : M.multiStep (Machine.init []) (j + 1 + 1) = none := by
      rw [Machine.multiStep_succ, lastCfg]
      rfl
    have empty := Machine.multiStep_eq_none_mono past (show j + 1 + 1 ≤ k by omega)
    rw [atK] at empty
    contradiction

private lemma first_running (M : Machine (Fin 2) (Fin 5)) {k : ℕ} (hk : 0 < k)
    (long : ¬ M.HaltsAfter (Machine.init []) k) :
    ∃ q a d, M 0 0 = some (some q, Stmt.write a d) := by
  have alive : ¬ M.HaltsAfter (Machine.init []) 1 :=
    fun h => long (Machine.multiStep_eq_none_mono h (by omega))
  obtain ⟨q, T, h⟩ := M.exists_of_not_haltsAfter (Machine.init []) 1 alive
  change (M 0 0).map _ = some (⟨some q, T⟩ : Cfg (Fin 2) (Fin 5)) at h
  cases ht : M 0 0 with
  | none => rw [ht] at h; cases h
  | some entry =>
    obtain ⟨s, a, d⟩ := entry
    rw [ht] at h
    cases s with
    | none => cases h
    | some r => exact ⟨r, a, d, rfl⟩

private lemma trace_0R0_5 (P : Machine (Fin 2) (Fin 5)) (a₀ : Fin 2)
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

private lemma step1_state1_5 (P : Machine (Fin 2) (Fin 5)) (a₀ : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right)) :
    P.multiStep (Machine.init []) 1 =
      some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩⟩ := by
  have hhead : (Tape.mk₁ ([] : List (Fin 2))).head = (0 : Fin 2) := rfl
  have hdef : (default : Fin 5) = (0 : Fin 5) := rfl
  simp only [Machine.multiStep_one, Machine.step, Machine.init, hdef, hhead, h00, Option.map_some]
  rfl

private lemma trace_right_B_5 (P : Machine (Fin 2) (Fin 5)) (a₀ b : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right))
    (h10 : P 1 0 = some (some 1, Stmt.write b Dir.right)) :
    ∀ n : ℕ, P.multiStep (Machine.init []) (n + 1) =
      some ⟨some 1, ⟨0, ListBlank.append (List.replicate n b) ((default : ListBlank (Fin 2)).cons a₀), default⟩⟩ := by
  intro n
  induction n with
  | zero => exact step1_state1_5 P a₀ h00
  | succ n ih =>
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma classify_depth2_5 (P : Machine (Fin 2) (Fin 5))
    (hstart : ∃ q₁ a₀, (q₁ = 0 ∨ q₁ = 1) ∧ P 0 0 = some (some q₁, Stmt.write a₀ Dir.right))
    (hlive : ∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩)
    (hused : ∀ q a out, P q a = some out →
      out.1 ≠ none ∧ ∃ j < 47176870, ∃ T : Tape (Fin 2),
        P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a)
    (hord : ∀ j ≤ 47176870, ∀ q (T : Tape (Fin 2)),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
        P.multiStep (Machine.init []) i = some ⟨some r, U⟩) :
    (∃ q₁ a₀, (q₁ = 0 ∨ q₁ = 1) ∧ P 0 0 = some (some q₁, Stmt.write a₀ Dir.right) ∧
      ∀ q a, a ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 1) → P q a = none) ∨
    (∃ a₀ q₂ b d, q₂.val ≤ 2 ∧ ¬ (q₂ = 1 ∧ d = Dir.right) ∧
      P 0 0 = some (some 1, Stmt.write a₀ Dir.right) ∧
      P 1 0 = some (some q₂, Stmt.write b d)) := by
  obtain ⟨q₁, a₀, hq₁, h00⟩ := hstart
  rcases hq₁ with rfl | rfl
  · refine Or.inl ⟨0, a₀, Or.inl rfl, h00, ?_⟩
    intro q a hbad
    cases hp : P q a with
    | none => rfl
    | some out =>
      obtain ⟨_, j, _, T, hj, hhead⟩ := hused q a out hp
      rw [trace_0R0_5 P a₀ h00 j] at hj
      injection hj with hcfg; injection hcfg with hq hT
      have hq0 : q = 0 := Option.some.inj hq.symm
      rw [← hT] at hhead
      rcases hbad with ha | ⟨hne0, _⟩
      · exact absurd hhead.symm ha
      · exact absurd hq0 hne0
  · have hs1 := step1_state1_5 P a₀ h00
    cases h10 : P 1 0 with
    | none =>
      exfalso
      have hs2 : P.multiStep (Machine.init []) 2 = none := by
        rw [Machine.multiStep_succ, hs1]; simp [Machine.step, h10]
      have hnone := Machine.multiStep_eq_none_mono hs2 (by decide : 2 ≤ 47176870)
      obtain ⟨q, T, atK⟩ := hlive
      rw [atK] at hnone; cases hnone
    | some entry =>
      obtain ⟨qOpt, b, d⟩ := entry
      cases qOpt with
      | none =>
        exfalso
        exact (hused 1 0 (none, Stmt.write b d) h10).1 rfl
      | some q₂ =>
        have hs2 : P.multiStep (Machine.init []) 2 =
            some ⟨some q₂, ((⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩ : Tape (Fin 2)).write b).move d⟩ := by
          rw [Machine.multiStep_succ, hs1]; simp [Machine.step, h10]
        have hq₂_le : q₂.val ≤ 2 := by
          by_contra hgt
          have h2lt : (2 : Fin 5) < q₂ := by omega
          obtain ⟨i, hi2, U, hiU⟩ := hord 2 (by decide) q₂ _ hs2 2 h2lt
          have hi_cases : i = 0 ∨ i = 1 := by omega
          rcases hi_cases with rfl | rfl
          · simp [Machine.init, Fin.default_eq_zero] at hiU
          · rw [hs1] at hiU
            injection hiU with hcfg; injection hcfg with hq _
            exact absurd (Option.some.inj hq) (by decide)
        by_cases hrun : q₂ = 1 ∧ d = Dir.right
        · rcases hrun with ⟨rfl, rfl⟩
          refine Or.inl ⟨1, a₀, Or.inr rfl, h00, ?_⟩
          intro q a hbad
          cases hp : P q a with
          | none => rfl
          | some out =>
            obtain ⟨_, j, _, T, hj, hhead⟩ := hused q a out hp
            rcases j with _ | n
            · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                Option.some.injEq, Cfg.mk.injEq] at hj
              rcases hj with ⟨hq, hT⟩
              rw [← hT] at hhead
              rcases hbad with ha | ⟨hne0, _⟩
              · exact absurd hhead.symm ha
              · exact absurd hq.symm hne0
            · rw [trace_right_B_5 P a₀ b h00 h10 n] at hj
              injection hj with hcfg; injection hcfg with hq hT
              rw [← hT] at hhead
              rcases hbad with ha | ⟨_, hne1⟩
              · exact absurd hhead.symm ha
              · exact absurd (Option.some.inj hq.symm) hne1
        · exact Or.inr ⟨a₀, q₂, b, d, hq₂_le, hrun, h00, rfl⟩

private lemma certify_survivor (M : Machine (Fin 2) (Fin 5))
    (long : ¬ M.HaltsAfter (Machine.init []) 47176870) (cert : H3) (extend : H4) :
    Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := by
  classical
  let k : ℕ := 47176870
  have positive : 0 < k := by decide
  change ¬ M.HaltsAfter (Machine.init []) k at long
  obtain ⟨q₁, a₁, d₁, first⟩ := first_running M positive long
  let state (j : ℕ) := (M.multiStep (Machine.init []) j).bind Cfg.q
  obtain ⟨e, e0, ordered⟩ := order_visits state k (by rfl)
  let mirror := match d₁ with | .left => true | .right => false
  let turn (d : Dir) := if mirror then (match d with | .left => Dir.right | .right => Dir.left) else d
  let N : Machine (Fin 2) (Fin 5) := fun q a =>
    (M (e.symm q) a).map fun (s, act) => (s.map e, Stmt.write act.symbol (turn act.dir))
  let image (c : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) :=
    ⟨c.q.map e, if mirror then ⟨c.tape.head, c.tape.right, c.tape.left⟩ else c.tape⟩
  have step (c : Cfg (Fin 2) (Fin 5)) : N.step (image c) = (M.step c).map image := by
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
  obtain ⟨q, T, atK⟩ := M.exists_of_not_haltsAfter (Machine.init []) k long
  have hitsK : state k = some q := by simp only [state, atK, Option.bind_some]
  obtain ⟨U, atK'⟩ := stateRun hitsK
  obtain ⟨P, replay, agrees, used, retain⟩ := trim_trace N k ⟨e q, U, atK'⟩
  have hliveP : ∃ q' T', P.multiStep (Machine.init []) k = some ⟨some q', T'⟩ :=
    ⟨e q, U, (replay k le_rfl).trans atK'⟩
  have hordP : ∀ j ≤ k, ∀ r (T' : Tape (Fin 2)),
      P.multiStep (Machine.init []) j = some ⟨some r, T'⟩ →
      ∀ s < r, ∃ i < j, ∃ V : Tape (Fin 2),
        P.multiStep (Machine.init []) i = some ⟨some s, V⟩ := by
    intro j hj r T' atJ s hsr
    have atN := (replay j hj).symm.trans atJ
    have hs := stateTrace j
    rw [atN] at hs
    have hs' : (state j).map e = some r := hs.symm
    obtain ⟨old, hold, eqOld⟩ := Option.map_eq_some_iff.mp hs'
    subst r
    obtain ⟨i, hi, hiState⟩ := ordered j hj old hold s hsr
    obtain ⟨V, hiN⟩ := stateRun hiState
    exact ⟨i, hi, V, by simpa using (replay i (hi.le.trans hj)).trans hiN⟩
  have hstartP : ∃ q' b', (q' = 0 ∨ q' = 1) ∧ P 0 0 = some (some q', Stmt.write b' Dir.right) := by
    have e0' : e.symm 0 = 0 := e.symm_apply_eq.mpr e0.symm
    have hfirst : N 0 0 = some (some (e q₁), Stmt.write a₁ Dir.right) := by
      cases d₁ <;> simp [N, first, e0', turn, mirror]
    have hq1_le : e q₁ = 0 ∨ e q₁ = 1 := by
      by_contra hgt
      push Not at hgt
      have h1lt : (1 : Fin 5) < e q₁ := by omega
      have hstate1 : state 1 = some q₁ := by
        simp [state, Machine.step, Machine.init, Tape.mk₁, Tape.mk₂,
          Tape.mk', Fin.default_eq_zero, first]
      obtain ⟨i, hi, hiState⟩ := ordered 1 (by decide) q₁ hstate1 1 h1lt
      have hi0 : i = 0 := by omega
      subst hi0
      have h0eq : state 0 = some 0 := rfl
      rw [h0eq] at hiState
      have hsymm : e.symm 1 = 0 := (Option.some.inj hiState).symm
      have : (1 : Fin 5) = 0 := by simpa [e0] using congrArg e hsymm
      exact absurd this (by decide)
    exact ⟨e q₁, a₁, hq1_le, (retain 0 0 ⟨0, positive, Tape.mk₁ [], rfl, rfl⟩).trans hfirst⟩
  apply extend P M e mirror e0 agrees
  exact cert P (classify_depth2_5 P hstartP hliveP used hordP) hliveP used hordP

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2.H1 := by
  classical
  intro five trace cert extend
  let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  change 5 ≤ sInf sizes at five
  change 6 ≤ sInf sizes
  have nonempty : sizes.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, Nat.sInf_empty] at five
    omega
  have fiveExcluded : 5 ∉ sizes := by
    rintro ⟨_, M, noPos, noNeg⟩
    by_cases h : M.HaltsAfter (Machine.init []) 47176870
    · exact noPos (trace M h)
    · exact noNeg (certify_survivor M h cert extend)
  by_contra small
  have eqFive : sInf sizes = 5 := by omega
  exact fiveExcluded (eqFive ▸ Nat.sInf_mem nonempty)

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1
