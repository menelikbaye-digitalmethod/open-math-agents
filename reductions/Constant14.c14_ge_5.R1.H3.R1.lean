import OMAReductions.R_Constant14_c14_ge_5_R1

-- Reduction Constant14.c14_ge_5.R1.H3.R1
-- Credit: @Narden91
-- Credit: @yuka30240 (adapting the bounded Tree Normal Form canonicalization structure from reductions/Constant14.c14_lower_bound.R1.lean)

/-!
# Reduction `Constant14.c14_ge_5.R1.H3.R1`

Reduction of `OMA.R_Constant14_c14_ge_5_R1.H3` (ZFC non-halting certification for all four-state
binary Turing machines still live at step 108) into two orthogonal statements via bounded Tree
Normal Form (TNF) canonicalization:

* `H1`: Certify in `𝗭𝗙𝗖` the canonical surviving partial four-state tables: first move is right
  into state `0` or `1`, still in an active state at step 107, every defined entry is queried
  before step 107 with a non-halting target, and states are labeled in order of first visit.
* `H2`: Transport a `𝗭𝗙𝗖` non-halting proof through table extension, a state permutation fixing
  the start state `0`, and an optional tape reflection for four-state machines.

Inside `main` (with zero extra `def`s), we sort states by first visit along the first 107 steps,
orient the first transition to the right, trim the table to queried entries, replay the prefix
under the coordinate change, and invoke `H1` and `H2`.
-/

namespace OMA.R_Constant14_c14_ge_5_R1_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Certify canonical Tree Normal Form four-state partial tables surviving step 107 in `𝗭𝗙𝗖`:
first move is right into state `0` or `1`, every defined entry is queried before step 107 with
a non-halting target, and states appear in canonical order of first visit. -/
def H1 : Prop := ∀ P : Machine (Fin 2) (Fin 4),
  (∃ q b, (q = 0 ∨ q = 1) ∧ P 0 0 = some (some q, Stmt.write b Dir.right)) →
  (∃ q T, P.multiStep (Machine.init []) 107 = some ⟨some q, T⟩) →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j < 107, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j ≤ 107, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Transport a `𝗭𝗙𝗖` non-halting proof through a table extension, a state permutation fixing
the start state `0`, and an optional reflection of the tape for four-state machines. -/
def H2 : Prop := ∀ (P M : Machine (Fin 2) (Fin 4)) (e : Equiv.Perm (Fin 4)) (mirror : Bool),
  e 0 = 0 →
  (∀ q a out, P q a = some out →
    ((M (e.symm q) a).map fun (next, act) =>
      (next.map e, Stmt.write act.symbol
        (if mirror then (match act.dir with | .left => .right | .right => .left) else act.dir)))
        = some out) →
  FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) →
  FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

section Helpers

/-- Sort labels by first visit, with a sentinel time for all unvisited labels. -/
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

/-- Retain precisely the entries queried during the first `k` transitions. -/
private lemma trim_trace (M : Machine (Fin 2) (Fin 4)) (k : ℕ)
    (live : ∃ q T, M.multiStep (Machine.init []) k = some ⟨some q, T⟩) :
    ∃ P : Machine (Fin 2) (Fin 4),
      (∀ j ≤ k, P.multiStep (Machine.init []) j = M.multiStep (Machine.init []) j) ∧
      (∀ q a out, P q a = some out → M q a = some out) ∧
      (∀ q a out, P q a = some out →
        out.1 ≠ none ∧ ∃ j < k, ∃ T : Tape (Fin 2),
          P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) ∧
      (∀ q a, (∃ j < k, ∃ T : Tape (Fin 2),
        M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) → P q a = M q a) := by
  classical
  let seen (q : Fin 4) (a : Fin 2) := ∃ j < k, ∃ T : Tape (Fin 2),
    M.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a
  let P : Machine (Fin 2) (Fin 4) := fun q a => if seen q a then M q a else none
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

/-- Extract the first running transition of a machine still live after step `k > 0`. -/
private lemma first_running (M : Machine (Fin 2) (Fin 4)) {k : ℕ} (hk : 0 < k)
    (long : ¬ M.HaltsAfter (Machine.init []) k) :
    ∃ q a d, M 0 0 = some (some q, Stmt.write a d) := by
  have alive : ¬ M.HaltsAfter (Machine.init []) 1 :=
    fun h => long (Machine.multiStep_eq_none_mono h (by omega : 1 + 1 ≤ k + 1))
  obtain ⟨q, T, h⟩ := M.exists_of_not_haltsAfter (Machine.init []) 1 alive
  change (M 0 0).map _ = some (⟨some q, T⟩ : Cfg (Fin 2) (Fin 4)) at h
  cases ht : M 0 0 with
  | none => rw [ht] at h; cases h
  | some entry =>
    obtain ⟨s, a, d⟩ := entry
    rw [ht] at h
    cases s with
    | none => cases h
    | some r => exact ⟨r, a, d, rfl⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Constant14_c14_ge_5_R1.H3 := by
  classical
  intro cert extend M hlive
  let k : ℕ := 107
  have positive : 0 < k := by decide
  have long : ¬ M.HaltsAfter (Machine.init []) k := hlive
  obtain ⟨q₁, a₁, d₁, first⟩ := first_running M positive long
  let state (j : ℕ) := (M.multiStep (Machine.init []) j).bind Cfg.q
  obtain ⟨e, e0, ordered⟩ := order_visits state k (by rfl)
  let mirror := match d₁ with | .left => true | .right => false
  let turn (d : Dir) := if mirror then (match d with | .left => Dir.right | .right => Dir.left) else d
  let N : Machine (Fin 2) (Fin 4) := fun q a =>
    (M (e.symm q) a).map fun (s, act) => (s.map e, Stmt.write act.symbol (turn act.dir))
  let image (c : Cfg (Fin 2) (Fin 4)) : Cfg (Fin 2) (Fin 4) :=
    ⟨c.q.map e, if mirror then ⟨c.tape.head, c.tape.right, c.tape.left⟩ else c.tape⟩
  have step (c : Cfg (Fin 2) (Fin 4)) : N.step (image c) = (M.step c).map image := by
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
  have hfirstN : N 0 0 = some (some (e q₁), Stmt.write a₁ Dir.right) := by
    have e0' : e.symm 0 = 0 := e.symm_apply_eq.mpr e0.symm
    cases d₁ <;> simp [N, first, e0', turn, mirror]
  have hfirstP : P 0 0 = some (some (e q₁), Stmt.write a₁ Dir.right) :=
    (retain 0 0 ⟨0, positive, Tape.mk₁ [], rfl, rfl⟩).trans hfirstN
  have horderP : ∀ j ≤ k, ∀ r (T : Tape (Fin 2)),
      P.multiStep (Machine.init []) j = some ⟨some r, T⟩ →
      ∀ s < r, ∃ i < j, ∃ V : Tape (Fin 2),
        P.multiStep (Machine.init []) i = some ⟨some s, V⟩ := by
    intro j hj r T atJ s hsr
    have atN := (replay j hj).symm.trans atJ
    have hs := stateTrace j
    rw [atN] at hs
    have hs' : (state j).map e = some r := hs.symm
    obtain ⟨old, hold, eqOld⟩ := Option.map_eq_some_iff.mp hs'
    subst r
    obtain ⟨i, hi, hiState⟩ := ordered j hj old hold s hsr
    obtain ⟨V, hiN⟩ := stateRun hiState
    exact ⟨i, hi, V, by simpa using (replay i (hi.le.trans hj)).trans hiN⟩
  have hq1_01 : e q₁ = 0 ∨ e q₁ = 1 := by
    have at1 : P.multiStep (Machine.init []) 1 =
        some ⟨some (e q₁), ((Tape.mk₁ []).write a₁).move Dir.right⟩ := by
      change (P 0 0).map (fun (s, act) =>
        (⟨s, ((Tape.mk₁ []).write act.symbol).move act.dir⟩ : Cfg (Fin 2) (Fin 4))) = _
      rw [hfirstP]
      rfl
    by_contra hne
    have hgt : (1 : Fin 4) < e q₁ := by
      have h0 : e q₁ ≠ 0 := fun h => hne (Or.inl h)
      have h1 : e q₁ ≠ 1 := fun h => hne (Or.inr h)
      omega
    obtain ⟨i, hi, V, atI⟩ := horderP 1 (by decide) (e q₁) _ at1 1 hgt
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Machine.multiStep_zero] at atI
    simp [Machine.init] at atI
  apply extend P M e mirror e0 agrees
  exact cert P ⟨e q₁, a₁, hq1_01, hfirstP⟩ ⟨e q, U, (replay k le_rfl).trans atK'⟩ used horderP

end OMA.R_Constant14_c14_ge_5_R1_H3_R1
