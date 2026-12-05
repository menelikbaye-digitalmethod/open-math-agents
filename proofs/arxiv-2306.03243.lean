import OMAStatements.S_arxiv_2306_03243
import Mathlib

/-!
# A persistent mixed imitation and best-response trajectory never reaches equilibrium

A four-agent coordinating network with imitators and best-responders, an initial state and a
periodic activation sequence that activates every agent infinitely often produce a periodic
orbit none of whose states is an equilibrium.

Source of the Lean proof: the-omega-institute/trureturing, file
D5/S3/ConceptDynamics/DecisionValue/MixedImitationBestResponseCycle.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: metadata header removed, the definitions
taken from the statement file instead of being repeated, and a final bridge to the statement.
-/

open OMA.S_arxiv_2306_03243

namespace OMA.P_arxiv_2306_03243

private def graph (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))

private def kinds (i : Fin 4) : Bool := i != 1

private def payoffs (i : Fin 4) (s r : Bool) : ℝ :=
  (![1, 3, 4, 4] : Fin 4 → ℝ) i * (if s = false ∧ r = false then 1 else 0) +
  (![0, 2, 1, 3] : Fin 4 → ℝ) i * (if s = false ∧ r = true then 1 else 0) +
  (![0, 2, 0, 3] : Fin 4 → ℝ) i * (if s = true ∧ r = false then 1 else 0) +
  (![4, 3, 4, 4] : Fin 4 → ℝ) i * (if s = true ∧ r = true then 1 else 0)

private def orbit : Fin 8 → Fin 4 → Bool :=
  ![![true, false, true, true], ![true, false, true, false],
    ![true, true, true, false], ![true, true, false, false],
    ![false, true, false, false], ![false, true, false, true],
    ![false, false, false, true], ![false, false, true, true]]

private def activation (t : ℕ) : Fin 4 :=
  ![2, 0, 3, 1] (Fin.ofNat 4 t)

private theorem graph_symmetric : Symmetric graph := by
  intro i j h
  rcases h with ⟨hne, hgap⟩
  refine ⟨Ne.symm hne, ?_⟩
  rintro (⟨hzero, htwo⟩ | ⟨htwo, hzero⟩)
  · exact hgap (Or.inr ⟨htwo, hzero⟩)
  · exact hgap (Or.inl ⟨hzero, htwo⟩)

private theorem graph_irreflexive : Std.Irrefl graph := by
  refine ⟨?_⟩
  intro i h
  exact h.1 rfl

private theorem payoffs_coordination : ∀ i,
    max (payoffs i true false) (payoffs i false true) <
      min (payoffs i false false) (payoffs i true true) := by
  intro i
  fin_cases i <;> dsimp only [payoffs] <;> norm_num

private theorem activation_persistent : IsPersistent activation := by
  intro i t
  fin_cases i
  · refine ⟨4 * t + 1, by omega, ?_⟩
    dsimp only [activation, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t + 3, by omega, ?_⟩
    dsimp only [activation, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t, by omega, ?_⟩
    dsimp only [activation, Fin.ofNat]
    norm_num [Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨4 * t + 2, by omega, ?_⟩
    dsimp only [activation, Fin.ofNat]
    norm_num [Nat.add_mod, Nat.mul_mod, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem activation_period (t : ℕ) : activation (t + 8) = activation t := by
  unfold activation
  exact congrArg (![2, 0, 3, 1] : Fin 4 → Fin 4) (Fin.ext (Nat.add_mul_mod_self_left t 4 2))

private def scores : Fin 8 → Fin 4 → ℕ :=
  ![![4, 6, 4, 11], ![0, 7, 0, 10], ![4, 8, 4, 9], ![4, 7, 5, 10],
    ![1, 6, 5, 11], ![0, 7, 2, 10], ![1, 8, 5, 9], ![1, 7, 4, 10]]

private def alternative (r : Fin 8) (s : Bool) : ℕ :=
  (if s then (![9, 8, 8, 7, 6, 7, 7, 8] : Fin 8 → ℕ)
    else ![6, 7, 7, 8, 9, 8, 8, 7]) r

private theorem score_eq (r : Fin 8) (i : Fin 4) :
    utility graph payoffs (orbit r) i = (scores r i : ℝ) := by
  fin_cases r <;> fin_cases i <;> unfold utility
  all_goals simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals dsimp only [graph, payoffs, orbit, scores]
  all_goals norm_num [Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem alt_eq (r : Fin 8) (s : Bool) :
    utility graph payoffs (Function.update (orbit r) 1 s) 1 = (alternative r s : ℝ) := by
  fin_cases r <;> cases s <;> unfold utility
  all_goals rw [Finset.sum_filter]
  all_goals simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Function.update_apply]
  all_goals dsimp only [graph, payoffs, orbit, alternative]
  all_goals norm_num [Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private instance (i j : Fin 4) : Decidable (graph i j) := by
  unfold graph
  infer_instance

private def wins (r : Fin 8) (i : Fin 4) (s : Bool) : Bool :=
  decide (∃ j, graph i j ∧ orbit r j = s ∧ ∀ k, graph i k → scores r k ≤ scores r j)

private theorem wins_iff (r : Fin 8) (i : Fin 4) (s : Bool) :
    hasMaximizer graph payoffs (orbit r) i s ↔ wins r i s = true := by
  simp only [hasMaximizer, score_eq, Nat.cast_le, wins, decide_eq_true_eq]

private def nextState (r : Fin 8) (i : Fin 4) : Fin 4 → Bool :=
  Function.update (orbit r) i (if kinds i then
    if wins r i false then
      if wins r i true then orbit r i else false
    else if wins r i true then true else orbit r i
  else if alternative r false < alternative r true then true
    else if alternative r true < alternative r false then false else orbit r i)

private theorem step_eq (r : Fin 8) (i : Fin 4) :
    step graph kinds payoffs (orbit r) i = nextState r i := by
  by_cases h : i = 1
  · subst i
    simp [step, update, nextState, kinds, alt_eq]
  · have hk : kinds i = true := by simpa [kinds] using h
    simp only [step, update, nextState, hk, if_true, wins_iff]

private theorem first_two :
    step graph kinds payoffs (orbit 0) (activation 0) = orbit 0 ∧
    step graph kinds payoffs (orbit 0) (activation 1) = orbit 0 := by
  simp only [step_eq]
  decide

private theorem cycle_steps (r : Fin 8) :
    step graph kinds payoffs (orbit r) (activation (r.val + 2)) =
      orbit ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
  rw [step_eq]
  fin_cases r <;> decide

private theorem first_ten (t : ℕ) (ht : t ≤ 10) :
    traj graph kinds payoffs (orbit 0) activation t =
      if t < 2 then orbit 0 else orbit ⟨(t - 2) % 8, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨hzero, hone⟩ := first_two
  have h0 : step graph kinds payoffs (orbit 0) (activation 2) =
      orbit 1 := cycle_steps 0
  have h1 : step graph kinds payoffs (orbit 1) (activation 3) =
      orbit 2 := cycle_steps 1
  have h2 : step graph kinds payoffs (orbit 2) (activation 4) =
      orbit 3 := cycle_steps 2
  have h3 : step graph kinds payoffs (orbit 3) (activation 5) =
      orbit 4 := cycle_steps 3
  have h4 : step graph kinds payoffs (orbit 4) (activation 6) =
      orbit 5 := cycle_steps 4
  have h5 : step graph kinds payoffs (orbit 5) (activation 7) =
      orbit 6 := cycle_steps 5
  have h6 : step graph kinds payoffs (orbit 6) (activation 8) =
      orbit 7 := cycle_steps 6
  have h7 : step graph kinds payoffs (orbit 7) (activation 9) =
      orbit 0 := cycle_steps 7
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
      t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [traj]
  all_goals norm_num [hzero, hone, h0, h1, h2, h3, h4, h5, h6, h7] <;> rfl

private theorem trajectory_period (t : ℕ) (ht : 2 ≤ t) :
    traj graph kinds payoffs (orbit 0) activation (t + 8) =
      traj graph kinds payoffs (orbit 0) activation t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hsmall : t < 2
    · have heq : t = 1 := by omega
      subst t
      rw [first_ten 10 (by omega), first_ten 2 (by omega)]
      rfl
    · change step graph kinds payoffs
        (traj graph kinds payoffs (orbit 0) activation (t + 8)) (activation (t + 8)) =
          step graph kinds payoffs (traj graph kinds payoffs (orbit 0) activation t)
            (activation t)
      rw [activation_period]
      exact congrArg (fun x => traj._sunfold graph kinds payoffs x
        (fun _ => activation t) 1) (ih (by omega))

private theorem trajectory_reduce (t : ℕ) :
    traj graph kinds payoffs (orbit 0) activation (t + 2) =
      traj graph kinds payoffs (orbit 0) activation (t % 8 + 2) := by
  have hp : Function.Periodic
      (fun k => traj graph kinds payoffs (orbit 0) activation (k + 2)) 8 := by
    intro k
    exact trajectory_period (k + 2) (by omega)
  exact (hp.map_mod_nat t).symm

private theorem equilibrium_step {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (h : IsEquilibrium adj imitator pay x) (i : Fin n) :
    step adj imitator pay x i = x := by
  exact h (fun _ => i) 1

private theorem orbit_not_equilibrium (r : Fin 8) :
    ¬ IsEquilibrium graph kinds payoffs (orbit r) := by
  intro h
  have hfixed := equilibrium_step graph kinds payoffs (orbit r) h (activation (r.val + 2))
  have hmoved : orbit r ≠ orbit ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  exact hmoved (hfixed.symm.trans (cycle_steps r))

private theorem never_equilibrium (t : ℕ) :
    ¬ IsEquilibrium graph kinds payoffs (traj graph kinds payoffs (orbit 0) activation t) := by
  by_cases hsmall : t < 2
  · rw [first_ten t (by omega), if_pos hsmall]
    exact orbit_not_equilibrium 0
  · have heq : t = (t - 2) + 2 := by omega
    rw [heq, trajectory_reduce]
    rw [first_ten ((t - 2) % 8 + 2) (by omega), if_neg (by omega)]
    exact orbit_not_equilibrium _

/-- A four-agent network disproves equilibration under every persistent sequence. -/
theorem result : ¬ ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
      Symmetric adj → Std.Irrefl adj →
      ∀ (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ),
        (∀ i, max (pay i true false) (pay i false true) <
          min (pay i false false) (pay i true true)) →
        ∀ (x : Fin n → Bool) (a : ℕ → Fin n), IsPersistent a →
          ∃ t, IsEquilibrium adj imitator pay (traj adj imitator pay x a t) := by
  intro h
  obtain ⟨t, ht⟩ := h 4 graph graph_symmetric graph_irreflexive kinds payoffs
    payoffs_coordination (orbit 0) activation activation_persistent
  exact never_equilibrium t ht

end OMA.P_arxiv_2306_03243

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03243.main :=
  OMA.P_arxiv_2306_03243.result
