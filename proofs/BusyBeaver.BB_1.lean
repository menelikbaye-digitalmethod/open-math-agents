import FormalConjectures.Wikipedia.BusyBeaver

/-! The one-state bound follows directly from the halting witness. -/

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Left to Solve proof by MMexicann (PR #35665).
-- Earlier proofs: eitanteperman (PR #241) and Abubakar2105 (PR #14286).
open Turing BusyBeaver Machine

lemma OMA.runs {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : Machine Γ Λ)
    {a d} (h : M default default = some (some default, ⟨a, d⟩)) k :
    ∃ T, M.multiStep (init []) k = some ⟨some default, T⟩ ∧ T.head = default ∧
      (d = .left → T.left = .mk []) ∧ (d = .right → T.right = .mk []) := by
  induction k with
  | zero => exact ⟨_, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨T, e, hd, hl, hr⟩ := ih
    refine ⟨_, by simp [e, step, hd, h]; rfl, ?_⟩
    cases d <;> simp_all [Tape.write, Tape.move]

theorem OMA.solution : type_of% @BusyBeaver.BB_1 := by
  let M : Machine Bool Unit := fun _ _ => some (none, ⟨default, .right⟩)
  let C : Candidate 1 := ⟨Bool, Unit, inferInstance, rfl, inferInstance, inferInstance, rfl,
    inferInstance, M, (isHalting_iff_exists_haltsAt M).2 ⟨1, rfl⟩⟩
  unfold BB
  refine IsGreatest.csSup_eq ⟨⟨C, haltingNumber_def M 1 ⟨_, rfl⟩ rfl⟩, ?_⟩
  rintro N ⟨A, h⟩
  suffices H : A.M.HaltsAfter (init []) 1 by
    apply ENat.natCast_le_natCast.mp
    rw [← h]
    exact sInf_le ⟨1, H, rfl⟩
  rcases hr : A.M default default with _ | ⟨_ | q, a, d⟩
  iterate 2 simp [HaltsAfter, init, Tape.mk₁, Tape.mk₂, Tape.mk', step, hr]
  have := Fintype.card_le_one_iff_subsingleton.1 A.Λ_card.le
  obtain rfl := Subsingleton.elim q default
  obtain ⟨k, hk⟩ := (isHalting_iff_exists_haltsAt A.M).1 A.M_isHalting
  obtain ⟨_, e, -⟩ := runs A.M hr (k + 1)
  cases e.symm.trans hk
