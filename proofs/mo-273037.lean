import OMAStatements.S_mo_273037

-- Counterexample on `[2]`: the complete relation is critical, but its proper
-- sub-relation `i ≤ j` is not, since the identity relation has the same rank.

namespace OMA.P_mo_273037

open OMA.S_mo_273037

/-- A reflexive relation on `[2]` missing an off-diagonal pair has rank `2`. -/
lemma rk_eq_two (S : Fin 2 → Fin 2 → Prop) (hr : ∀ i, S i i) (hS : ¬ S 0 1 ∨ ¬ S 1 0) :
    rk S = 2 := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, M i i ≠ 0) →
      (∀ i j, ¬ S i j → M i j = 0) → M.rank = 2 := by
    intro M hd hz
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      rcases hS with h | h
      · rw [hz 0 1 h, zero_mul, sub_zero]
        exact mul_ne_zero (hd 0) (hd 1)
      · rw [hz 1 0 h, mul_zero, sub_zero]
        exact mul_ne_zero (hd 0) (hd 1)
    have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    rw [Matrix.rank_of_isUnit M hu, Fintype.card_fin]
  have hmem : 2 ∈ {r | ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, M i i ≠ 0) ∧ (∀ i j, ¬ S i j → M i j = 0) ∧ M.rank = r} := by
    refine ⟨1, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i j hij
      by_cases h : i = j
      · subst h
        exact absurd (hr i) hij
      · simp [Matrix.one_apply_ne h]
    · exact key 1 (by intro i; simp) (by
        intro i j hij
        by_cases h : i = j
        · subst h
          exact absurd (hr i) hij
        · simp [Matrix.one_apply_ne h])
  unfold rk
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨2, hmem⟩
  rintro r ⟨M, hd, hz, rfl⟩
  exact (key M hd hz).ge

lemma rk_top_le : rk (fun _ _ : Fin 2 => True) ≤ 1 := by
  unfold rk
  refine le_trans (Nat.sInf_le ⟨Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1), ?_, ?_, rfl⟩) ?_
  · intro i; simp [Matrix.vecMulVec_apply]
  · intro i j h; exact absurd trivial h
  · exact Matrix.rank_vecMulVec_le _ _

end OMA.P_mo_273037

open OMA.S_mo_273037 OMA.P_mo_273037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273037.main) := by
  intro h
  have hcrit : Critical (fun _ _ : Fin 2 => True) := by
    refine ⟨fun _ => trivial, ?_⟩
    rintro S ⟨hrefl, -, i, j, -, hij⟩
    have hS : ¬ S 0 1 ∨ ¬ S 1 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [rk_eq_two S hrefl hS]
    have := rk_top_le
    omega
  have hsub : ProperSub (fun i j : Fin 2 => i ≤ j) (fun _ _ => True) :=
    ⟨fun i => le_refl i, fun _ _ _ => trivial, 1, 0, trivial, by decide⟩
  obtain ⟨-, hS⟩ := h 2 _ _ hcrit hsub
  have hid : ProperSub (fun i j : Fin 2 => i = j) (fun i j => i ≤ j) :=
    ⟨fun i => rfl, fun i j h => h ▸ le_refl i, 0, 1, by decide, by decide⟩
  have := hS _ hid
  rw [rk_eq_two _ (fun i => le_refl i) (Or.inr (by decide)),
    rk_eq_two _ (fun i => rfl) (Or.inl (by decide))] at this
  omega
