import OMAStatements.S_mo_204541

open MvPolynomial OMA.S_mo_204541

private def leftPoint : Fin 1 → ℝ := fun _ ↦ -1
private def rightPoint : Fin 1 → ℝ := fun _ ↦ 1

private lemma no_jumps (p : Fin 1 → ℝ) : jumps 1 p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hs, hq, _⟩ := h
  rw [Fin.sum_univ_one] at hq
  rcases hs 0 with he | he | he <;> rw [he] at hq <;> norm_num at hq

private lemma sensitivity_zero (S T : Set (Fin 1 → ℝ)) : sensitivity 1 S T = 0 := by
  simp only [sensitivity, no_jumps, Set.empty_inter, Set.ncard_empty]
  exact le_antisymm (ciSup_le' (fun _ ↦ le_rfl)) (Nat.zero_le _)

theorem OMA.solution : type_of% @OMA.S_mo_204541.main := by
  rintro ⟨c, hc, h⟩
  let S : Set (Fin 1 → ℝ) := {leftPoint}
  let T : Set (Fin 1 → ℝ) := {rightPoint}
  let F : MvPolynomial (Fin 1) ℝ := X 0
  let G : MvPolynomial (Fin 1) ℝ := X 0 + C 1
  have hp : S ∪ T = cube 1 1 := by
    ext p
    change (p = leftPoint ∨ p = rightPoint) ↔ ∀ i, p i = -1 ∨ p i = 1
    rw [Fin.forall_fin_one]
    constructor
    · rintro (rfl | rfl) <;> simp [leftPoint, rightPoint]
    · rintro (h | h)
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
  have hd : Disjoint S T := by
    apply Set.disjoint_singleton.mpr
    intro h
    have := congrFun h 0
    norm_num [leftPoint, rightPoint] at this
  have hf : fits (-1) 2 S T F G := by
    norm_num [fits, S, T, F, G, leftPoint, rightPoint]
  have hF : F.totalDegree = 1 := totalDegree_X 0
  have hG : G.totalDegree = 1 := by
    dsimp [G]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X]
    simp [totalDegree_X]
  have hm : ∀ F' G', fits (-1) 2 S T F' G' →
      F.totalDegree ≤ F'.totalDegree ∧ G.totalDegree ≤ G'.totalDegree := by
    intro F' G' ⟨hl, hr⟩
    rw [hF, hG]
    have hl' := hl leftPoint (Set.mem_singleton _)
    have hr' := hr rightPoint (Set.mem_singleton _)
    constructor
    · by_contra! hf'
      have hconst := totalDegree_eq_zero_iff_eq_C.mp (by omega : F'.totalDegree = 0)
      rw [hconst] at hl' hr'
      exact hr'.1 (by simpa using hl'.1)
    · by_contra! hg'
      have hconst := totalDegree_eq_zero_iff_eq_C.mp (by omega : G'.totalDegree = 0)
      rw [hconst] at hl' hr'
      exact hl'.2 (by simpa using hr'.2)
  have hu := h 1 1 (-1) 2 S T F G (by norm_num) (by norm_num) hd hp hf hm
  simp [hF, hG, sensitivity_zero, Real.zero_rpow (by linarith : c ≠ 0)] at hu
  linarith
