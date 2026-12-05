import OMAStatements.S_mo_269036

open Filter Topology OMA.S_mo_269036

theorem OMA.solution : type_of% @OMA.S_mo_269036.main := by
  intro s hs hs₁
  let w (i : ℕ) : ℝ := if i = 0 then s else 1
  let P (i j : ℕ) : ℝ := if j = i + 1 then w i else 0
  have hw (i : ℕ) : w i ≤ 1 := by
    by_cases h : i = 0 <;> simp [w, h, hs₁]
  -- After the first transition the chain moves deterministically forever.
  have surv (n : ℕ) : survive P (n+1) = w := by
    induction n with
    | zero => funext i; simp [survive, P]
    | succ n ih =>
      funext i
      rw [survive, ih]
      simp [P, ite_mul]
      simp [w]
  have sup (n : ℕ) : sSup (Set.range (survive P n)) = 1 := by
    cases n with
    | zero => simp [survive, Set.range_const]
    | succ n =>
      rw [surv]
      apply IsGreatest.csSup_eq
      exact ⟨⟨1, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hw i⟩
  refine ⟨P, ?_, ?_, ?_, ?_, sup, ?_⟩
  · intro i j
    simp [P, w, hs, apply_ite]
  · intro i j hj
    simp [P, show j ≠ i + 1 by omega]
  · intro i
    exact ⟨(hasSum_ite_eq (i+1) (w i)).summable, by simpa [P] using hw i⟩
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simp [surv, w]
  · simp [sup]
