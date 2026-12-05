import OMAReductions.R_wpc_smale_6_central_configurations_R1

/-!
# Smale's 6th problem for at most two bodies

Proves `wpc-smale-6-central-configurations.R1.H1`: every collision-free configuration
`q : Fin n → ℂ` with `n ≤ 2` is an affine image `q i = a * p i + b` (`a ≠ 0`) of the
single configuration `p i = ((i : ℕ) : ℂ)` (taking `a = 1` for `n ≤ 1` and
`a = q 1 - q 0 ≠ 0` for `n = 2`).
-/

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1.H1 := by
  intro n m _ hn
  refine ⟨{fun i : Fin n ↦ ((i : ℕ) : ℂ)},
    fun q hq ↦ ⟨fun i ↦ ((i : ℕ) : ℂ), Finset.mem_singleton_self _, ?_⟩⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact ⟨1, 0, one_ne_zero, fun i ↦ Fin.elim0 i⟩
  · refine ⟨1, q 0, one_ne_zero, fun i ↦ ?_⟩
    fin_cases i
    simp
  · have hne : q 1 - q 0 ≠ 0 := by
      refine sub_ne_zero.mpr fun h ↦ ?_
      have hval := congrArg Fin.val (hq.1 h)
      norm_num at hval
    refine ⟨q 1 - q 0, q 0, hne, fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp
