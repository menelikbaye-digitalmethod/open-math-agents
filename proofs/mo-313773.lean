import OMAStatements.S_mo_313773

/-! A quarter-turn has no invariant real line and permutes the two coordinate axes.
Michal gave the two-generator example in MathOverflow answer 313774. @marcusbuffett
formalized that example in commit c9ec41b7. -/

open OMA.S_mo_313773

private abbrev V := Fin 2 → ℝ
private noncomputable def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private lemma rotate (v : V) : J.mulVec v = ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma irreducible : IsIrreducible (fun _ : Fin 1 => J) := by
  intro L hbot htop hinv
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hj : J.mulVec v ∈ (L : Set V) := by
    rw [← hinv 0]
    exact ⟨v, hv, rfl⟩
  have hd : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    apply hne
    ext i
    fin_cases i
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
  apply htop
  rw [Submodule.eq_top_iff']
  intro w
  -- Expand (v₀² + v₁²) w in the orthogonal basis v, Jv.
  apply (L.smul_mem_iff hd).mp
  convert L.add_mem (L.smul_mem (w 0 * v 0 + w 1 * v 1) hv)
      (L.smul_mem (w 1 * v 0 - w 0 * v 1) hj) using 1
  rw [rotate]
  ext i
  fin_cases i <;> simp <;> ring

private def axis (i : Fin 2) : Submodule ℝ V := LinearMap.ker (LinearMap.proj i)

private lemma proper_axis (i : Fin 2) : axis i ≠ ⊥ ∧ axis i ≠ ⊤ := by
  constructor
  · intro h
    have hv : Pi.single (1 - i) (1 : ℝ) ∈ axis i := by
      fin_cases i <;> simp [axis]
    rw [h, Submodule.mem_bot] at hv
    simpa using congrFun hv (1 - i)
  · intro h
    have hv : Pi.single i (1 : ℝ) ∈ axis i := h ▸ Submodule.mem_top
    simp [axis] at hv

theorem OMA.solution : type_of% @OMA.S_mo_313773.main := by
  classical
  refine ⟨1, 2, fun _ => J, ?_, irreducible, ?_⟩
  · intro i
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [J, Matrix.det_fin_two]
  · intro h
    apply h {axis 0, axis 1} (by simp)
    · intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl <;> exact proper_axis _
    · have axes : (⋃ L ∈ ({axis 0, axis 1} : Finset (Submodule ℝ V)), (L : Set V)) =
          {v | v 0 = 0 ∨ v 1 = 0} := by
        ext v
        simp [axis]
      rw [axes]
      intro i
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        change J.mulVec w 0 = 0 ∨ J.mulVec w 1 = 0
        rw [rotate]
        simpa [or_comm] using hw
      · intro hv
        refine ⟨![v 1, -v 0], ?_, ?_⟩
        · simpa [or_comm] using hv
        · rw [rotate]
          ext j
          fin_cases j <;> simp
