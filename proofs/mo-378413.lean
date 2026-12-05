import OMAStatements.S_mo_378413
import Mathlib

open Set Metric

private abbrev P := EuclideanSpace ℝ (Fin 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378413.main) := by
  intro h
  let A : Set P := {x | ‖x‖ ∈ Ioo (1 : ℝ) 2}
  let B := ball (0 : P) 1
  let U := A ∪ B
  let T := sphere (0 : P) 1
  let S : Set P := T ∪ sphere (0 : P) 2
  have hclA : closure A = {x : P | ‖x‖ ∈ Icc (1 : ℝ) 2} := by
    refine Subset.antisymm (closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      (isClosed_Icc.preimage continuous_norm)) fun x hx => ?_
    have hn : 0 < ‖x‖ := zero_lt_one.trans_le hx.1
    let f (t : ℝ) : P := (t / ‖x‖) • x
    have hf : Continuous f := (continuous_id.div_const _).smul continuous_const
    refine closure_mono (s := f '' Ioo 1 2) (by
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      change ‖(t / ‖x‖) • x‖ ∈ Ioo 1 2
      rwa [norm_smul, Real.norm_of_nonneg (div_nonneg ht0.le hn.le), div_mul_cancel₀ _ hn.ne'])
      (image_closure_subset_closure_image hf ⟨‖x‖, by rwa [closure_Ioo (by norm_num)], by simp [f, hn.ne']⟩)
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  have hU : IsOpen U := hA.union isOpen_ball
  have hAb : Bornology.IsBounded A := (isBounded_ball (x := (0 : P)) (r := 2)).subset fun x hx => by
    simpa [mem_ball, dist_zero_right] using hx.2
  have hfA : frontier A = S := by
    rw [frontier, hA.interior_eq, hclA]; ext x
    simp [A, S, T]
    generalize ‖x‖ = r; grind
  have hfU : frontier U = S := by
    rw [frontier, hU.interior_eq, closure_union, hclA, closure_ball _ one_ne_zero]; ext x
    simp [U, A, B, S, T]
    generalize ‖x‖ = r; grind
  have hlpc : LocallyPathConnectedSpace S := by
    let _ : LocallyPathConnectedSpace T := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) T
    let _ : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let f : T ⊕ T → S := Sum.elim (fun x => ⟨x, Or.inl x.2⟩) fun x => ⟨(2 : ℝ) • (x : P), Or.inr <| by
      have hx : ‖(x : P)‖ = 1 := by simp [T] at x; simpa using x.2
      simp [norm_smul, hx]⟩
    have hf : Continuous f := (continuous_subtype_val.subtype_mk _).sumElim
      ((continuous_subtype_val.const_smul (2 : ℝ)).subtype_mk _)
    refine (hf.isClosedMap.isQuotientMap hf fun ⟨x, hx⟩ => hx.elim (fun h1 => ⟨.inl ⟨x, h1⟩, rfl⟩)
      fun h2 => ⟨.inr ⟨(2⁻¹ : ℝ) • x, ?_⟩, Subtype.ext (by simp [f, smul_smul])⟩).locallyPathConnectedSpace
    have hx2 : ‖x‖ = 2 := by simpa using h2
    simp [T, norm_smul, hx2]
  have he := h A U hA hU hAb (hAb.union isBounded_ball) (hfA.trans hfU.symm) (hfA.symm ▸ hlpc)
  have hz : (0 : P) ∈ U := Or.inr (by simp [B])
  rw [← he] at hz; simp [A] at hz; linarith
