import OMAStatements.S_mo_413150

namespace OMA.P_mo_413150

open MeasureTheory Set

/-- The quarter of `[0, 1]` containing `x` (half-open cells, the last one closed). -/
noncomputable def cell (x : ℝ) : Fin 4 :=
  if x < 1 / 4 then 0 else if x < 1 / 2 then 1 else if x < 3 / 4 then 2 else 3

theorem cell_measurable : Measurable cell := by
  unfold cell
  refine Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

/-- The step function of the answer, on cells: `+1` when (`y < 1/4`, `max x z < 1/4`),
(`y < 1/2`, `max x z < 1/2`), (`y < 3/4`, `min x z < 1/2`) or (`min x z < 3/4`). -/
def FZ (x y z : Fin 4) : ℤ :=
  if y = 0 then (if max x z < 1 then 1 else -1)
  else if y = 1 then (if max x z < 2 then 1 else -1)
  else if y = 2 then (if min x z < 2 then 1 else -1)
  else (if min x z < 3 then 1 else -1)

def G (k : Fin 5 → Fin 4) : ℤ :=
  FZ (k 0) (k 1) (k 2) * FZ (k 1) (k 2) (k 3) + FZ (k 0) (k 1) (k 2) * FZ (k 2) (k 3) (k 4)

theorem sum_G : ∑ k, G k = -376 := by decide +kernel

theorem FZ_pm : ∀ x y z, FZ x y z = 1 ∨ FZ x y z = -1 := by decide

theorem FZ_symm : ∀ x y z, FZ x y z = FZ z y x := by decide

noncomputable def f (x y z : ℝ) : ℝ := (FZ (cell x) (cell y) (cell z) : ℝ)

theorem cell_pre (i : Fin 4) :
    cell ⁻¹' {i} ∩ Ico (0 : ℝ) 1 = Ico ((i : ℝ) / 4) ((i : ℝ) / 4 + 1 / 4) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ico, cell]
  constructor
  · rintro ⟨hc, h0, h1⟩
    split_ifs at hc with ha hb hc' <;> subst hc <;> norm_num <;> constructor <;> linarith
  · rintro ⟨h0, h1⟩
    have hi : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi0 : (0 : ℝ) ≤ i := by positivity
    refine ⟨?_, by linarith, by linarith⟩
    fin_cases i
    · norm_num at h0 h1; rw [if_pos (by linarith)]; rfl
    · norm_num at h0 h1; rw [if_neg (by linarith), if_pos (by linarith)]; rfl
    · norm_num at h0 h1; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; rfl
    · norm_num at h0 h1; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; rfl

theorem vol_cell (i : Fin 4) : volume (cell ⁻¹' {i} ∩ Ico (0 : ℝ) 1) = ENNReal.ofReal (1 / 4) := by
  rw [cell_pre, Real.volume_Ico]
  ring_nf

noncomputable def cellv (v : Fin 5 → ℝ) : Fin 5 → Fin 4 := fun i => cell (v i)

theorem cellv_measurable : Measurable cellv :=
  measurable_pi_lambda _ fun i => cell_measurable.comp (measurable_pi_apply i)

theorem value :
    ∫ v in univ.pi (fun _ : Fin 5 => Icc (0 : ℝ) 1),
      (f (v 0) (v 1) (v 2) * f (v 1) (v 2) (v 3) + f (v 0) (v 1) (v 2) * f (v 2) (v 3) (v 4))
      = -376 / 1024 := by
  have hfun : (fun v : Fin 5 → ℝ =>
      f (v 0) (v 1) (v 2) * f (v 1) (v 2) (v 3) + f (v 0) (v 1) (v 2) * f (v 2) (v 3) (v 4))
      = fun v => ((G (cellv v) : ℤ) : ℝ) := by
    funext v; simp only [f, G, cellv]; push_cast; rfl
  rw [hfun]
  rw [← setIntegral_congr_set (μ := volume)
    (Measure.pi_Ico_ae_eq_pi_Icc (μ := fun _ : Fin 5 => (volume : Measure ℝ)))]
  set Q' := univ.pi (fun _ : Fin 5 => Ico (0 : ℝ) 1)
  have hQ' : volume Q' ≠ ⊤ := by
    rw [volume_pi_pi]; simp
  have : IsFiniteMeasure (volume.restrict Q') := isFiniteMeasure_restrict.mpr hQ'
  rw [← integral_map (f := fun k => ((G k : ℤ) : ℝ)) cellv_measurable.aemeasurable
    (Measurable.aestronglyMeasurable (measurable_of_finite _))]
  rw [integral_fintype Integrable.of_finite]
  have hmeas : ∀ k : Fin 5 → Fin 4,
      (Measure.map cellv (volume.restrict Q')).real {k} = 1 / 1024 := by
    intro k
    rw [measureReal_def, Measure.map_apply cellv_measurable (measurableSet_singleton k),
      Measure.restrict_apply (cellv_measurable (measurableSet_singleton k))]
    have hset : cellv ⁻¹' {k} ∩ Q' = univ.pi (fun i => cell ⁻¹' {k i} ∩ Ico (0 : ℝ) 1) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Q', mem_univ_pi, cellv,
        funext_iff]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
      · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    rw [hset, volume_pi_pi]
    simp only [vol_cell, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  simp only [hmeas, smul_eq_mul]
  rw [← Finset.mul_sum]
  have : (∑ k : Fin 5 → Fin 4, ((G k : ℤ) : ℝ)) = -376 := by
    rw [← Int.cast_sum, sum_G]; norm_num
  rw [this]; norm_num

end OMA.P_mo_413150

open OMA.P_mo_413150 in
theorem OMA.solution : type_of% @OMA.S_mo_413150.main := by
  intro h
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) := by
    have h3 : Measurable (fun p : ℝ × ℝ × ℝ => (cell p.1, cell p.2.1, cell p.2.2)) :=
      (cell_measurable.comp measurable_fst).prodMk
        ((cell_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          (cell_measurable.comp (measurable_snd.comp measurable_snd)))
    exact (measurable_of_finite (fun q : Fin 4 × Fin 4 × Fin 4 =>
      ((FZ q.1 q.2.1 q.2.2 : ℤ) : ℝ))).comp h3
  have hpm : ∀ x y z, f x y z = 1 ∨ f x y z = -1 := by
    intro x y z
    rcases FZ_pm (cell x) (cell y) (cell z) with h1 | h1 <;> simp [f, h1]
  have hs : ∀ x y z, f x y z = f z y x := by
    intro x y z; simp only [f]; rw [FZ_symm]
  have := h f hm hpm hs
  rw [value] at this
  norm_num at this
