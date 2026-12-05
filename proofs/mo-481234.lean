import OMAStatements.S_mo_481234
import Mathlib

open MeasureTheory Set OMA.S_mo_481234
open scoped ENNReal

private lemma aff (a b l u l' u' : ℝ) (ha : a ≠ 0)
    (hi : (fun x => a * x + b) '' Icc l u = Icc l' u') :
    (volume.restrict (Icc l u)).map (fun x => a * x + b) =
      ENNReal.ofReal |a⁻¹| • volume.restrict (Icc l' u') := by
  let f (x : ℝ) := a * x + b
  have hf : Measurable f := (measurable_const.mul measurable_id).add measurable_const
  have hinj : Function.Injective f := fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)
  have hv : (volume : Measure ℝ).map f = ENNReal.ofReal |a⁻¹| • volume := by
    have hfg : f = (fun x => a * x) ∘ (fun x => x + b / a) := by
      funext x; dsimp [f]; field_simp
    have hmul : Measurable fun x : ℝ => a * x := measurable_const.mul measurable_id
    have hadd : Measurable fun x : ℝ => x + b / a := measurable_id.add measurable_const
    rw [hfg, ← Measure.map_map hmul hadd, map_add_right_eq_self, Real.map_volume_mul_left ha]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.smul_apply,
    Measure.restrict_apply hs, ← Measure.smul_apply, ← hv,
    Measure.map_apply hf (hs.inter measurableSet_Icc), preimage_inter, ← hi, preimage_image_eq _ hinj]

theorem OMA.solution : type_of% @OMA.S_mo_481234.main := by
  let f (x : ℝ) : ℝ × ℝ × ℝ := (x, x + 1 / 2, -2 * x + 1)
  let g (x : ℝ) : ℝ × ℝ × ℝ := (x + 1 / 2, x, -2 * x + 1)
  let μ : Measure ℝ := volume.restrict (Icc 0 (1 / 2))
  let U : Measure ℝ := volume.restrict (Icc 0 1)
  let ν := μ.map f + μ.map g
  have hp1 : Measurable fun x : ℝ => x + 1 / 2 := measurable_id.add measurable_const
  have hp2 : Measurable fun x : ℝ => -2 * x + 1 := (measurable_const.mul measurable_id).add measurable_const
  have hf : Measurable f := measurable_id.prodMk (hp1.prodMk hp2)
  have hg : Measurable g := hp1.prodMk (measurable_id.prodMk hp2)
  have htr : μ.map (fun x => x + 1 / 2) = volume.restrict (Icc (1 / 2 : ℝ) 1) := by
    have h := aff 1 (1 / 2) 0 (1 / 2) (1 / 2) 1 one_ne_zero <| by
      ext y; refine ⟨?_, fun ⟨h1, h2⟩ => ⟨y - 1 / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    simpa [μ] using h
  have href : μ.map (fun x => -2 * x + 1) = ENNReal.ofReal (1 / 2) • U := by
    convert aff (-2) 1 0 (1 / 2) 0 1 (by norm_num) (by
      ext y; refine ⟨?_, fun ⟨h1, h2⟩ => ⟨(1 - y) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩) using 2
    norm_num
  have hsp : μ + volume.restrict (Icc (1 / 2 : ℝ) 1) = U := by
    have hd : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
      disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1
    have h := Measure.restrict_union (μ := (volume : Measure ℝ)) hd measurableSet_Ioc
    rwa [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num), restrict_Ioc_eq_restrict_Icc, eq_comm] at h
  have h1 : ν.map (·.1) = U := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hf,
      Measure.map_map measurable_fst hg]
    exact (congrArg₂ (· + ·) (Measure.map_id) htr).trans hsp
  have h2 : ν.map (·.2.1) = U := by
    have hm : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_fst.comp measurable_snd
    rw [Measure.map_add _ _ hm, Measure.map_map hm hf, Measure.map_map hm hg]
    exact (add_comm _ _).trans ((congrArg₂ (· + ·) (Measure.map_id) htr).trans hsp)
  have h3 : ν.map (·.2.2) = U := by
    have hm : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.comp measurable_snd
    rw [Measure.map_add _ _ hm, Measure.map_map hm hf, Measure.map_map hm hg]
    change μ.map (fun x => -2 * x + 1) + μ.map (fun x => -2 * x + 1) = U
    rw [href, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num [U]
  have hs : MeasurableSet S :=
    (measurable_fst measurableSet_Icc).inter <|
      ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter <|
        ((measurable_snd.comp measurable_snd) measurableSet_Icc).inter <|
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)).measurable (measurableSet_singleton _)
  have hsup (h : ℝ → ℝ × ℝ × ℝ) (hm : Measurable h) (hr : ∀ x ∈ Icc (0 : ℝ) (1 / 2), h x ∈ S) :
      μ.map h Sᶜ = 0 := by
    rw [Measure.map_apply hm hs.compl, Measure.restrict_apply (hm hs.compl)]
    have he : h ⁻¹' Sᶜ ∩ Icc 0 (1 / 2) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 (hr x hx.2)
    rw [he, measure_empty]
  refine ⟨ν, ⟨?_⟩, ?_, h1, h2, h3⟩
  · have hm := congrArg (· univ) h1
    rw [Measure.map_apply measurable_fst .univ, preimage_univ] at hm
    simpa [U, Measure.restrict_apply_univ, Real.volume_Icc] using hm
  · rw [Measure.add_apply, hsup f hf, hsup g hg, zero_add]
    · rintro x ⟨h0, h5⟩; dsimp [g, S]
      exact ⟨⟨by linarith, by linarith⟩, ⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro x ⟨h0, h5⟩; dsimp [f, S]
      exact ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩
