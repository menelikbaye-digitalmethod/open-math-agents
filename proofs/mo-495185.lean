import OMAStatements.S_mo_495185

open OMA.S_mo_495185

namespace SineCurvePair

lemma denom {a : ℝ × ℝ} (ha : a ∈ X) : 0 < max (1-a.1) a.2 := by
  rcases ha with ha | ha
  · exact (sub_pos.mpr ha.2.1).trans_le (le_max_left _ _)
  · obtain rfl : a = (1,1) := ha
    norm_num

lemma r_mem {t : ℝ} (ht : 1 ≤ t) : r t ∈ X := by
  left
  have hp : 0 < t := by linarith
  change 0 ≤ 1-t⁻¹ ∧ 1-t⁻¹ < 1 ∧ Real.sin (Real.pi*t) = Real.sin (Real.pi/(1-(1-t⁻¹)))
  refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ ht), by linarith [inv_pos.mpr hp], ?_⟩
  simp [div_eq_mul_inv]

lemma r_cont {t : ℝ} (ht : t ≠ 0) : ContinuousAt r t :=
  ((continuousAt_const.sub (continuousAt_id.inv₀ ht)).prodMk
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)))

lemma g_cont {a : ℝ × ℝ} (ha : a ∈ X) : ContinuousAt g a :=
  ((continuousAt_const.sub continuous_fst.continuousAt).max
    continuous_snd.continuousAt).inv₀ (denom ha).ne'

lemma recovers {t : ℝ} (ht : 0 < t) (hs : Real.sin (Real.pi*t) ≤ 0) : g (r t) = t := by
  simp [r,g,max_eq_left (hs.trans (inv_pos.mpr ht).le)]

end SineCurvePair

open SineCurvePair in
theorem OMA.solution : type_of% @OMA.S_mo_495185.main := by
  have pos {a : ℝ × ℝ} (ha : a ∈ X) : 0 < g a := inv_pos.mpr (denom ha)
  constructor
  · intro z hz
    exact ⟨r_mem (by linarith [pos hz.1,pos hz.2]),r_mem (by linarith [pos hz.1,pos hz.2])⟩
  constructor
  · intro z hz
    let t := fun y : (ℝ × ℝ) × (ℝ × ℝ) => 1+g y.1+g y.2
    have hct : ContinuousAt t z := (continuousAt_const.add
      ((g_cont hz.1).comp continuous_fst.continuousAt)).add ((g_cont hz.2).comp continuous_snd.continuousAt)
    have ht : 0 < t z := by dsimp [t]; linarith [pos hz.1,pos hz.2]
    have hct' : ContinuousAt (fun y => t y+1) z := hct.add continuousAt_const
    have hout : ContinuousAt r ((fun y => t y+1) z) := r_cont (by dsimp; linarith)
    exact ((r_cont ht.ne').comp hct |>.prodMk (ContinuousAt.comp (f := fun y => t y+1) hout hct')).continuousWithinAt
  · intro z hz he
    let t := 1+g z.1+g z.2
    have ht : 0 < t := by dsimp [t]; linarith [pos hz.1,pos hz.2]
    have hl : r t = z.1 := congrArg Prod.fst he
    have hr : r (t+1) = z.2 := congrArg Prod.snd he
    by_cases hs : Real.sin (Real.pi*t) ≤ 0
    · have h := recovers ht hs
      rw [hl] at h
      dsimp [t] at h
      linarith [pos hz.2]
    · have hs' : Real.sin (Real.pi*(t+1)) ≤ 0 := by
        rw [mul_add,mul_one,Real.sin_add_pi]; linarith
      have h := recovers (by linarith : 0 < t+1) hs'
      rw [hr] at h
      dsimp [t] at h
      linarith [pos hz.1]
