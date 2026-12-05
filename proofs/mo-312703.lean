import OMAStatements.S_mo_312703
import Mathlib

open Set MeasureTheory
open OMA.S_mo_312703

theorem OMA.solution : type_of% @OMA.S_mo_312703.main := by
  intro H V G _ _ _ _ J D A hA U W h0 hc hd
  have symm : ∀ {u w v z : H}, Graph J D A u w → Graph J D A v z →
      inner ℝ w v = inner ℝ u z := by
    rintro u w v z ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    rw [hp, ← real_inner_comm (J p) z, hq]
    rw [hA, real_inner_comm]
  have rev (t s : ℝ) (hs : s < t) (h : H) :
      HasDerivAt (fun z => U (t-z) h) (-W (t-s) h) s := by
    simpa [Function.comp_def] using
      (hd (t-s) (sub_pos.mpr hs) h).1.scomp s ((hasDerivAt_id s).const_sub t)
  have revCont (b t : ℝ) (h : H) : ContinuousOn (fun s => U (t-s) h) (Icc b t) := by
    apply (hc h).comp (continuous_const.sub continuous_id).continuousOn
    intro s hs
    exact sub_nonneg.mpr hs.2
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h k
    rcases hr.eq_or_lt with rfl | hr
    · simp [h0]
    let f := fun s => inner ℝ (U s h) (U (r-s) k)
    have cf : ContinuousOn f (Icc 0 r) :=
      ((hc h).mono (fun _ hs => hs.1)).inner (revCont 0 r k)
    have df : ∀ s ∈ Ioo 0 r, HasDerivAt f 0 s := by
      intro s hs
      have aux := (hd s hs.1 h).1.inner ℝ (rev r s hs.2 k)
      simpa [f, inner_neg_right, symm (hd s hs.1 h).2 (hd (r-s) (sub_pos.mpr hs.2) k).2] using aux
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le cf df
      (intervalIntegrable_const (c := (0 : ℝ)))
    simpa [f, h0, sub_eq_zero] using he.symm
  · intro t s hs h k l hk
    have aux := (rev t s hs h).inner ℝ (hasDerivAt_const s k)
    simpa [inner_neg_left, symm (hd (t-s) (sub_pos.mpr hs) h).2 hk] using aux
  · intro b t hbt h φ φ' Lφ hb hφ htest hi
    let f := fun s => inner ℝ (U (t-s) h) (φ s)
    have cf : ContinuousOn f (Icc b t) := (revCont b t h).inner hφ
    have df : ∀ s ∈ Ioo b t, HasDerivAt f (-inner ℝ (U (t-s) h) (-φ' s + Lφ s)) s := by
      intro s hs
      have aux := (rev t s hs.2 h).inner ℝ (htest s hs).1
      simpa [f, inner_add_right, inner_neg_right, inner_neg_left,
        symm (hd (t-s) (sub_pos.mpr hs.2) h).2 (htest s hs).2, neg_add, add_comm] using aux
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbt.le cf df hi.neg
    simpa [f, hb, h0, intervalIntegral.integral_neg] using congrArg Neg.neg he
