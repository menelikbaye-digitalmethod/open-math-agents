import OMAStatements.S_mo_446727
import Mathlib

open OMA.S_mo_446727

private theorem strictResidual (f : ℝ → ℝ) (x H : ℝ) (s : Set ℝ)
    (hf : AntitoneOn f s) (hH : 0 ≤ H) : StrictMonoOn (eulerRes f x H) s := by
  intro u hu v hv huv
  have hm := mul_le_mul_of_nonneg_left (hf hu hv huv.le) hH
  change u - x - H * f u < v - x - H * f v
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_446727.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    refine ⟨fun y : ℝ => y / H + 1, (continuous_id.div_const H).add continuous_const, 0, ?_⟩
    rintro ⟨y, hy⟩
    have hm : H * (y / H) = y := by field_simp
    unfold eulerRes at hy
    rw [mul_add, hm, mul_one] at hy
    linarith
  · intro f x a b H ha hb hH hc
    let A := H * f a / (a - x)
    let B := H * f b / (b - x)
    let D := max 1 (max A B)
    let h := H / D
    change 0 < h ∧ h ≤ H ∧ _
    have hD : 1 ≤ D := le_max_left ..
    have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have hAD : A ≤ D := (le_max_left A B).trans (le_max_right 1 _)
    have hBD : B ≤ D := (le_max_right A B).trans (le_max_right 1 _)
    have hh : 0 < h := div_pos hH hD0
    have hhD : h * D = H := div_mul_cancel₀ H hD0.ne'
    have hle : h ≤ H := by nlinarith [mul_le_mul_of_nonneg_left hD hh.le]
    have ha' : a - x < 0 := sub_neg.mpr ha
    have hb' : 0 < b - x := sub_pos.mpr hb
    have hmA : A * (a - x) = H * f a := div_mul_cancel₀ _ ha'.ne
    have hmB : B * (b - x) = H * f b := div_mul_cancel₀ _ hb'.ne'
    have eqA (k : ℝ) : k * A * (a - x) = (k * H) * f a := by rw [mul_assoc, hmA, ← mul_assoc]
    have eqB (k : ℝ) : k * B * (b - x) = (k * H) * f b := by rw [mul_assoc, hmB, ← mul_assoc]
    have hares (k : ℝ) : H * eulerRes f x k a = (H - k * A) * (a - x) := by
      unfold eulerRes
      rw [sub_mul, eqA]
      ring
    have hbres (k : ℝ) : H * eulerRes f x k b = (H - k * B) * (b - x) := by
      unfold eulerRes
      rw [sub_mul, eqB]
      ring
    have hra : eulerRes f x h a ≤ 0 := by
      have hp : 0 ≤ H - h * A := sub_nonneg.mpr (hhD ▸ mul_le_mul_of_nonneg_left hAD hh.le)
      have := mul_nonpos_of_nonneg_of_nonpos hp ha'.le
      rw [← hares] at this
      exact nonpos_of_mul_nonpos_right this hH
    have hrb : 0 ≤ eulerRes f x h b := by
      have hp : 0 ≤ H - h * B := sub_nonneg.mpr (hhD ▸ mul_le_mul_of_nonneg_left hBD hh.le)
      have := mul_nonneg hp hb'.le
      rw [← hbres] at this
      exact nonneg_of_mul_nonneg_right this hH
    have hab : a ≤ b := ha.le.trans hb.le
    have ham : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hbm : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hg : ContinuousOn (eulerRes f x h) (Set.Icc a b) :=
      (continuous_id.continuousOn.sub continuous_const.continuousOn).sub
        (continuous_const.continuousOn.mul hc)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hab hg (show 0 ∈ Set.Icc (eulerRes f x h a) (eulerRes f x h b) from ⟨hra, hrb⟩)
    have hcases : D = 1 ∨ D = A ∨ D = B := by
      rcases le_total (max A B) 1 with h1 | h1
      · exact Or.inl (max_eq_left h1)
      · rw [show D = max A B from max_eq_right h1]
        rcases le_total A B with hAB | hBA
        · exact Or.inr (Or.inr (max_eq_right hAB))
        · exact Or.inr (Or.inl (max_eq_left hBA))
    refine ⟨hh, hle, ?_, ?_⟩
    · rcases hcases with h1 | hA | hB
      · have he : adaptiveStep f x a b H = H := by change H / D = H; rw [h1, div_one]
        exact ⟨y, hy, hy0, by simp [he]⟩
      · have he : H - h * A = 0 := by rw [← hA, hhD, sub_self]
        have hi := hares h
        rw [he, zero_mul] at hi
        exact ⟨a, ham, (mul_eq_zero.mp hi).resolve_left hH.ne', by simp⟩
      · have he : H - h * B = 0 := by rw [← hB, hhD, sub_self]
        have hi := hbres h
        rw [he, zero_mul] at hi
        exact ⟨b, hbm, (mul_eq_zero.mp hi).resolve_left hH.ne', by simp⟩
    · intro hf
      refine ⟨⟨y, ⟨hy, hy0⟩, fun z hz => (strictResidual f x h _ hf hh.le).injOn hz.1 hy (hz.2.trans hy0.symm)⟩, ?_⟩
      intro k z hk hkH hz hz0
      have hm := (strictResidual f x k _ hf hk.le).monotoneOn
      have hka : eulerRes f x k a ≤ 0 := (hm ham hz hz.1).trans_eq hz0
      have hkb : 0 ≤ eulerRes f x k b := hz0.symm.trans_le (hm hz hbm hz.2)
      have hKA : k * A ≤ H := by
        have ht : (H - k * A) * (a - x) ≤ 0 := (hares k) ▸ mul_nonpos_of_nonneg_of_nonpos hH.le hka
        by_contra! hbad
        exact (not_lt_of_ge ht) (mul_pos_of_neg_of_neg (sub_neg.mpr hbad) ha')
      have hKB : k * B ≤ H := by
        have ht : 0 ≤ (H - k * B) * (b - x) := (hbres k) ▸ mul_nonneg hH.le hkb
        by_contra! hbad
        exact (not_lt_of_ge ht) (mul_neg_of_neg_of_pos (sub_neg.mpr hbad) hb')
      apply (le_div_iff₀ hD0).2
      rcases hcases with hd | hd | hd
      · simpa [hd] using hkH
      · simpa [hd] using hKA
      · simpa [hd] using hKB
  · intro f x H hc hf hH
    let g := eulerRes f x H
    have hg : Continuous g := (continuous_id.sub continuous_const).sub (continuous_const.mul hc)
    have hm : StrictMono g := fun _ _ huv => strictResidual f x H Set.univ (hf.antitoneOn _) hH.le (Set.mem_univ _) (Set.mem_univ _) huv
    let a := x - |H * f x|
    let b := x + |H * f x|
    have hax : a ≤ x := by dsimp [a]; linarith [abs_nonneg (H * f x)]
    have hxb : x ≤ b := by dsimp [b]; linarith [abs_nonneg (H * f x)]
    have ha : g a ≤ 0 := by
      have hh := mul_le_mul_of_nonneg_left (hf hax) hH.le
      change a - x - H * f a ≤ 0
      dsimp [a]
      linarith [neg_abs_le (H * f x)]
    have hb : 0 ≤ g b := by
      have hh := mul_le_mul_of_nonneg_left (hf hxb) hH.le
      change 0 ≤ b - x - H * f b
      dsimp [b]
      linarith [le_abs_self (H * f x)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (hax.trans hxb) hg.continuousOn (show 0 ∈ Set.Icc (g a) (g b) from ⟨ha, hb⟩)
    exact ⟨y, hy, fun z hz => hm.injective (hz.trans hy.symm)⟩
