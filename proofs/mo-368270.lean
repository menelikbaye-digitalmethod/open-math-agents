import OMAStatements.S_mo_368270
import Mathlib
open OMA.S_mo_368270

theorem OMA.solution : type_of% @OMA.S_mo_368270.main := by
  constructor
  · intro n m B hB a c b d ha hc hb hd
    dsimp only
    constructor
    · intro t ht
      simp only [add_sub_cancel_left, penalty]
      exact ⟨Finset.sum_nonneg (fun i _ => le_max_right _ _), Finset.sum_le_sum (fun i _ => max_le (sub_le_self _ (mul_nonneg (hb i) ht)) (hd i))⟩
    · intro s t hs ht
      by_cases h : s ≤ t
      · simpa [max_eq_right h] using ht
      rw [max_eq_left (le_of_not_ge h)]
      refine ⟨hs.1, fun u hu => le_trans ?_ (ht.2 u hu)⟩
      apply add_le_add (hs.2 t ht.1)
      exact Finset.sum_le_sum (fun i _ => max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_of_not_ge h) (hb i)) _))
  · intro ε R he hr
    let w := ε / (1+R)
    have hw : 0 < w := div_pos he (by linarith)
    have heq : w*(1+R) = ε := div_mul_cancel₀ _ (by linarith)
    refine ⟨w/2,w,w*R,by positivity,hw,by nlinarith [mul_pos hw hr],mul_pos hw hr,by nlinarith,?_,?_⟩
    · intro t
      simp [price]
      constructor
      · rintro ⟨h,hu⟩
        specialize hu 0 le_rfl
        nlinarith
      · rintro rfl
        exact ⟨le_rfl,fun u hu => by simpa using mul_nonneg (show 0 ≤ w/2 by positivity) hu⟩
    · intro t
      simp [price]
      constructor
      · rintro ⟨ht,h⟩
        specialize h R hr.le
        simp at h
        rcases lt_trichotomy t R with hl|hh|hg
        · nlinarith [le_max_left (w*R-w*t) 0, mul_pos hw (sub_pos.mpr hl)]
        · exact hh
        · nlinarith [le_max_right (w*R-w*t) 0, mul_pos hw (sub_pos.mpr hg)]
      · intro ht
        subst t
        refine ⟨hr.le,fun u hu => ?_⟩
        simp
        rcases le_total u R with h|h
        · nlinarith [le_max_left (w*R-w*u) 0,mul_nonneg hw.le (sub_nonneg.mpr h)]
        · nlinarith [le_max_right (w*R-w*u) 0,mul_nonneg hw.le (sub_nonneg.mpr h)]
