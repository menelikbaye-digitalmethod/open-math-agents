import OMAStatements.S_mo_188619
import Mathlib

open OMA.S_mo_188619

theorem OMA.solution : type_of% @OMA.S_mo_188619.main := by
  have fn (t : ℚ) : (rationalStereographic (some t)).1 ≠ -1 := fun h => by
    have := (div_eq_iff (by positivity : (1 + t ^ 2 : ℚ) ≠ 0)).1 h; linarith
  refine ⟨fun ⟨x, y⟩ => ⟨fun h => ?_, fun ⟨t, ht, _⟩ => ?_⟩, fun t => ?_⟩
  · by_cases hx : x = -1
    · subst hx; obtain rfl : y = 0 := by nlinarith
      exact ⟨none, rfl, fun | none, _ => rfl | some t, ht => (fn t (congrArg Prod.fst ht)).elim⟩
    · have hn : 1 + x ≠ 0 := fun e => hx (by linarith)
      have ha : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by rw [div_pow]; field_simp; linear_combination h
      have hb : 1 - (y / (1 + x)) ^ 2 = 2 * x / (1 + x) := by rw [div_pow]; field_simp; linear_combination -h
      refine ⟨some (y / (1 + x)), Prod.ext (by change _ / _ = x; rw [ha, hb]; field_simp) (by change _ / _ = y; rw [ha]; field_simp), ?_⟩
      rintro (_ | t) ht
      · exact (hx (congrArg Prod.fst ht).symm).elim
      · refine congrArg some ?_
        have hd : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
        have hr : (rationalStereographic (some t)).2 / (1 + (rationalStereographic (some t)).1) = t := by
          dsimp [rationalStereographic]; rw [show 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) by field_simp; ring]; field_simp
        simpa [ht] using hr.symm
  · dsimp only at ht; rw [← ht]; cases t with
    | none => norm_num [rationalStereographic]
    | some t => have : (1 + t ^ 2 : ℚ) ≠ 0 := (by positivity); simp only [rationalStereographic]; field_simp; ring
  · cases t with
    | none => exact ⟨Complex.I_ne_zero, by simp [gaussianRepresentative, rationalStereographic, complexPoint]⟩
    | some t =>
      have hz : gaussianRepresentative (some t) ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num [gaussianRepresentative] at this
      refine ⟨hz, (eq_div_iff (by simpa using hz)).2 ?_⟩
      rw [show star (gaussianRepresentative (some t)) = 1 - (t : ℂ) * Complex.I by simp [gaussianRepresentative, sub_eq_add_neg, mul_comm]]
      have hd : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
      apply Complex.ext <;> simp only [complexPoint, rationalStereographic, gaussianRepresentative,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;>
        push_cast <;> field_simp <;> ring
