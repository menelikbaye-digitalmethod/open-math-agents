import OMAStatements.S_mo_363166
import Mathlib
open OMA.S_mo_363166
private theorem inv_snd (x a : RatFunc ℚ) (hx : x ≠ 0) (u : Coh)
    (h : (show Coh from (x, a)) * u = 1) : u.snd = -a / x ^ 2 := by
  have hf : x * u.fst = 1 := congrArg TrivSqZeroExt.fst h
  have hs : x * u.snd + a * u.fst = 0 := congrArg TrivSqZeroExt.snd h
  apply (eq_div_iff (pow_ne_zero 2 hx)).2
  linear_combination x * hs - a * hf

theorem OMA.solution : type_of% @OMA.S_mo_363166.main := by
  intro n d w₁ w₂ am ap vm vp um up hm0 hp0 S E
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hm : equivIntegral vm um = -algebraMap ℚ (RatFunc ℚ) (vm * am) / RatFunc.X ^ 2 := by
    rw [equivIntegral, inv_snd _ _ hX _ hm0, map_mul]
    ring
  have hp : equivIntegral vp up = algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2 := by
    rw [equivIntegral, inv_snd _ _ (neg_ne_zero.mpr hX) _ hp0, map_mul]
    ring
  have he : (0 = S + equivIntegral vm um + equivIntegral vp up) ↔ S = E / RatFunc.X ^ 2 := by
    rw [hm, hp]
    dsimp [E]
    rw [map_sub, sub_div]
    constructor <;> intro h <;> linear_combination -h
  exact ⟨hm, hp, he, fun h => by rw [he.mp h, div_eq_zero_iff]; simp [hX]⟩
