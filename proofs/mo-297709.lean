import OMAStatements.S_mo_297709
import Mathlib
/-! Disproof: the rank-one matrix `v vᴴ` with `v = (1, 1/2)` is an extreme point (any PSD summand must kill `(1, -2)` and have top-left entry `1`), yet its `(1,1)` entry is `1/4`. -/
open Matrix ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297709.main) := by
  intro h
  have := h 2 (vecMulVec ![1,1/2] (star ![1,1/2])) (fun e => by simpa [vecMulVec_apply] using congr($e 0 0)) ⟨⟨posSemidef_vecMulVec_self_star _, fun i => by fin_cases i <;> norm_num [vecMulVec_apply]⟩, ?_⟩ 1
  · norm_num [vecMulVec_apply] at this
  rintro A hA B hB ⟨t,s,ht,hs,hts,e⟩
  have q := congr(star ![1,-2] ⬝ᵥ ($e *ᵥ ![1,-2]))
  simp only [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,vecMulVec_mulVec] at q
  have K := (hA.1.dotProduct_mulVec_zero_iff _).1 ((smul_eq_zero_iff_right ht.ne').1 ((add_eq_zero_iff_of_nonneg (smul_nonneg ht.le (hA.1.dotProduct_mulVec_nonneg _)) (smul_nonneg hs.le (hB.1.dotProduct_mulVec_nonneg _))).1 (q.trans (by norm_num [dotProduct,map_ofNat]))).1)
  have k := congrFun K 0
  have l := congrFun K 1
  have d := congr(($e 0 0).re)
  have H := congr($(hA.1.isHermitian) 0 1)
  have p := hA.1.diag_nonneg (i := 0)
  simp [mulVec,dotProduct,vecMulVec_apply] at k l d H
  have : (A 0 0).re = 1 := by nlinarith [hA.2 0, hB.2 0]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply,Complex.ext_iff,Complex.nonneg_iff] at * <;> constructor <;> linarith
