import OMAStatements.S_mo_497156
import Mathlib
open OMA.S_mo_497156
noncomputable section
namespace OrbitProof
abbrev C := PowerSeries.C (R := ℂ)
def g (c : ℂ) : M := !![1,0,0; t^2,1,0; C c*t^3,t^2,1]
private lemma gu (c : ℂ) : IsUnit (g c) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp [g]
private lemma separate {c d : ℂ} (B H : Mˣ) (hb : ∀ i j : Fin 3, j < i → (B : M) i j = 0)
    (eqn : (B : M) * (g d * D) = (g c * D) * (H : M)) : c = d := by
  let b : M := B
  let h : M := H
  have b10 : b 1 0 = 0 := hb 1 0 (by decide)
  have b20 : b 2 0 = 0 := hb 2 0 (by decide)
  have b21 : b 2 1 = 0 := hb 2 1 (by decide)
  have entry (i j : Fin 3) := congrArg (fun A : M => A i j) eqn
  change ∀ i j, (b * (g d * D)) i j = ((g c * D) * h) i j at entry
  have e10 := entry 1 0
  have e20 := entry 2 0
  have e01 := entry 0 1
  have e11 := entry 1 1
  have e21 := entry 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, g, D, b10,b20,b21] at e10 e20 e01 e11 e21
  have a : b 1 1*t^2 + (b 1 2*C d)*t^3 = h 0 0*t^2 + h 1 0*t^4 := by linear_combination e10
  have z : (b 2 2*C d)*t^3 = (h 0 0*C c)*t^3 + h 1 0*t^6 + h 2 0*t^8 := by linear_combination e20
  have f : h 0 1 = b 0 1*t^4 + b 0 2*t^6 := by linear_combination -e01
  rw [f] at e11 e21
  have p : b 1 1*t^4 + b 1 2*t^6 = b 0 1*t^6 + b 0 2*t^8 + h 1 1*t^4 := by linear_combination e11
  have q : b 2 2*t^6 = (C c*b 0 1)*t^7 + (C c*b 0 2)*t^9 + h 1 1*t^6 + h 2 1*t^8 := by linear_combination e21
  have aa := congrArg (PowerSeries.coeff 2) a
  have zz := congrArg (PowerSeries.coeff 3) z
  have pp := congrArg (PowerSeries.coeff 4) p
  have qq := congrArg (PowerSeries.coeff 6) q
  norm_num [t, PowerSeries.coeff_mul_X_pow', C, PowerSeries.coeff_mul_C] at aa zz pp qq
  have det := (Matrix.isUnit_iff_isUnit_det b).mp B.isUnit
  rw [Matrix.det_fin_three,b10,b20,b21] at det
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at det
  have nz := (PowerSeries.isUnit_iff_constantCoeff.mp det).ne_zero
  simp only [map_mul] at nz
  let k := PowerSeries.constantCoeff (R := ℂ)
  have same : k (h 0 0) = k (b 2 2) := aa.symm.trans (pp.trans qq.symm)
  have nz' : k (b 2 2) ≠ 0 := right_ne_zero_of_mul nz
  apply mul_left_cancel₀ nz'
  exact (congrArg (fun v : ℂ => v * c) same.symm).trans zz.symm
end OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_497156.main := by
  classical
  let F := fun c : ℂ => orbit (OrbitProof.g c * D)
  apply Set.Infinite.mono (s := Set.range F) _ (Set.infinite_range_of_injective ?_)
  · rintro _ ⟨c,rfl⟩
    exact ⟨(OrbitProof.gu c).unit, by simp [F]⟩
  · intro c d he
    have mem : OrbitProof.g c * D ∈ F c := ⟨1,1,by intro i j hij; simp [ne_of_gt hij], by simp⟩
    rw [he] at mem
    obtain ⟨B,V,hB,hm⟩ := mem
    apply OrbitProof.separate B V⁻¹ hB
    rw [hm, mul_assoc, Units.mul_inv, mul_one]
