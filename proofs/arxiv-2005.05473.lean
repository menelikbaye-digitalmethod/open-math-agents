import OMAStatements.S_arxiv_2005_05473
import Mathlib

open OMA.S_arxiv_2005_05473 WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing Polynomial

namespace FlexTangents

noncomputable def E : WeierstrassCurve.Affine ℂ := ⟨0,0,0,0,1⟩

noncomputable instance : E.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

lemma on_curve : E.Nonsingular 0 1 := by
  rw [← equation_iff_nonsingular,equation_iff]; norm_num [E]

noncomputable def T : E.Point := .some 0 1 on_curve

lemma twice_T : (2:ℕ) • T = -T := by
  classical
  rw [two_nsmul,T,Point.add_self_of_Y_ne (by norm_num [negY,E])]
  simp only [Point.neg_some,Point.some.injEq]
  norm_num [Affine.slope,negY,addX,addY,negAddY,E]

lemma order_T : addOrderOf T = 3 := by
  apply addOrderOf_eq_prime
  · rw [show 3 = 2+1 by decide,succ_nsmul,twice_T,neg_add_cancel]
  · exact Point.some_ne_zero on_curve

lemma cube_pair {R : Type*} [CommRing R] (x z c : R) (hc : IsUnit c)
    (rel : x^3 = z*(z+c)) :
    Ideal.span ({x,z}:Set R)^3 = Ideal.span ({z}:Set R) := by
  let I := Ideal.span ({x,z}:Set R)
  have hx : x ∈ I := Ideal.subset_span (by simp)
  have hz : z ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · have hx3 : z ∣ x*x*x := ⟨z+c,by simpa only [pow_succ,pow_zero,one_mul] using rel⟩
    simp only [Ideal.span_insert,pow_succ,pow_zero,one_mul,Ideal.sup_mul,Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    repeat' apply And.intro
    all_goals first | exact hx3 | solve_by_elim (maxDepth := 4) [dvd_rfl,dvd_mul_of_dvd_left,dvd_mul_of_dvd_right]
  · rw [Ideal.span_singleton_le_iff_mem]
    have h : c^2*z ∈ I^3 := by
      have eq : c^2*z = (c-z)*x^3 + z^3 := by rw [rel]; ring
      rw [eq]
      exact (I^3).add_mem ((I^3).mul_mem_left _ (Ideal.pow_mem_pow hx 3)) (Ideal.pow_mem_pow hz 3)
    obtain ⟨u,hu⟩ := hc.pow 2
    rw [←hu] at h
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using (I^3).mul_mem_left (↑u⁻¹:R) h

noncomputable abbrev x : E.CoordinateRing := mk E (C X)
noncomputable abbrev y : E.CoordinateRing := mk E X

lemma equation : x^3 = y^2-1 := by
  have h := @AdjoinRoot.mk_self ℂ[X] _ E.polynomial
  change mk E E.polynomial = 0 at h
  simp only [Affine.polynomial,E,map_zero,map_one,map_add,map_mul,map_pow,map_sub,zero_mul,
    add_zero,zero_add] at h
  change mk E (X^2 - ((C X)^3 + 1)) = 0 at h
  rw [map_sub, map_pow, map_add, map_pow, map_one] at h
  change y^2 - (x^3 + 1) = 0 at h
  linear_combination -h

lemma unit_two : IsUnit (2:E.CoordinateRing) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (algebraMap ℂ E.CoordinateRing)

lemma plus_ideal : pointIdeal T^3 = Ideal.span {y-1} := by
  have h := cube_pair x (y-1) 2 unit_two (by rw [equation]; ring)
  simpa [T,pointIdeal,XYIdeal,XClass,YClass,x,y] using h

lemma minus_ideal : pointIdeal (-T)^3 = Ideal.span {y+1} := by
  have h := cube_pair x (y+1) (-2) unit_two.neg (by rw [equation]; ring)
  rw [T,Point.neg_some]
  convert h using 1
  simp [negY,E,pointIdeal,XYIdeal,XClass,YClass,x,y]
  have heq : CoordinateRing.mk E (X+1) = y+1 := by rw [map_add, map_one]
  exact congrArg (fun k : E.CoordinateRing => Ideal.span ({x,k} : Set E.CoordinateRing)^3) heq

noncomputable def sections : Fin 3 → E.CoordinateRing := ![1,y-1,y+1]

end FlexTangents

open FlexTangents

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2005_05473.main) := by
  classical
  intro h
  have hi := h ℂ E 3 (by decide) (by norm_num) T order_T sections (by
    intro i
    fin_cases i
    · change Ideal.span {(1:E.CoordinateRing)} = pointIdeal (0 • T)^3
      simp [pointIdeal,Point.zero_def,← Ideal.one_eq_top]
    · change Ideal.span {y-1} = pointIdeal (1 • T)^3
      simpa using plus_ideal.symm
    · change Ideal.span {y+1} = pointIdeal (2 • T)^3
      rw [twice_T]; exact minus_ideal.symm)
  have hz := Fintype.linearIndependent_iff.mp hi (![2,1,-1] : Fin 3 → ℂ) (by
    simp [sections,Fin.sum_univ_succ,Algebra.smul_def] <;> rw [map_ofNat] <;> ring) 0
  norm_num at hz
