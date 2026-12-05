import OMAStatements.S_mo_62581
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Homotopy.Lifting

open scoped Matrix

namespace OMA.S_mo_62581

/-- A map of the plane which agrees with the identity on the unit circle must hit zero.
If the map avoided zero, uniform continuity and the positive minimum of its modulus
on the closed disk would let us subdivide every radius into the same number of
steps, with the ratio of successive values within distance one of one.
Multiplying the principal square roots of those ratios by a square root of the
value at the origin gives a continuous square root on the boundary.
The lifting API supplies this square root. Its values at antipodal points then
give a continuous odd function on the circle with values in `{i, -i}`. -/
private theorem cannot_avoid_zero (f : C(ℂ, ℂ)) (hf : ∀ z, f z ≠ 0)
    (hCircle : ∀ z : Circle, f z = (z : ℂ)) : False := by
  have hOne : (1 : ℂ) ^ 2 = f 1 := by simpa using (hCircle 1).symm
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).existsUnique_continuousMap_lifts
      f hOne hf
  have hsq (z : Circle) : g z ^ 2 = (z : ℂ) := (congrFun hg (z : ℂ)).trans (hCircle z)
  let r (z : Circle) : ℂ := g z * g (-(z : ℂ)) / (z : ℂ)
  have hr : Continuous r := by
    have hCoe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    exact ((g.continuous.comp hCoe).mul (g.continuous.comp hCoe.neg)).div
      hCoe Circle.coe_ne_zero
  have hrSq (z : Circle) : r z ^ 2 = -1 := by
    have hsqNeg : g (-(z : ℂ)) ^ 2 = -(z : ℂ) := by
      simpa only [Circle.coe_neg] using hsq (-z)
    change (g z * g (-(z : ℂ)) / (z : ℂ)) ^ 2 = -1
    rw [div_pow, mul_pow, hsq z, hsqNeg, mul_neg, ← pow_two]
    exact neg_div_self (pow_ne_zero _ z.coe_ne_zero)
  have hrNeg (z : Circle) : r (-z) = -r z := by
    simp [r, div_neg_eq_neg_div, mul_comm]
  have hrMem (z : Circle) : r z ∈ ({Complex.I, -Complex.I} : Set ℂ) := by
    have heq : r z ^ 2 = Complex.I ^ 2 := (hrSq z).trans Complex.I_sq.symm
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      sq_eq_sq_iff_eq_or_eq_neg.mp heq
  have hDiscrete : IsDiscrete ({Complex.I, -Complex.I} : Set ℂ) :=
    ((Set.finite_singleton (-Complex.I)).insert Complex.I).isDiscrete
  have hEq : r (-(1 : Circle)) = r 1 :=
    isPreconnected_univ.constant_of_mapsTo hDiscrete hr.continuousOn
      (fun z _ ↦ hrMem z) (Set.mem_univ _) (Set.mem_univ _)
  have hZero : r 1 = 0 := neg_eq_self.mp ((hrNeg 1).symm.trans hEq)
  simpa [hZero] using hrSq 1

private abbrev PlanePolynomial := MvPolynomial (Fin 2) ℝ

private def evaluate (z : ℂ) : PlanePolynomial →+* ℝ :=
  MvPolynomial.eval ![z.re, z.im]

private theorem continuous_evaluate (p : PlanePolynomial) :
    Continuous fun z ↦ evaluate z p := by
  apply (MvPolynomial.continuous_eval (p := p)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private theorem polynomial_example :
    ∃ J : Ideal PlanePolynomial, J ≠ ⊥ ∧ J ≠ ⊤ ∧
      ¬ Function.Surjective
        (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)) := by
  let x : PlanePolynomial := MvPolynomial.X 0
  let y : PlanePolynomial := MvPolynomial.X 1
  let p : PlanePolynomial := x ^ 2 + y ^ 2 - 1
  let J : Ideal PlanePolynomial := Ideal.span {p}
  have hp : p ∈ J := Ideal.subset_span (Set.mem_singleton p)
  have hEvalX (z : ℂ) : evaluate z x = z.re := by simp [evaluate, x]
  have hEvalY (z : ℂ) : evaluate z y = z.im := by simp [evaluate, y]
  have hEvalP (z : ℂ) : evaluate z p = Complex.normSq z - 1 := by
    simp [p, hEvalX, hEvalY, Complex.normSq_apply, pow_two]
  have hKer (z : Circle) : J ≤ RingHom.ker (evaluate z) := by
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_
    rw [RingHom.mem_ker, hEvalP, Circle.normSq_coe, sub_self]
  refine ⟨J, ?_, ?_, ?_⟩
  · intro h
    have hp0 : p = 0 := Ideal.mem_bot.mp (h ▸ hp)
    simpa [hp0] using hEvalP 0
  · intro h
    have h1 : (1 : PlanePolynomial) ∈ J := by simp [h]
    have hzero : evaluate (1 : Circle) 1 = 0 := hKer 1 h1
    simp at hzero
  · let q := Ideal.Quotient.mk J
    let rotation : Matrix.SpecialLinearGroup (Fin 2) (PlanePolynomial ⧸ J) :=
      ⟨!![q x, -q y; q y, q x], by
        have hpq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hp
        rw [Matrix.det_fin_two_of]
        simp only [p, map_sub, map_add, map_pow, map_one] at hpq
        linear_combination hpq⟩
    intro hsurj
    obtain ⟨M, hM⟩ := hsurj rotation
    let f : C(ℂ, ℂ) :=
      ⟨fun z ↦ (evaluate z (M.1 0 0) : ℂ) + (evaluate z (M.1 1 0) : ℂ) * Complex.I,
        (Complex.continuous_ofReal.comp (continuous_evaluate _)).add
          ((Complex.continuous_ofReal.comp (continuous_evaluate _)).mul continuous_const)⟩
    apply cannot_avoid_zero f
    · intro z hz
      have ha : evaluate z (M.1 0 0) = 0 := by
        simpa [f] using congrArg Complex.re hz
      have hb : evaluate z (M.1 1 0) = 0 := by
        simpa [f] using congrArg Complex.im hz
      have hdet := congrArg (evaluate z) M.2
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one, ha, hb,
        zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    · intro z
      let e := Ideal.Quotient.lift J (evaluate (z : ℂ)) fun _ ha ↦ hKer z ha
      have hEntry (i j : Fin 2) :
          evaluate z (M.1 i j) = e (rotation.1 i j) :=
        congrArg (fun N : Matrix.SpecialLinearGroup (Fin 2) (PlanePolynomial ⧸ J) ↦
          e (N.1 i j)) hM
      have ha : evaluate z (M.1 0 0) = evaluate z x := hEntry 0 0
      have hb : evaluate z (M.1 1 0) = evaluate z y := hEntry 1 0
      change (evaluate z (M.1 0 0) : ℂ) + (evaluate z (M.1 1 0) : ℂ) * Complex.I = z
      rw [ha, hb, hEvalX, hEvalY, Complex.re_add_im]

end OMA.S_mo_62581

theorem OMA.solution : type_of% @OMA.S_mo_62581.main := by
  obtain ⟨J, h⟩ := OMA.S_mo_62581.polynomial_example
  exact ⟨_, inferInstance, J, 2, h⟩
