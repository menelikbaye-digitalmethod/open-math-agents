import OMAStatements.S_mo_121922
import Mathlib

open OMA.S_mo_121922

namespace OMA.P_mo_121922

private theorem exp_product {n : ℕ} (p h : Fin n → ℝ) :
    expectation (productLaw p) h = (∑ i, h i * p i) ^ 2 := by
  simp only [expectation, productLaw, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem exp_cont {n : ℕ} (h : Fin n → ℝ) :
    Continuous (fun P : Joint n => expectation P h) := by
  unfold expectation
  fun_prop

private theorem exp_conv {n : ℕ} (h : Fin n → ℝ) :
    Convex ℝ {P : Joint n | 0 ≤ expectation P h} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ expectation (a • x + b • y) h
  have he : expectation (a • x + b • y) h =
      a * expectation x h + b * expectation y h := by
    simp only [expectation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    all_goals
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
  rw [he]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem exp_nonneg {n : ℕ} (P : Joint n) (hP : P ∈ mixtures n) (h : Fin n → ℝ) :
    0 ≤ expectation P h := by
  apply (closure_minimal (convexHull_min ?_ (exp_conv h))
    (isClosed_le continuous_const (exp_cont h))) hP
  rintro _ ⟨p, hp, rfl⟩
  change 0 ≤ expectation (productLaw p) h
  rw [exp_product]
  positivity

private theorem scalar_gap (a b c d e : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) (hae : a ≤ e) :
    0 ≤ (a+b+c+d+e)^2 - 4*(a*b+b*c+c*d+d*e+e*a) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hae)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hab)
  have h3 := mul_nonneg ha (sub_nonneg.mpr hac)
  have h4 := mul_nonneg ha (sub_nonneg.mpr had)
  have h5 := mul_nonneg ha (sub_nonneg.mpr hae)
  nlinarith [sq_nonneg (b+d-c-e), sq_nonneg a]

private theorem gap_product (p : Fin 5 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 5)) :
    0 ≤ cycleGap (productLaw p) := by
  have hn (i : Fin 5) : 0 ≤ p i := hp.1 i
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ p (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
  simp only [Finset.mem_univ, true_implies] at hi
  simp only [cycleGap, productLaw, Fin.sum_univ_five]
  fin_cases i
  · have h := scalar_gap (p 0) (p 1) (p 2) (p 3) (p 4) (hn 0) (hi 1) (hi 2) (hi 3) (hi 4)
    nlinarith [h]
  · have h := scalar_gap (p 1) (p 2) (p 3) (p 4) (p 0) (hn 1) (hi 2) (hi 3) (hi 4) (hi 0)
    nlinarith [h]
  · have h := scalar_gap (p 2) (p 3) (p 4) (p 0) (p 1) (hn 2) (hi 3) (hi 4) (hi 0) (hi 1)
    nlinarith [h]
  · have h := scalar_gap (p 3) (p 4) (p 0) (p 1) (p 2) (hn 3) (hi 4) (hi 0) (hi 1) (hi 2)
    nlinarith [h]
  · have h := scalar_gap (p 4) (p 0) (p 1) (p 2) (p 3) (hn 4) (hi 0) (hi 1) (hi 2) (hi 3)
    nlinarith [h]

private theorem gap_cont : Continuous (fun P : Joint 5 => cycleGap P) := by
  unfold cycleGap
  fun_prop

private theorem gap_conv : Convex ℝ {P : Joint 5 | 0 ≤ cycleGap P} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ cycleGap (a • x + b • y)
  have he : cycleGap (a • x + b • y) = a * cycleGap x + b * cycleGap y := by
    simp only [cycleGap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Fin.sum_univ_five]
    ring
  rw [he]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem gap_nonneg (P : Joint 5) (hP : P ∈ mixtures 5) : 0 ≤ cycleGap P := by
  apply (closure_minimal (convexHull_min ?_ gap_conv)
    (isClosed_le continuous_const gap_cont)) hP
  rintro _ ⟨p, hp, rfl⟩
  exact gap_product p hp

open scoped Matrix

private noncomputable def witness : Joint 5 := fun ij =>
  if ij.1.val = ij.2.val then 7/75 else
  if (ij.1.val = 0 ∧ ij.2.val = 1) ∨ (ij.1.val = 1 ∧ ij.2.val = 0) ∨
     (ij.1.val = 1 ∧ ij.2.val = 2) ∨ (ij.1.val = 2 ∧ ij.2.val = 1) ∨
     (ij.1.val = 2 ∧ ij.2.val = 3) ∨ (ij.1.val = 3 ∧ ij.2.val = 2) ∨
     (ij.1.val = 3 ∧ ij.2.val = 4) ∨ (ij.1.val = 4 ∧ ij.2.val = 3) ∨
     (ij.1.val = 4 ∧ ij.2.val = 0) ∨ (ij.1.val = 0 ∧ ij.2.val = 4) then 4/75 else 0

private theorem witness_prob : symmetricProbability witness := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [witness]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [witness]
  · simp only [witness, Fin.sum_univ_five, Fin.val_ofNat]
    norm_num

private theorem witness_psd (h : Fin 5 → ℝ) : 0 ≤ expectation witness h := by
  simp only [expectation, Fin.sum_univ_five]
  norm_num [witness]
  nlinarith [sq_nonneg (h 0 + (4/7:ℝ)*h 1 + (4/7:ℝ)*h 4),
    sq_nonneg (h 1 + (28/33:ℝ)*h 2 - (16/33:ℝ)*h 4),
    sq_nonneg (h 2 + (132/119:ℝ)*h 3 + (64/119:ℝ)*h 4),
    sq_nonneg (h 3 + (44/61:ℝ)*h 4), sq_nonneg (h 4)]

private theorem witness_gap : cycleGap witness < 0 := by
  simp only [cycleGap, witness, Fin.sum_univ_five, Fin.val_ofNat]
  norm_num

end OMA.P_mo_121922

open OMA.P_mo_121922

theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
    refine ⟨?_, ?_, ?_⟩
    · intro n P hP h
      exact exp_nonneg P hP h
    · exact gap_nonneg
    · refine ⟨witness, witness_prob, witness_psd, witness_gap, ?_⟩
      intro h
      exact (not_le_of_gt witness_gap) (gap_nonneg witness h)

