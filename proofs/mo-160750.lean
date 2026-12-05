import OMAStatements.S_mo_160750

open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators NNReal
open OMA.S_mo_160750

namespace Wishart160750

theorem factor_by_multiplicity {p n k : ℕ}
    (a : Fin k → Choice p n) (y : Entry p n → ℝ) :
    (∏ s : Place p k, y (entryAt a s)) = ∏ e : Entry p n, y e ^ multiplicity a e := by
  rw [← Fintype.prod_fiberwise' (entryAt a) y]
  simp [OMA.S_mo_160750.multiplicity]

theorem gram_expansion {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ)
    (x : Entry p n → ℝ) :
    gramDet M x = ∑ a : Choice p n, ((Equiv.Perm.sign a.1 : ℤ) : ℝ) *
      ∏ i, (M (a.1 i) (a.2 i) + x (a.1 i, a.2 i)) * (M i (a.2 i) + x (i, a.2 i)) := by
  classical
  rw [gramDet, Matrix.det_apply', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← Finset.mul_sum]
  congr 1
  rw [Fintype.prod_sum]

theorem power_expansion {p n k : ℕ} (M : Matrix (Fin p) (Fin n) ℝ)
    (x : Entry p n → ℝ) :
    gramDet M x ^ k = ∑ a : Fin k → Choice p n,
      permutationWeight a *
        ∏ e : Entry p n, (M e.1 e.2 + x e) ^ multiplicity a e := by
  classical
  rw [gram_expansion, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro a _
  rw [permutationWeight, Finset.prod_mul_distrib,
    ← factor_by_multiplicity, Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, entryAt,
    if_true, Bool.false_eq_true, if_false]

theorem gaussian_exp_derivative (m v t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (m * x + v * x ^ 2 / 2))
      ((m + v * t) * Real.exp (m * t + v * t ^ 2 / 2)) t := by
  have h := (((hasDerivAt_id t).const_mul m).add
    (((hasDerivAt_id t).pow 2).const_mul v |>.div_const 2)).exp
  convert h using 1 <;> simp only [id_eq, Pi.add_apply, Pi.pow_apply] <;> ring

theorem gaussian_iterated (m v : ℝ) (d : ℕ) :
    iteratedDeriv d (fun x : ℝ => Real.exp (m * x + v * x ^ 2 / 2)) =
      fun x => (gaussianPolynomial m v d).eval x * Real.exp (m * x + v * x ^ 2 / 2) := by
  induction d with
  | zero => simp [gaussianPolynomial]
  | succ d ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have hd : HasDerivAt (fun t => (gaussianPolynomial m v d).eval t *
          Real.exp (m * t + v * t ^ 2 / 2)) _ x :=
        ((gaussianPolynomial m v d).hasDerivAt x).mul (gaussian_exp_derivative m v x)
      rw [hd.deriv]
      simp only [gaussianPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring

theorem gaussian_integral_power (m : ℝ) (v : ℝ≥0) (d : ℕ) :
    (∫ x : ℝ, (m + x) ^ d ∂gaussianReal 0 v) =
      (gaussianPolynomial m v d).eval 0 := by
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal m v) =
      fun x => Real.exp (m * x + v * x ^ 2 / 2) := by
    funext x
    exact mgf_gaussianReal (by simp) x
  have hmap : (gaussianReal 0 v).map (fun x => m + x) = gaussianReal m v := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := v) m)
  have he : 0 ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal m v)) := by
    simp [integrableExpSet_fun_id_gaussianReal]
  calc
    _ = ∫ x : ℝ, x ^ d ∂gaussianReal m v := by
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    _ = iteratedDeriv d (mgf (fun x : ℝ => x) (gaussianReal m v)) 0 := by
      rw [iteratedDeriv_mgf_zero he]
      rfl
    _ = _ := by rw [hmgf, gaussian_iterated]; simp

theorem shifted_power_integrable (m : ℝ) (v : ℝ≥0) (d : ℕ) :
    Integrable (fun x : ℝ => (m + x) ^ d) (gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 v).map (fun x => m + x) = gaussianReal m v := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := v) m)
  have he : 0 ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal m v)) := by
    simp [integrableExpSet_fun_id_gaussianReal]
  have hi := integrable_pow_of_mem_interior_integrableExpSet he d
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at hi
  exact hi

set_option maxHeartbeats 1000000 in
theorem all_moments (p n k : ℕ) (M : Matrix (Fin p) (Fin n) ℝ) (v : ℝ≥0) :
    Integrable (fun x => gramDet M x ^ k) (gaussianNoise p n v) ∧
    (∫ x, gramDet M x ^ k ∂gaussianNoise p n v) =
      ∑ a : Fin k → Choice p n, permutationWeight a *
        ∏ e : Entry p n, (gaussianPolynomial (M e.1 e.2) v (multiplicity a e)).eval 0 := by
  classical
  let f (a : Fin k → Choice p n) (x : Entry p n → ℝ) :=
    permutationWeight a * ∏ e : Entry p n, (M e.1 e.2 + x e) ^ multiplicity a e
  have hi (a : Fin k → Choice p n) : Integrable (f a) (gaussianNoise p n v) :=
    (Integrable.fintype_prod (μ := fun _ : Entry p n => gaussianReal 0 v)
      (f := fun e y => (M e.1 e.2 + y) ^ multiplicity a e)
      (fun e => shifted_power_integrable (M e.1 e.2) v (multiplicity a e))).const_mul _
  have hx : (fun x => gramDet M x ^ k) = fun x => ∑ a, f a x :=
    funext fun x => power_expansion M x
  rw [hx]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a)]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [f, gaussianNoise]
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun e : Entry p n => fun y : ℝ =>
      (M e.1 e.2 + y) ^ multiplicity a e)]
  simp_rw [gaussian_integral_power]

theorem scalar_mean (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, m + x ∂gaussianReal 0 v) = m := by
  simpa [gaussianPolynomial, derivative_add, derivative_mul] using gaussian_integral_power m v 1

theorem scalar_square_mean (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, (m + x) * (m + x) ∂gaussianReal 0 v) = m * m + v := by
  convert gaussian_integral_power m v 2 using 1
  · simp [pow_two]
  · simp [gaussianPolynomial, derivative_add, derivative_mul]
    ring

theorem row_cross_mean {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) (s t : Fin n) :
    (∏ j : Fin n, ∫ z : ℝ, (if j = s then m j + z else 1) *
        (if j = t then m j + z else 1) ∂gaussianReal 0 v) =
      m s * m t + if s = t then (v : ℝ) else 0 := by
  by_cases h : s = t
  · subst t
    simp only [if_pos rfl]
    have hj (j : Fin n) :
        (∫ z : ℝ, (if j = s then m j + z else 1) *
          (if j = s then m j + z else 1) ∂gaussianReal 0 v) =
        if j = s then m j * m j + v else 1 := by
      by_cases hj : j = s <;> simp [hj, scalar_square_mean]
    simp_rw [hj]
    exact Fintype.prod_ite_eq' s (fun j => m j * m j + v)
  · have hj (j : Fin n) :
        (∫ z : ℝ, (if j = s then m j + z else 1) *
          (if j = t then m j + z else 1) ∂gaussianReal 0 v) =
        (if j = s then m j else 1) * (if j = t then m j else 1) := by
      by_cases hs : j = s <;> by_cases ht : j = t
      · exact (h (hs.symm.trans ht)).elim
      · simp only [if_pos hs, if_neg ht, mul_one]; exact scalar_mean (m j) v
      · simp only [if_neg hs, if_pos ht, one_mul]; exact scalar_mean (m j) v
      · simp only [if_neg hs, if_neg ht, mul_one]; simp
    simp_rw [hj]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq', if_neg h, add_zero]

theorem mean_summand {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (v : ℝ≥0)
    (σ : Equiv.Perm (Fin p)) (j : Fin p → Fin n) :
    Integrable (fun x : Entry p n → ℝ =>
      ∏ i, (M (σ i) (j i) + x (σ i, j i)) * (M i (j i) + x (i, j i))) (gaussianNoise p n v) ∧
    (∫ x : Entry p n → ℝ,
      ∏ i, (M (σ i) (j i) + x (σ i, j i)) * (M i (j i) + x (i, j i))
      ∂gaussianNoise p n v) =
      ∏ i, (M i (j (σ.symm i)) * M i (j i) + (if j (σ.symm i) = j i then (v : ℝ) else 0)) := by
  let f (e : Entry p n) (z : ℝ) := (if e.2 = j (σ.symm e.1) then M e.1 e.2 + z else 1) *
    (if e.2 = j e.1 then M e.1 e.2 + z else 1)
  have heq (x : Entry p n → ℝ) :
      (∏ i, (M (σ i) (j i) + x (σ i, j i)) * (M i (j i) + x (i, j i))) =
      ∏ e : Entry p n, f e (x e) := by
    have hperm :
        (∏ i, (M (σ i) (j i) + x (σ i, j i))) =
        ∏ i, (M i (j (σ.symm i)) + x (i, j (σ.symm i))) := by
      simpa using Equiv.prod_comp σ (fun i => M i (j (σ.symm i)) + x (i, j (σ.symm i)))
    rw [Fintype.prod_prod_type, Finset.prod_mul_distrib, hperm]
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [heq]
  unfold gaussianNoise
  constructor
  · apply Integrable.fintype_prod (f := f)
    intro e
    by_cases h₁ : e.2 = j (σ.symm e.1) <;> by_cases h₂ : e.2 = j e.1
    · have hf : f e = fun z => (M e.1 e.2 + z) ^ 2 := by
        funext z; simp only [f, if_pos h₁, if_pos h₂]; ring
      rw [hf]; exact shifted_power_integrable (M e.1 e.2) v 2
    · have hf : f e = fun z => (M e.1 e.2 + z) ^ 1 := by
        funext z; simp only [f, if_pos h₁, if_neg h₂]; ring
      rw [hf]; exact shifted_power_integrable (M e.1 e.2) v 1
    · have hf : f e = fun z => (M e.1 e.2 + z) ^ 1 := by
        funext z; simp only [f, if_neg h₁, if_pos h₂]; ring
      rw [hf]; exact shifted_power_integrable (M e.1 e.2) v 1
    · have hf : f e = fun _ => (1 : ℝ) := by
        funext z; simp only [f, if_neg h₁, if_neg h₂]; ring
      rw [hf]; exact integrable_const _
  · rw [integral_fintype_prod_eq_prod f, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => row_cross_mean (M i) v (j (σ.symm i)) (j i)

theorem expectation {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (v : ℝ≥0) :
    (∫ x, gramDet M x ∂gaussianNoise p n v) = ∑ j : Fin p → Fin n, ∑ σ : Equiv.Perm (Fin p),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, (M i (j (σ.symm i)) * M i (j i) +
          (if j (σ.symm i) = j i then (v : ℝ) else 0)) := by
  classical
  simp_rw [gram_expansion]
  rw [integral_finsetSum _ (fun a _ => (mean_summand M v a.1 a.2).1.const_mul _),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul, (mean_summand M v σ j).2]

theorem central_expectation (p n : ℕ) (v : ℝ≥0) :
    (∫ x, gramDet (0 : Matrix (Fin p) (Fin n) ℝ) x ∂gaussianNoise p n v) =
      (n.descFactorial p : ℝ) * (v : ℝ) ^ p := by
  classical
  let B (j : Fin p → Fin n) : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun r c => if j r = j c then (v : ℝ) else 0
  have hB (j : Fin p → Fin n) :
      (∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, if j (σ.symm i) = j i then (v : ℝ) else 0) = (B j).det := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    symm
    simpa [B, eq_comm] using Equiv.prod_comp σ
      (fun i => if j (σ.symm i) = j i then (v : ℝ) else 0)
  rw [expectation]
  simp only [Matrix.zero_apply, zero_mul, zero_add, hB]
  have hdet (j : Fin p → Fin n) :
      (B j).det = if Function.Injective j then (v : ℝ) ^ p else 0 := by
    by_cases hj : Function.Injective j
    · rw [if_pos hj]
      have hdiag : B j = Matrix.diagonal (fun _ : Fin p => (v : ℝ)) := by
        ext r c
        simp [B, Matrix.diagonal_apply, hj.eq_iff]
      rw [hdiag, Matrix.det_diagonal]
      simp
    · rw [if_neg hj]
      obtain ⟨r, c, he, hne⟩ := Function.not_injective_iff.mp hj
      exact Matrix.det_zero_of_row_eq hne (funext fun i => by simp [B, he])
  simp only [hdet]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin p → Fin n => Function.Injective j)).card =
      n.descFactorial p := by
    let e : {j : Fin p → Fin n // Function.Injective j} ≃ (Fin p ↪ Fin n) :=
      ⟨fun j => ⟨j.1, j.2⟩, fun j => ⟨j, j.injective⟩, fun j => rfl, fun j => rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq]
    simp
  rw [hcard]

end Wishart160750

open Wishart160750

theorem OMA.solution : type_of% @OMA.S_mo_160750.main :=
  ⟨all_moments, fun _ _ M v => expectation M v, central_expectation⟩
