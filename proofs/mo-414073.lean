import OMAStatements.S_mo_414073
import Mathlib

namespace MO414073
open OMA.S_mo_414073

/-- the nilpotent `E₁₂` -/
def E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- the line `-1 + t E₁₂` through `-1` -/
noncomputable def L (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := -1 + t • E

lemma det_L (t : ℂ) : (L t).det = 1 := by
  simp [L, E, Matrix.det_fin_two, Matrix.one_fin_two]

lemma exp_of_sq_zero (X : Matrix (Fin 2) (Fin 2) ℂ) (h : X * X = 0) :
    NormedSpace.exp X = 1 + X := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) X]
  have h2 : X ^ 2 = 0 := by rw [sq, h]
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    have : 2 ≤ n := by simp at hn; omega
    rw [pow_eq_zero_of_le this h2, smul_zero])]
  simp [Finset.sum_range_succ]

lemma not_exp_L {t : ℂ} (ht : t ≠ 0) :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ NormedSpace.exp X = L t := by
  rintro ⟨X, htr, hX⟩
  have hc : Commute X (NormedSpace.exp X) := (Commute.refl X).exp_right
  rw [hX] at hc
  have hXE : X * E = E * X := by
    have h1 : X * L t = L t * X := hc.eq
    simp only [L, mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, add_right_inj] at h1
    exact smul_right_injective _ ht h1
  have e10 : (X * E) 0 0 = (E * X) 0 0 := by rw [hXE]
  have e00 : (X * E) 0 1 = (E * X) 0 1 := by rw [hXE]
  simp [Matrix.mul_apply, Fin.sum_univ_two, E] at e10 e00
  rw [Matrix.trace_fin_two] at htr
  have h00 : X 0 0 = 0 := by linear_combination htr / 2 + e00 / 2
  have h11 : X 1 1 = 0 := by linear_combination htr / 2 - e00 / 2
  have hsq : X * X = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, ← e10]
  rw [exp_of_sq_zero X hsq] at hX
  have : (1 + X) 0 0 = L t 0 0 := by rw [hX]
  simp [L, E, h00] at this
  norm_num at this

lemma exp_neg_one : ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ NormedSpace.exp X = L 0 := by
  refine ⟨Matrix.diagonal ![↑Real.pi * Complex.I, -(↑Real.pi * Complex.I)], ?_, ?_⟩
  · simp
  · rw [Matrix.exp_diagonal]
    have h1 : NormedSpace.exp (↑Real.pi * Complex.I) = -1 := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
    have h2 : NormedSpace.exp (-(↑Real.pi * Complex.I)) = -1 := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hpi : ∀ (v : Fin 2 → ℂ) (i : Fin 2), NormedSpace.exp v i = NormedSpace.exp (v i) := by
      intro v i; exact Pi.coe_exp v i
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, hpi, h1, h2, Matrix.diagonal]

theorem disproof : ¬ (∀ n : ℕ, 2 ≤ n →
    ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ),
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det = 1 →
        ((¬ ∃ X : Matrix (Fin n) (Fin n) ℂ, X.trace = 0 ∧ NormedSpace.exp X = A) ↔
          ∀ p ∈ S, MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = 0)) := by
  intro h
  obtain ⟨S, hS⟩ := h 2 le_rfl
  -- `-1 = L 0` is in the image, so some `p ∈ S` does not vanish at it
  have hneg : ¬ ∀ p ∈ S, MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => L 0 ij.1 ij.2) p = 0 := by
    rw [← hS _ (det_L 0)]
    exact not_not.mpr exp_neg_one
  apply hneg
  intro p hp
  set f : ℂ → ℂ := fun t => MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => L t ij.1 ij.2) p with hf
  have hcont : Continuous f := by
    have hL : Continuous fun t : ℂ => (fun ij : Fin 2 × Fin 2 => L t ij.1 ij.2) := by
      refine continuous_pi fun ij => ?_
      simp only [L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    exact (MvPolynomial.continuous_eval p).comp hL
  have hzero : f = fun _ => 0 :=
    Continuous.ext_on (dense_compl_singleton 0) hcont continuous_const (fun t ht =>
      (hS _ (det_L t)).mp (not_exp_L ht) p hp)
  exact congrFun hzero 0

end MO414073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414073.main) := MO414073.disproof
