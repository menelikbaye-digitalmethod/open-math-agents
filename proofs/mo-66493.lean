import OMAStatements.S_mo_66493
import Mathlib

/-! Proof for mo-66493: twisted Vandermonde determinants over finite fields. -/

namespace OMA.Helpers

open Polynomial

theorem mo66493_hadamard_example :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ 0 < B.det ∧ (A.hadamard B).det = 0 := by
  refine ⟨!![1, 1; -1, 1], !![1, 1; -1, 1], ?_, ?_, ?_⟩ <;>
    simp [Matrix.det_fin_two, Matrix.hadamard]

theorem mo66493_repeated {F : Type} [Field F] (n : ℕ) (d : Fin n → ℕ)
    (hd : ¬ Function.Injective d) (K : Type) [Field K] [Algebra F K] (x : Fin n → K) :
    (OMA.S_mo_66493.twisted d (fun _ _ => (1:F)) x).det = 0 := by
  unfold Function.Injective at hd
  push Not at hd
  obtain ⟨i, j, hij, hne⟩ := hd
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [OMA.S_mo_66493.twisted, hij]

theorem mo66493_rearr_le {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, d i * d (σ i) ≤ ∑ i, d i ^ 2 := by
  simpa only [sq] using (monovary_self d).sum_mul_comp_perm_le_sum_mul (σ := σ)

theorem mo66493_rearr_lt {n : ℕ} (d : Fin n → ℕ) (hd : Function.Injective d)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∑ i, d i * d (σ i) < ∑ i, d i ^ 2 := by
  simp only [sq]
  apply (monovary_self d).sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro h
  -- Order the indices by their exponents. A strictly increasing permutation
  -- of a finite linear order fixes every point.
  let order := LinearOrder.lift' d hd
  have increasing : @StrictMono _ _ order.toPreorder order.toPreorder σ := by
    intro i j hij
    change d (σ i) < d (σ j)
    have hexp : d i < d j := hij
    exact lt_of_le_of_ne (h.symm hexp) (fun e => hexp.ne (congrArg d (σ.injective (hd e))))
  exact hσ (Equiv.ext fun i => @StrictMono.apply_eq _ order _ _ i increasing)

/-- The determinant polynomial. -/
noncomputable def mo66493_detPoly {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) : F[X] :=
  (Matrix.of fun i j => C (R i j) * X ^ (d j * d i)).det

theorem mo66493_detPoly_eq {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) :
    mo66493_detPoly d R = ∑ σ : Equiv.Perm (Fin n),
      C (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, R (σ i) i) * X ^ (∑ i, d i * d (σ i)) := by
  unfold mo66493_detPoly
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, ← map_prod]
  simp only [map_intCast]
  ring

theorem mo66493_detPoly_natDegree {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) :
    (mo66493_detPoly d R).natDegree ≤ ∑ i, d i ^ 2 := by
  rw [mo66493_detPoly_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  exact (natDegree_C_mul_X_pow_le _ _).trans (mo66493_rearr_le d σ)

theorem mo66493_detPoly_coeff {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (hd : Function.Injective d) (R : Matrix (Fin n) (Fin n) F) :
    (mo66493_detPoly d R).coeff (∑ i, d i ^ 2) = ∏ i, R i i := by
  rw [mo66493_detPoly_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [coeff_C_mul_X_pow]
    simp [sq]
  · intro σ _ hσ
    rw [coeff_C_mul_X_pow, if_neg]
    exact (ne_of_lt (mo66493_rearr_lt d hd σ hσ)).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mo66493_detPoly_ne_zero {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (hd : Function.Injective d) (R : Matrix (Fin n) (Fin n) F) (hR : ∀ i j, R i j ≠ 0) :
    mo66493_detPoly d R ≠ 0 := by
  intro h
  have := mo66493_detPoly_coeff d hd R
  rw [h, coeff_zero] at this
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hR i i)) this.symm

theorem mo66493_twisted_det {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) (t : K) :
    (OMA.S_mo_66493.twisted d R (fun j => t ^ (d j))).det = aeval t (mo66493_detPoly d R) := by
  unfold mo66493_detPoly
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [OMA.S_mo_66493.twisted, AlgHom.mapMatrix_apply, Matrix.map_apply, ← pow_mul]

/-- A primitive element of a degree D+1 extension has no nonzero annihilator of degree at most D. -/
theorem mo66493_exists_avoiding (F : Type) [Field F] [Fintype F] (D : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (t : K),
      ∀ p : F[X], p ≠ 0 → p.natDegree ≤ D → aeval t p ≠ 0 := by
  classical
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let K := FiniteField.Extension F (ringChar F) (D + 1)
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨t, ht⟩ := Field.exists_primitive_element_of_finite_top F K
  refine ⟨K, inferInstance, inferInstance, inferInstance, t, ?_⟩
  intro p hp hd hroot
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq F t).mp ht
  have hle := natDegree_le_of_dvd (minpoly.dvd F t hroot) hp
  rw [hdeg, FiniteField.finrank_extension] at hle
  omega

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_66493.main := by
  refine ⟨OMA.Helpers.mo66493_hadamard_example, ?_⟩
  intro F _ _ n d
  refine ⟨fun hd => ?_, fun hd K _ _ x => OMA.Helpers.mo66493_repeated n d hd K x⟩
  obtain ⟨K, hK, hKf, hA, t, ht⟩ := OMA.Helpers.mo66493_exists_avoiding F (∑ i, d i ^ 2)
  exact ⟨K, hK, hKf, hA, t, ht, fun R hR => by
    rw [OMA.Helpers.mo66493_twisted_det]
    exact ht _ (OMA.Helpers.mo66493_detPoly_ne_zero d hd R hR)
      (OMA.Helpers.mo66493_detPoly_natDegree d R)⟩
