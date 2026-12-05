-- Credit: @zhibuzhibu
import OMAStatements.S_mo_352279

open scoped ComplexOrder Matrix

namespace OMA.Work

noncomputable section

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def E : Q →ₗ[ℂ] Q where
  toFun A := !![(A 0 0 + A 1 1) / 2, (A 0 0 - A 1 1) / 2;
    (A 0 0 - A 1 1) / 2, (A 0 0 + A 1 1) / 2]
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

def E_star : Q →ₗ[ℂ] Q where
  toFun A := !![(A 0 0 + A 0 1 + A 1 0 + A 1 1) / 2, 0;
    0, (A 0 0 - A 0 1 - A 1 0 + A 1 1) / 2]
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

def K₀ : Q := !![1, 1; 0, 0]
def K₁ : Q := !![0, 0; 1, -1]

lemma kraus (A : Q) :
    E A = (1 / 2 : ℂ) • (K₀ᴴ * A * K₀ + K₁ᴴ * A * K₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, K₀, K₁, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

def liftK (k : ℕ) (K : Q) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ :=
  fun i j => if i.1 = j.1 then K i.2 j.2 else 0

lemma liftK_block (k : ℕ)
    (M : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ)
    (K : Q) (i j : Fin k) (r c : Fin 2) :
    ((liftK k K)ᴴ * M * liftK k K) (i, r) (j, c) =
      (Kᴴ * (Matrix.of fun a b => M (i, a) (j, b)) * K) r c := by
  simp [liftK, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite, ite_mul,
    add_mul, Finset.sum_add_distrib]

lemma half_pos : (0 : ℂ) < 1 / 2 := by
  norm_num [Complex.lt_def, Complex.div_re, Complex.div_im]

lemma completely_positive : OMA.S_mo_352279.IsCompletelyPositive E := by
  intro k M hM
  have hpos := ((hM.conjTranspose_mul_mul_same (liftK k K₀)).add
    (hM.conjTranspose_mul_mul_same (liftK k K₁))).smul
    half_pos.le
  convert hpos using 1
  ext ⟨i, r⟩ ⟨j, c⟩
  simpa only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, liftK_block]
    using congrArg (fun A : Q => A r c)
      (kraus (Matrix.of fun a b => M (i, a) (j, b)))

lemma unital : E 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, Matrix.one_apply]

lemma adjoint (A B : Q) : (Aᴴ * E B).trace = ((E_star A)ᴴ * B).trace := by
  simp [E, E_star, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]
  ring

lemma square (A : Q) : E (E A) = ((A 0 0 + A 1 1) / 2) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, Matrix.smul_apply, smul_eq_mul]

lemma square_star (A : Q) :
    E_star (E_star A) = ((A 0 0 + A 1 1) / 2) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E_star, Matrix.smul_apply, smul_eq_mul] <;> ring

def rho : Q := (1 / 2 : ℂ) • (1 : Q)

lemma density : E_star rho = rho ∧ rho.PosDef ∧ rho.trace = 1 ∧
    ∀ B, E_star B = B → ∃ c : ℂ, B = c • rho := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E_star, rho, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  · exact Matrix.PosDef.one.smul half_pos
  · norm_num [rho, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  · intro B hB
    refine ⟨B 0 0 + B 1 1, ?_⟩
    have hb := square_star B
    rw [hB, hB] at hb
    calc
      B = ((B 0 0 + B 1 1) / 2) • (1 : Q) := hb
      _ = (B 0 0 + B 1 1) • rho := by
        rw [rho, smul_smul]
        congr 1
        ring

lemma spectral (μ : ℂ) (A : Q) (hA : A ≠ 0) (h : E A = μ • A)
    (hn : 1 ≤ ‖μ‖) : μ = 1 ∧ ∃ c : ℂ, A = c • (1 : Q) := by
  have hm : μ ≠ 0 := by
    intro hm
    norm_num [hm] at hn
  have h2 : E (E A) = (μ ^ 2) • A := by
    rw [h, map_smul, h, smul_smul, pow_two]
  have hs : (μ ^ 2) • A = ((A 0 0 + A 1 1) / 2) • (1 : Q) :=
    h2.symm.trans (square A)
  have hc := congrArg E hs
  simp only [map_smul, h, unital, smul_smul] at hc
  have heq : μ ^ 2 * μ = μ ^ 2 :=
    smul_left_injective ℂ hA (hc.trans hs.symm)
  have hm1 : μ = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    simpa using heq
  refine ⟨hm1, (A 0 0 + A 1 1) / 2, ?_⟩
  simpa [hm1] using hs

def U : Q := !![1, 0; 0, -1]
def V : Q := !![0, 1; 1, 0]

lemma image_U : E U = V := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, U, V]

lemma U_properties : Uᴴ = U ∧ U * U = 1 ∧ (¬ ∃ c : ℂ, U = c • (1 : Q)) ∧
    (E U)ᴴ = E U ∧ E U * E U = 1 ∧ ¬ ∃ c : ℂ, E U = c • (1 : Q) := by
  rw [image_U]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun A : Q => A 0 0) hc
    have h1 := congrArg (fun A : Q => A 1 1) hc
    norm_num [U, Matrix.smul_apply, smul_eq_mul] at h0 h1
    have : (1 : ℂ) = -1 := h0.trans h1.symm
    norm_num at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rintro ⟨c, hc⟩
    have h01 := congrArg (fun A : Q => A 0 1) hc
    norm_num [V, Matrix.smul_apply, smul_eq_mul] at h01

end

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_352279.main := by
  exact ⟨OMA.Work.E, OMA.Work.E_star, OMA.Work.rho, OMA.Work.U,
    OMA.Work.completely_positive, OMA.Work.unital, OMA.Work.adjoint,
    OMA.Work.density, OMA.Work.spectral, OMA.Work.U_properties⟩
