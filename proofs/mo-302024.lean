import OMAStatements.S_mo_302024

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Mo302024Aux

open OMA.S_mo_302024

private def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

private lemma frobSq_eq_frobInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = frobInner A A := by
  simp [frobSq, frobInner, sq]

private lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg (A i j')).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobSq]

private lemma frobSq_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.add_apply, Finset.mul_sum]
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc]

private lemma frobInner_smul_right {m n : ℕ} (t : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (t • B) = t * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma frobSq_smul {m n : ℕ} (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (t • A) = t ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma frobInner_mul_left {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin n) ℝ) :
    frobInner A (W * D) = frobInner (W.transpose * A) D := by
  simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin k, A i j * (W i l * D l j)
        = ∑ i : Fin m, ∑ l : Fin k, ∑ j : Fin n, A i j * (W i l * D l j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l : Fin k, ∑ i : Fin m, ∑ j : Fin n, A i j * (W i l * D l j) := Finset.sum_comm
    _ = ∑ l : Fin k, ∑ j : Fin n, ∑ i : Fin m, A i j * (W i l * D l j) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l : Fin k, ∑ j : Fin n, ∑ i : Fin m, W i l * A i j * D l j := by
            refine Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring

private lemma min_iff_normal_eq {m n k : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℝ)
    (Vbar : Matrix (Fin k) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ) :
    (∀ V : Matrix (Fin k) (Fin n) ℝ, frobSq (Z - W * Vbar) ≤ frobSq (Z - W * V)) ↔
      W.transpose * (Z - W * Vbar) = 0 := by
  constructor
  · intro hmin
    set R := Z - W * Vbar
    set G := W.transpose * R
    by_contra hG
    have ha_pos : 0 < frobSq G :=
      lt_of_le_of_ne (frobSq_nonneg G) (Ne.symm (mt (frobSq_eq_zero_iff G).mp hG))
    have hb_nonneg : 0 ≤ frobSq (W * G) := frobSq_nonneg (W * G)
    set t : ℝ := frobSq G / (frobSq (W * G) + 1)
    have hspec := hmin (Vbar + t • G)
    have hsplit : Z - W * (Vbar + t • G) = R + (-t) • (W * G) := by
      simp only [R, Matrix.mul_add, Matrix.mul_smul, neg_smul]
      abel
    rw [hsplit, frobSq_add, frobInner_smul_right, frobInner_mul_left, ← frobSq_eq_frobInner,
      frobSq_smul] at hspec
    have hineq : 0 ≤ -2 * t * frobSq G + t ^ 2 * frobSq (W * G) := by
      linarith
    have hden_pos : 0 < frobSq (W * G) + 1 := by linarith
    have hneg : -2 * t * frobSq G + t ^ 2 * frobSq (W * G) < 0 := by
      have hcalc :
          (-2 * t * frobSq G + t ^ 2 * frobSq (W * G)) * (frobSq (W * G) + 1) ^ 2 =
            -(frobSq G) ^ 2 * (frobSq (W * G) + 2) := by
        simp only [t]
        field_simp [hden_pos.ne']
        ring
      have hpos_sq : 0 < (frobSq (W * G) + 1) ^ 2 := sq_pos_of_pos hden_pos
      have hrhs_neg : -(frobSq G) ^ 2 * (frobSq (W * G) + 2) < 0 := by
        have h1 : 0 < (frobSq G) ^ 2 := sq_pos_of_pos ha_pos
        have h2 : 0 < frobSq (W * G) + 2 := by linarith
        nlinarith
      nlinarith
    linarith
  · intro hnorm V
    have hsplit : Z - W * V = (Z - W * Vbar) + W * (Vbar - V) := by
      rw [Matrix.mul_sub]
      abel
    rw [hsplit, frobSq_add, frobInner_mul_left, hnorm]
    have hzero : frobInner (0 : Matrix (Fin k) (Fin n) ℝ) (Vbar - V) = 0 := by
      simp [frobInner]
    rw [hzero]
    linarith [frobSq_nonneg (W * (Vbar - V))]

private lemma inv_transpose_of_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M) (hsym : M.transpose = M) :
    (M⁻¹).transpose = M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have h1 : M * (M⁻¹).transpose = 1 := by
    calc
      M * (M⁻¹).transpose = M.transpose * (M⁻¹).transpose := by rw [hsym]
      _ = (M⁻¹ * M).transpose := by rw [Matrix.transpose_mul]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).transpose := by rw [hL]
      _ = 1 := Matrix.transpose_one
  calc
    (M⁻¹).transpose = (M⁻¹ * M) * (M⁻¹).transpose := by rw [hL, Matrix.one_mul]
    _ = M⁻¹ * (M * (M⁻¹).transpose) := by rw [Matrix.mul_assoc]
    _ = M⁻¹ := by rw [h1, Matrix.mul_one]

private lemma isUnit_inv {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsUnit M) :
    IsUnit M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet⟩, rfl⟩

private lemma inv_inv_of_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsUnit M) :
    (M⁻¹)⁻¹ = M := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdet' : IsUnit (M⁻¹).det := (Matrix.isUnit_iff_isUnit_det M⁻¹).mp (isUnit_inv hM)
  calc
    (M⁻¹)⁻¹ = (M * M⁻¹) * (M⁻¹)⁻¹ := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
    _ = M * (M⁻¹ * (M⁻¹)⁻¹) := by rw [Matrix.mul_assoc]
    _ = M := by rw [Matrix.mul_nonsing_inv M⁻¹ hdet', Matrix.mul_one]

end OMA.Mo302024Aux

theorem OMA.solution : type_of% @OMA.S_mo_302024.main := by
  intro m n k Z Vbar W hW
  rw [OMA.Mo302024Aux.min_iff_normal_eq]
  constructor
  · intro hnorm
    set M := W.transpose * W
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hW
    have hML : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
    have hMsym : M.transpose = M := by
      simp [M, Matrix.transpose_mul]
    have hMinvT : (M⁻¹).transpose = M⁻¹ := OMA.Mo302024Aux.inv_transpose_of_symm hW hMsym
    have hUU : (W * M⁻¹).transpose * (W * M⁻¹) = M⁻¹ := by
      calc
        (W * M⁻¹).transpose * (W * M⁻¹)
            = (M⁻¹).transpose * W.transpose * (W * M⁻¹) := by rw [Matrix.transpose_mul]
        _ = M⁻¹ * W.transpose * (W * M⁻¹) := by rw [hMinvT]
        _ = (M⁻¹ * M) * M⁻¹ := by simp only [M, Matrix.mul_assoc]
        _ = M⁻¹ := by rw [hML, Matrix.one_mul]
    refine ⟨W * M⁻¹, ?_, ?_, ?_⟩
    · rw [hUU]
      exact OMA.Mo302024Aux.isUnit_inv hW
    · have hWZ : W.transpose * Z = M * Vbar := by
        have hsub : W.transpose * Z - M * Vbar = 0 := by
          simpa [M, Matrix.mul_sub, Matrix.mul_assoc] using hnorm
        exact sub_eq_zero.mp hsub
      calc
        (W * M⁻¹).transpose * Z = (M⁻¹).transpose * W.transpose * Z := by
          rw [Matrix.transpose_mul]
        _ = M⁻¹ * (W.transpose * Z) := by rw [hMinvT, Matrix.mul_assoc]
        _ = M⁻¹ * (M * Vbar) := by rw [hWZ]
        _ = (M⁻¹ * M) * Vbar := by rw [← Matrix.mul_assoc]
        _ = Vbar := by rw [hML, Matrix.one_mul]
    · rw [hUU, OMA.Mo302024Aux.inv_inv_of_isUnit hW, Matrix.mul_assoc, hML, Matrix.mul_one]
  · rintro ⟨U, hU, hUZ, hWU⟩
    set N := U.transpose * U
    have hNdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hU
    have hNL : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hNdet
    have hNsym : N.transpose = N := by
      simp [N, Matrix.transpose_mul]
    have hNinvT : (N⁻¹).transpose = N⁻¹ := OMA.Mo302024Aux.inv_transpose_of_symm hU hNsym
    have hWT : W.transpose = N⁻¹ * U.transpose := by
      rw [hWU, Matrix.transpose_mul, hNinvT]
    have hWTW : W.transpose * W = N⁻¹ := by
      calc
        W.transpose * W = (N⁻¹ * U.transpose) * (U * N⁻¹) := by rw [hWT, hWU]
        _ = (N⁻¹ * N) * N⁻¹ := by simp only [N, Matrix.mul_assoc]
        _ = N⁻¹ := by rw [hNL, Matrix.one_mul]
    calc
      W.transpose * (Z - W * Vbar)
          = W.transpose * Z - (W.transpose * W) * Vbar := by
              rw [Matrix.mul_sub, Matrix.mul_assoc]
      _ = (N⁻¹ * U.transpose) * Z - N⁻¹ * Vbar := by rw [hWTW, hWT]
      _ = N⁻¹ * (U.transpose * Z) - N⁻¹ * Vbar := by rw [Matrix.mul_assoc]
      _ = N⁻¹ * Vbar - N⁻¹ * Vbar := by rw [hUZ]
      _ = 0 := sub_self _
