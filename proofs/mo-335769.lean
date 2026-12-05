import OMAStatements.S_mo_335769
import Mathlib

namespace OMA.S_mo_335769

open Matrix Polynomial

private lemma eval_zero_full {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    (full B).eval 0 = 1 := by
  unfold full
  have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : ℝ))
    ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X]))
  change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
  rw [hmap]
  have hm : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hm, Matrix.det_one]

private lemma eval_zero_reduced {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    (reduced A D).eval 0 = 1 := by
  unfold reduced
  have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : ℝ))
    ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
      (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1))
  change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
  rw [hmap]
  have hm : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
        (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hm, Matrix.det_one]

private lemma rootMultiplicity_pow_eq (u : ℝ) (p : ℝ[X]) (hp : p ≠ 0) (k : ℕ) :
    rootMultiplicity u (p ^ k) = k * rootMultiplicity u p := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    apply rootMultiplicity_eq_zero
    simp [IsRoot]
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih, add_mul, one_mul]

private lemma rootMultiplicity_one_sub_X_sq (u : ℝ) (hu : u = 1 ∨ u = -1) :
    rootMultiplicity u (1 - (X : ℝ[X]) ^ 2) = 1 := by
  have hfac : (1 : ℝ[X]) - X ^ 2 = C (-1 : ℝ) * ((X - C 1) * (X - C (-1))) := by
    simp only [map_neg, map_one]; ring
  have hCne : C (-1 : ℝ) ≠ 0 := by simp
  have h1ne : (X - C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have h2ne : (X - C (-1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
  have hprod_ne : (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) ≠ 0 := mul_ne_zero h1ne h2ne
  rw [hfac, rootMultiplicity_mul (mul_ne_zero hCne hprod_ne), rootMultiplicity_mul hprod_ne]
  have hmC : rootMultiplicity u (C (-1 : ℝ)) = 0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot]
  rw [hmC, zero_add]
  rcases hu with rfl | rfl
  · have hm1 : rootMultiplicity (1 : ℝ) (X - C (1 : ℝ)) = 1 := rootMultiplicity_X_sub_C_self
    have hm2 : rootMultiplicity (1 : ℝ) (X - C (-1 : ℝ)) = 0 := by
      apply rootMultiplicity_eq_zero
      simp [IsRoot]
    rw [hm1, hm2]
  · have hm1 : rootMultiplicity (-1 : ℝ) (X - C (1 : ℝ)) = 0 := by
      apply rootMultiplicity_eq_zero
      simp [IsRoot]
      norm_num
    have hm2 : rootMultiplicity (-1 : ℝ) (X - C (-1 : ℝ)) = 1 := rootMultiplicity_X_sub_C_self
    rw [hm1, hm2, zero_add]

private theorem main_proof : ∀ (n m : ℕ) (A D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (1 - X ^ 2) ^ n * full B = (1 - X ^ 2) ^ m * reduced A D →
    ∀ u : ℝ, u = 1 ∨ u = -1 →
      n + rootMultiplicity u (full B) = m + rootMultiplicity u (reduced A D) := by
  intro n m A D B hid u hu
  have hne_poly : (1 : ℝ[X]) - X ^ 2 ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  have hne_full : full B ≠ 0 := by
    intro h
    have := eval_zero_full B
    rw [h, eval_zero] at this
    exact zero_ne_one this
  have hne_red : reduced A D ≠ 0 := by
    intro h
    have := eval_zero_reduced A D
    rw [h, eval_zero] at this
    exact zero_ne_one this
  have hL : rootMultiplicity u ((1 - X ^ 2) ^ n * full B) = n + rootMultiplicity u (full B) := by
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hne_poly) hne_full),
      rootMultiplicity_pow_eq u _ hne_poly n, rootMultiplicity_one_sub_X_sq u hu, mul_one]
  have hR : rootMultiplicity u ((1 - X ^ 2) ^ m * reduced A D) = m + rootMultiplicity u (reduced A D) := by
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hne_poly) hne_red),
      rootMultiplicity_pow_eq u _ hne_poly m, rootMultiplicity_one_sub_X_sq u hu, mul_one]
  rw [← hL, ← hR, hid]

end OMA.S_mo_335769

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := OMA.S_mo_335769.main_proof
