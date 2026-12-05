import OMAStatements.S_oeis_a168506
import Mathlib

open PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a168506.main := by
  intro T W G hT hT0 hW hW0 hG hG0 n hn
  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>
    Derivation.map_natCast (d⁄dX ℚ) k
  obtain ⟨T1, hT1⟩ : ∃ T1, d⁄dX ℚ T = T1 := ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W1, d⁄dX ℚ W = W1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2, d⁄dX ℚ W1 = W2 := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W3, d⁄dX ℚ W2 = W3 := ⟨_, rfl⟩
  have ne0 : ∀ F : ℚ⟦X⟧, constantCoeff F = 1 → F ≠ 0 := by
    intro F hF h
    rw [h] at hF
    simp at hF
  have ne0c : ∀ F : ℚ⟦X⟧, constantCoeff F ≠ 0 → F ≠ 0 := by
    intro F hF h
    rw [h] at hF
    simp at hF
  have n2 : (2 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)
  have n8 : (8 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)
  have cT : constantCoeff T = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hT0
  have cW : constantCoeff W = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hW0
  have hc : (1 - 4*X : ℚ⟦X⟧) ≠ 0 := ne0 _ (by simp)
  have hS : (1 - 4*X + 4*X*T) ≠ 0 := ne0 _ (by simp)
  have hWne : W ≠ 0 := ne0 _ cW
  have dT : 2 * T * T1 = -4 := by
    have := congrArg (d⁄dX ℚ) hT
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hW1, hW2, hW3] at this
    push_cast at this
    linear_combination this
  have r1 : (1 - 4*X) * T1 + 2 * T = 0 := by
    have h2 : (2 : ℚ⟦X⟧) * ((1 - 4*X) * T1 + 2 * T) = 0 := by
      linear_combination T * dT - 2 * T1 * hT
    exact (mul_eq_zero.mp h2).resolve_left n2
  have dW : 2 * W * W1 = -4 + 4 * T + 4 * X * T1 := by
    have := congrArg (d⁄dX ℚ) hW
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hW1, hW2, hW3] at this
    push_cast at this
    linear_combination this
  have q1 : 2 * (1 - 4*X) * (1 - 4*X + 4*X*T) * W1 = (-24*T*X + 4*T + 16*X - 4) * W := by
    have h2 : W * (2 * (1 - 4*X) * (1 - 4*X + 4*X*T) * W1 - (-24*T*X + 4*T + 16*X - 4) * W) = 0 := by
      linear_combination ((1 - 4*X) * (1 - 4*X + 4*X*T)) * dW - (-24*T*X + 4*T + 16*X - 4) * hW + (4 * X * (1 - 4*X + 4*X*T)) * r1
    have := (mul_eq_zero.mp h2).resolve_left hWne
    linear_combination this
  have q2 : 4 * (1 - 4*X) ^ 2 * (1 - 4*X + 4*X*T) ^ 2 * W2 = (-192*T ^ 2*X ^ 2 + 64*T ^ 2*X - 16*T ^ 2 + 384*T*X ^ 2 - 96*T*X - 256*X ^ 2 + 128*X - 16) * W := by
    have := congrArg (d⁄dX ℚ) q1
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hW1, hW2, hW3] at this
    push_cast at this
    linear_combination (2 * (1 - 4*X + 4*X*T) * (1 - 4*X)) * this + (-192*T*W*X ^ 2 + 32*T*W*X + 256*T*W1*X ^ 3 - 64*T*W1*X ^ 2 + 192*W*X ^ 2 - 80*W*X + 8*W - 256*W1*X ^ 3 + 128*W1*X ^ 2 - 16*W1*X) * r1 + (56*T*X - 4*T - 48*X + 12) * q1
  have q3 : 8 * (1 - 4*X) ^ 3 * (1 - 4*X + 4*X*T) ^ 3 * W3 = (-7680*T ^ 3*X ^ 3 + 3840*T ^ 3*X ^ 2 - 1920*T ^ 3*X + 192*T ^ 3 + 24576*T ^ 2*X ^ 3 - 7680*T ^ 2*X ^ 2 + 1152*T ^ 2*X - 192*T ^ 2 - 30720*T*X ^ 3 + 15360*T*X ^ 2 - 1920*T*X + 12288*X ^ 3 - 9216*X ^ 2 + 2304*X - 192) * W := by
    have := congrArg (d⁄dX ℚ) q2
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hW1, hW2, hW3] at this
    push_cast at this
    linear_combination (2 * (1 - 4*X + 4*X*T) * (1 - 4*X)) * this + (-3072*T ^ 2*W*X ^ 3 + 1024*T ^ 2*W*X ^ 2 - 256*T ^ 2*W*X - 16384*T ^ 2*W2*X ^ 5 + 8192*T ^ 2*W2*X ^ 4 - 1024*T ^ 2*W2*X ^ 3 + 6144*T*W*X ^ 3 - 2560*T*W*X ^ 2 + 512*T*W*X - 64*T*W + 32768*T*W2*X ^ 5 - 24576*T*W2*X ^ 4 + 6144*T*W2*X ^ 3 - 512*T*W2*X ^ 2 - 3072*W*X ^ 3 + 1536*W*X ^ 2 - 192*W*X - 16384*W2*X ^ 5 + 16384*W2*X ^ 4 - 6144*W2*X ^ 3 + 1024*W2*X ^ 2 - 64*W2*X) * r1 + (160*T*X - 16*T - 128*X + 32) * q2 + (-192*T ^ 2*X ^ 2 + 64*T ^ 2*X - 16*T ^ 2 + 384*T*X ^ 2 - 96*T*X - 256*X ^ 2 + 128*X - 16) * q1
  have hL : (-256*X ^ 7 + 64*X ^ 6 + 32*X ^ 5 - 12*X ^ 4 + X ^ 3) * W3 + (-256*X ^ 6 + 32*X ^ 5 - 64*X ^ 4 + 34*X ^ 3 - 4*X ^ 2) * W2 + (-48*X ^ 5 - 272*X ^ 4 + 68*X ^ 3) * W1 + (48*X ^ 4 + 200*X ^ 3 - 32*X ^ 2) * W = 0 := by
    have h3 : (8 * (1 - 4*X) ^ 3 * (1 - 4*X + 4*X*T) ^ 3) * ((-256*X ^ 7 + 64*X ^ 6 + 32*X ^ 5 - 12*X ^ 4 + X ^ 3) * W3 + (-256*X ^ 6 + 32*X ^ 5 - 64*X ^ 4 + 34*X ^ 3 - 4*X ^ 2) * W2 + (-48*X ^ 5 - 272*X ^ 4 + 68*X ^ 3) * W1 + (48*X ^ 4 + 200*X ^ 3 - 32*X ^ 2) * W) = 0 := by
      linear_combination (-256*X ^ 7 + 64*X ^ 6 + 32*X ^ 5 - 12*X ^ 4 + X ^ 3) * q3 + ((-256*X ^ 6 + 32*X ^ 5 - 64*X ^ 4 + 34*X ^ 3 - 4*X ^ 2) * 2 * (1 - 4*X) * (1 - 4*X + 4*X*T)) * q2 +
        ((-48*X ^ 5 - 272*X ^ 4 + 68*X ^ 3) * 4 * (1 - 4*X) ^ 2 * (1 - 4*X + 4*X*T) ^ 2) * q1 + ((163840*T*X ^ 9 - 565248*T*X ^ 8 + 632832*T*X ^ 7 - 333312*T*X ^ 6 + 91392*T*X ^ 5 - 12672*T*X ^ 4 + 704*T*X ^ 3 - 65536*X ^ 9 + 360448*X ^ 8 - 516096*X ^ 7 + 344064*X ^ 6 - 125184*X ^ 5 + 25728*X ^ 4 - 2816*X ^ 3 + 128*X ^ 2) * W) * hT
    have h8 : (8 * (1 - 4*X) ^ 3 * (1 - 4*X + 4*X*T) ^ 3 : ℚ⟦X⟧) ≠ 0 :=
      mul_ne_zero (mul_ne_zero n8 (pow_ne_zero 3 hc)) (pow_ne_zero 3 hS)
    exact (mul_eq_zero.mp h3).resolve_left h8
  have hθ2 : X * d⁄dX ℚ (X * W1) = X * W1 + X ^ 2 * W2 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, hW2]
    ring
  have hθ3 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)) = X * W1 + 3 * X ^ 2 * W2 + X ^ 3 * W3 := by
    simp only [Derivation.leibniz, map_add, derivative_X, smul_eq_mul, hW2, hW3, derivative_one]
    ring
  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hLθ : (C (6 : ℚ) * (X * W1) + C (-7 : ℚ) * (X * d⁄dX ℚ (X * W1)) + C (1 : ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)))) +
      X * (C (-58 : ℚ) * (X * W1) + C (70 : ℚ) * (X * d⁄dX ℚ (X * W1)) + C (-12 : ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)))) +
      X ^ 2 * (C (-32 : ℚ) * W + C (196 : ℚ) * (X * W1) + C (-160 : ℚ) * (X * d⁄dX ℚ (X * W1)) + C (32 : ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)))) +
      X ^ 3 * (C (200 : ℚ) * W + C (-176 : ℚ) * (X * W1) + C (-160 : ℚ) * (X * d⁄dX ℚ (X * W1)) + C (64 : ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)))) +
      X ^ 4 * (C (48 : ℚ) * W + C (-304 : ℚ) * (X * W1) + C (512 : ℚ) * (X * d⁄dX ℚ (X * W1)) + C (-256 : ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * W1)))) = 0 := by
    rw [hθ3, hθ2]
    simp only [map_neg, map_ofNat, map_one]
    linear_combination hL
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have key := congrArg (coeff (j + 5)) hLθ
  subst hW3 hW2 hW1
  have hWG : W = 1 - (G + G) := by linear_combination hG
  have hw : ∀ k, coeff (k + 1) W = -2 * coeff (k + 1) G := by
    intro k
    have h1 : coeff (k + 1) (1 : ℚ⟦X⟧) = 0 := by rw [coeff_one]; simp
    rw [hWG, map_sub, map_add, h1]
    ring
  have w5 : coeff (j + 5) W = -2 * coeff (j + 5) G := hw (j + 4)
  have w4 : coeff (j + 4) W = -2 * coeff (j + 4) G := hw (j + 3)
  have w3 : coeff (j + 3) W = -2 * coeff (j + 3) G := hw (j + 2)
  have w2 : coeff (j + 2) W = -2 * coeff (j + 2) G := hw (j + 1)
  have w1 : coeff (j + 1) W = -2 * coeff (j + 1) G := hw j
  simp only [map_add, map_zero, coeff_C_mul, coeff_X_pow_mul', θc] at key
  rw [show j + 5 = (j + 4) + 1 from rfl, coeff_succ_X_mul] at key
  simp only [map_add, coeff_C_mul, θc] at key
  have e2 : j + 4 + 1 - 2 = j + 3 := by omega
  have e3 : j + 4 + 1 - 3 = j + 2 := by omega
  have e4 : j + 4 + 1 - 4 = j + 1 := by omega
  have c2 : 2 ≤ j + 4 + 1 := by omega
  have c3 : 3 ≤ j + 4 + 1 := by omega
  have c4 : 4 ≤ j + 4 + 1 := by omega
  simp only [if_pos c2, if_pos c3, if_pos c4, e2, e3, e4] at key
  have f1 : j + 5 - 1 = j + 4 := by omega
  have f2 : j + 5 - 2 = j + 3 := by omega
  have f3 : j + 5 - 3 = j + 2 := by omega
  have f4 : j + 5 - 4 = j + 1 := by omega
  rw [f1, f2, f3, f4]
  simp only [Nat.add_assoc, Nat.reduceAdd] at key
  rw [w5, w4, w3, w2, w1] at key
  push_cast at key ⊢
  linear_combination (-1 / 2 : ℚ) * key
