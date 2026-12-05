import OMAStatements.S_oeis_a176967
import Mathlib

open PowerSeries OMA.S_oeis_a176967 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176967.main := by
  intro n hn
  have hsucc : ∀ n, ∃ x, aList (n + 1) = aList n ++ [x] := by
    intro n
    cases n with
    | zero => exact ⟨5, rfl⟩
    | succ n => exact ⟨_, rfl⟩
  have hlen : ∀ n, (aList n).length = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨x, hx⟩ := hsucc n
      rw [hx, List.length_append, ih]
      rfl
  have hpre : ∀ n p, p ≤ n → (aList n).getD p 0 = a p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain rfl : p = 0 := by omega
      rfl
    | succ n ih =>
      intro p hp
      by_cases h : p = n + 1
      · subst h
        rfl
      · obtain ⟨x, hx⟩ := hsucc n
        rw [hx, List.getD_append _ _ _ _ (by rw [hlen]; omega)]
        exact ih p (by omega)
  have hrec : ∀ n : ℕ, a (n + 2) = ∑ p ∈ Finset.range (n + 2), a p * a (n + 1 - p) - ((n : ℤ) + 2) + 1 := by
    intro n
    have h1 : aList (n + 2) = aList (n + 1) ++ [∑ p ∈ Finset.range (n + 2), (aList (n + 1)).getD p 0 * (aList (n + 1)).getD (n + 1 - p) 0 - ((n : ℤ) + 2) + 1] := rfl
    have h2 : a (n + 2) = (aList (n + 2)).getD (n + 2) 0 := rfl
    rw [h2, h1, List.getD_append_right _ _ _ _ (by rw [hlen])]
    rw [hlen, Nat.sub_self, List.getD_cons_zero]
    congr 2
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    rw [hpre _ _ (by omega), hpre _ _ (by omega)]
  obtain ⟨G, hGdef⟩ : ∃ G : ℚ⟦X⟧, G = PowerSeries.mk (fun n => (a n : ℚ)) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : ℚ⟦X⟧, H = PowerSeries.mk 1 := ⟨_, rfl⟩
  have hH : H * (1 - X) = 1 := by rw [hHdef]; exact mk_one_mul_one_sub_eq_one ℚ
  obtain ⟨H1, hH1⟩ : ∃ Z, d⁄dX ℚ H = Z := ⟨_, rfl⟩
  have hH1' : H1 * (1 - X) - H = 0 := by
    have := congrArg (d⁄dX ℚ) hH
    simp only [map_sub, Derivation.leibniz, derivative_X, smul_eq_mul, derivative_one, hH1] at this
    linear_combination this
  have θc0 : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hA : X * G ^ 2 - G + 1 + 4 * X - X * (X * H1) = 0 := by
    ext m
    rw [← hH1]
    match m with
    | 0 => simp [hGdef, show a 0 = 1 from rfl]
    | 1 =>
      have e1 : coeff 1 (X * G ^ 2) = 1 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, pow_two, coeff_mul]
        simp [hGdef, show a 0 = 1 from rfl]
      have e2 : coeff 1 (X * (X * d⁄dX ℚ H)) = 0 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, θc0]
        simp
      have e3 : coeff 1 G = 5 := by simp [hGdef, show a 1 = 5 from rfl]
      have e4 : coeff 1 ((4 : ℚ⟦X⟧) * X) = 4 := by
        rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm, coeff_C_mul]
        simp
      have e5 : coeff 1 (1 : ℚ⟦X⟧) = 0 := by rw [coeff_one]; simp
      simp only [map_sub, map_add, map_zero, e1, e2, e3, e4, e5]
      norm_num
    | k + 2 =>
      have e1 : coeff (k + 2) (X * G ^ 2) = ∑ p ∈ Finset.range (k + 2), (a p : ℚ) * (a (k + 1 - p) : ℚ) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, coeff_succ_X_mul, pow_two, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i G * coeff j G)]
        simp [hGdef]
      have e2 : coeff (k + 2) (X * (X * d⁄dX ℚ H)) = (k : ℚ) + 1 := by
        rw [show k + 2 = (k + 1) + 1 from rfl, coeff_succ_X_mul, θc0, hHdef]
        simp
      have e3 : coeff (k + 2) G = (a (k + 2) : ℚ) := by simp [hGdef]
      have e4 : coeff (k + 2) ((4 : ℚ⟦X⟧) * X) = 0 := by
        rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm, coeff_C_mul, coeff_X]
        simp
      have e5 : coeff (k + 2) (1 : ℚ⟦X⟧) = 0 := by rw [coeff_one]; simp
      simp only [map_sub, map_add, map_zero, e1, e2, e3, e4, e5, hrec k]
      push_cast
      ring
  have hN : (1 - X) ^ 2 * (X * H1) = X := by
    linear_combination (X * (1 - X)) * hH1' + X * hH
  have hQ : (1 - X) ^ 2 * (X * G ^ 2 - G + 1 + 4 * X) = X ^ 2 := by
    linear_combination (1 - X) ^ 2 * hA + X * hN
  obtain ⟨T, hTdef⟩ : ∃ T : ℚ⟦X⟧, T = (1 - X) * (1 - 2 * X * G) := ⟨_, rfl⟩
  have hT : T ^ 2 = (1 - X) ^ 2 * (1 - 4 * X - 16 * X ^ 2) + 4 * X ^ 3 := by
    linear_combination (T + (1 - X) * (1 - 2 * X * G)) * hTdef + 4 * X * hQ
  clear hsucc hlen hpre hrec hH hH1' hA hN hQ θc0 hH1 hHdef
  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>
    Derivation.map_natCast (d⁄dX ℚ) k
  obtain ⟨T1, hT1⟩ : ∃ Z, d⁄dX ℚ T = Z := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ Z, d⁄dX ℚ G = Z := ⟨_, rfl⟩
  have ne0c : ∀ F : ℚ⟦X⟧, constantCoeff F ≠ 0 → F ≠ 0 := by
    intro F hF h
    rw [h] at hF
    simp at hF
  have n2 : (2 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)
  have dT : 2 * T * T1 = (-64*X ^ 3 + 96*X ^ 2 - 14*X - 6) := by
    have := congrArg (d⁄dX ℚ) hT
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hG1] at this
    push_cast at this
    linear_combination this
  have rT : 2 * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1) * T1 - (-64*X ^ 3 + 96*X ^ 2 - 14*X - 6) * T = 0 := by
    linear_combination T * dT - 2 * T1 * hT
  have zT : (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp)
  have Q0 : (-2*X ^ 2 + 2*X) * (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) ^ 0 * G = (1 - X) + (-1) * T := by
    linear_combination hTdef
  have Q1 : (-2*X ^ 2 + 2*X) * (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) ^ 1 * G1 = (64*X ^ 6 - 256*X ^ 5 + 348*X ^ 4 - 160*X ^ 3 - 24*X ^ 2 + 32*X - 4) + (-36*X ^ 3 + 36*X ^ 2 - 20*X + 4) * T := by
    have := congrArg (d⁄dX ℚ) Q0
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hT1, hG1] at this
    push_cast at this
    linear_combination (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) * this - (128*X ^ 5 - 320*X ^ 4 + 184*X ^ 3 + 20*X ^ 2 - 32*X + 4) * Q0 + (2*X ^ 2 - 2*X) * rT
  have hd0 : (-2*X ^ 2 + 2*X : ℚ⟦X⟧) ≠ 0 := by
    have h : (2 * X * (1 - X) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (mul_ne_zero n2 X_ne_zero) (ne0c _ (by simp))
    intro h'
    exact h (by linear_combination h')
  have hm : ((2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (mul_ne_zero n2 hd0) zT
  have hL : (-9*X ^ 3 + 9*X ^ 2 - 5*X + 1) * G + (16*X ^ 6 - 48*X ^ 5 + 39*X ^ 4 - X ^ 3 - 7*X ^ 2 + X) * G1 - (-8*X ^ 4 + 24*X ^ 3 - 24*X ^ 2 + 5*X + 1) = 0 := by
    have h3 : ((-2*X ^ 2 + 2*X) * (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) ^ 1) * ((-9*X ^ 3 + 9*X ^ 2 - 5*X + 1) * G + (16*X ^ 6 - 48*X ^ 5 + 39*X ^ 4 - X ^ 3 - 7*X ^ 2 + X) * G1 - (-8*X ^ 4 + 24*X ^ 3 - 24*X ^ 2 + 5*X + 1)) = 0 := by
      linear_combination ((-9*X ^ 3 + 9*X ^ 2 - 5*X + 1) * (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) ^ 1) * Q0 + ((16*X ^ 6 - 48*X ^ 5 + 39*X ^ 4 - X ^ 3 - 7*X ^ 2 + X) * (2 * (-2*X ^ 2 + 2*X) * (-16*X ^ 4 + 32*X ^ 3 - 7*X ^ 2 - 6*X + 1)) ^ 0) * Q1
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hd0 (pow_ne_zero 1 hm))
  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hLθ : (C (1 : ℚ) * G + C (1 : ℚ) * (X * G1)) +
      X ^ 1 * (C (-5 : ℚ) * G + C (-7 : ℚ) * (X * G1)) +
      X ^ 2 * (C (9 : ℚ) * G + C (-1 : ℚ) * (X * G1)) +
      X ^ 3 * (C (-9 : ℚ) * G + C (39 : ℚ) * (X * G1)) +
      X ^ 4 * (C (-48 : ℚ) * (X * G1)) +
      X ^ 5 * (C (16 : ℚ) * (X * G1)) = C (1 : ℚ) * X ^ 0 + C (5 : ℚ) * X ^ 1 + C (-24 : ℚ) * X ^ 2 + C (24 : ℚ) * X ^ 3 + C (-8 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_ofNat, map_one]
    linear_combination hL
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have key := congrArg (coeff (j + 5)) hLθ
  subst hG1
  simp only [map_add, map_zero, coeff_C_mul, coeff_X_pow_mul', θc, coeff_X_pow] at key
  have e1 : j + 5 - 1 = j + 4 := by omega
  have c1 : 1 ≤ j + 5 := by omega
  have e2 : j + 5 - 2 = j + 3 := by omega
  have c2 : 2 ≤ j + 5 := by omega
  have e3 : j + 5 - 3 = j + 2 := by omega
  have c3 : 3 ≤ j + 5 := by omega
  have e4 : j + 5 - 4 = j + 1 := by omega
  have c4 : 4 ≤ j + 5 := by omega
  have e5 : j + 5 - 5 = j := by omega
  have c5 : 5 ≤ j + 5 := by omega
  have d0 : ¬ (j + 5 = 0) := by omega
  have d1 : ¬ (j + 5 = 1) := by omega
  have d2 : ¬ (j + 5 = 2) := by omega
  have d3 : ¬ (j + 5 = 3) := by omega
  have d4 : ¬ (j + 5 = 4) := by omega
  simp only [if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_pos c4, e4, if_pos c5, e5, if_neg d0, if_neg d1, if_neg d2, if_neg d3, if_neg d4] at key
  rw [e1, e2, e3, e4, e5]
  simp only [hGdef, coeff_mk] at key
  apply Int.cast_injective (α := ℚ)
  push_cast at key ⊢
  linear_combination key
