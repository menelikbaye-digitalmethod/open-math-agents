import OMAStatements.S_oeis_a277604

/-! Proof: an explicit solution is built from the Catalan series (sqrt(1-4k x^2) = 1 - 2k x^2 C(k x^2)), any solution equals it, and both sides of the conjecture satisfy u(n+1) = (4k+1) u(n) - 2 k^(n+1) Catalan(n), u(0) = 1. -/

namespace OMA.S_oeis_a277604

open PowerSeries
open Finset

theorem b_cb (n m : ℕ) : a046521 n m = (n.centralBinom * n.choose m : ℚ) / m.centralBinom := by
  unfold a046521; rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]

theorem cb_succ (n : ℕ) : ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) * n.centralBinom / (n + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.succ_mul_centralBinom_succ n
  exact_mod_cast (by rw [mul_comm]; exact this)

theorem b_rec (n i : ℕ) (hi : i ≤ n) :
    a046521 (n + 1) (i + 1) = a046521 n i + 4 * a046521 n (i + 1) := by
  rw [b_cb, b_cb, b_cb, cb_succ, cb_succ]
  have f2 : ((n + 1).choose (i + 1) : ℚ) = (n + 1) * n.choose i / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  have f4 : (n.choose (i + 1) : ℚ) = n.choose i * (n - i) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_succ_right_eq n i
    have h' : ((n - i : ℕ) : ℚ) = n - i := by push_cast [Nat.cast_sub hi]; ring
    rw [← h']; exact_mod_cast this
  rw [f2, f4]
  have := Nat.centralBinom_ne_zero i
  have h1 : (i.centralBinom : ℚ) ≠ 0 := by exact_mod_cast this
  field_simp
  ring

theorem b_zero (n : ℕ) : a046521 n 0 = n.centralBinom := by
  rw [b_cb]; simp

theorem b_over (n : ℕ) : a046521 n (n + 1) = 0 := by
  rw [b_cb, Nat.choose_succ_self]; simp

/-- the conjectured sum -/
noncomputable def U (k n : ℕ) : ℚ := ∑ i ∈ range (n + 1), a046521 n i * (k : ℚ) ^ (n - i)

theorem U_zero (k : ℕ) : U k 0 = 1 := by simp [U, b_zero]

theorem U_succ (k n : ℕ) :
    U k (n + 1) = (4 * k + 1) * U k n - 2 * (k : ℚ) ^ (n + 1) * catalan n := by
  unfold U
  rw [sum_range_succ', b_zero, Nat.sub_zero]
  have hs : ∀ i ∈ range (n + 1), a046521 (n + 1) (i + 1) * (k : ℚ) ^ (n + 1 - (i + 1)) =
      a046521 n i * (k : ℚ) ^ (n - i) + 4 * k * (a046521 n (i + 1) * (k : ℚ) ^ (n - (i + 1))) +
      (if i = n then -4 * k * (a046521 n (n + 1) * 1) else 0) := by
    intro i hi; rw [mem_range] at hi
    rw [b_rec n i (by omega), show n + 1 - (i + 1) = n - i by omega]
    split_ifs with h
    · subst h; rw [b_over]; ring
    · rw [show n - i = (n - (i + 1)) + 1 by omega]; ring
  rw [sum_congr rfl hs, sum_add_distrib, sum_add_distrib, sum_ite_eq' (range (n + 1)) n, if_pos (by simp),
    b_over, ← mul_sum]
  have h2 : ∑ i ∈ range (n + 1), a046521 n (i + 1) * (k : ℚ) ^ (n - (i + 1)) =
      ∑ i ∈ range (n + 1), a046521 n i * (k : ℚ) ^ (n - i) - n.centralBinom * (k : ℚ) ^ n := by
    rw [sum_range_succ' (fun i => a046521 n i * (k : ℚ) ^ (n - i)), b_zero, Nat.sub_zero,
      sum_range_succ (fun i => a046521 n (i + 1) * (k : ℚ) ^ (n - (i + 1))), b_over]
    ring
  have hc : ((n + 1).centralBinom : ℚ) = 4 * n.centralBinom - 2 * catalan n := by
    rw [cb_succ]
    have := succ_mul_catalan_eq_centralBinom n
    have h' : (catalan n : ℚ) = n.centralBinom / (n + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast (by rw [mul_comm]; exact this)
    rw [h']; field_simp; ring
  rw [hc]
  linear_combination (4 * (k : ℚ)) * h2

/-- Catalan series over ℚ. -/
noncomputable def Cq : PowerSeries ℚ := map (Nat.castRingHom ℚ) catalanSeries

theorem hC : Cq = 1 + X * Cq ^ 2 := by
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  unfold Cq; linear_combination -h

theorem coeff_Cq (n : ℕ) : coeff n Cq = catalan n := by
  simp [Cq, catalanSeries_coeff]

section
variable (k : ℕ)

noncomputable def Ck : PowerSeries ℚ := rescale (k : ℚ) Cq

theorem hCk : Ck k = 1 + C (k : ℚ) * X * Ck k ^ 2 := by
  have h := congrArg (rescale (k : ℚ)) hC
  simp only [map_add, map_mul, map_pow, rescale_X, map_one] at h
  unfold Ck; exact h

noncomputable def S : PowerSeries ℚ := 1 - 2 * C (k : ℚ) * X * Ck k

theorem hS : S k ^ 2 = 1 - 4 * C (k : ℚ) * X := by
  unfold S; linear_combination (-4 * C (k : ℚ) * X) * hCk k

noncomputable def D : PowerSeries ℚ := 1 - C (4 * k + 1 : ℚ) * X

theorem cD : constantCoeff (D k) = 1 := by simp [D]

noncomputable def Di : PowerSeries ℚ := (D k)⁻¹

theorem hD : D k * Di k = 1 := PowerSeries.mul_inv_cancel _ (by rw [cD]; exact one_ne_zero)

noncomputable def Ahat : PowerSeries ℚ :=
  expand 2 two_ne_zero (S k * Di k) + X * expand 2 two_ne_zero (Di k)

theorem Ahat_isA : IsA k (Ahat k) := by
  set e := expand (R := ℚ) 2 two_ne_zero
  have hq : e (Di k) * e (D k) = 1 := by rw [← map_mul, mul_comm, hD, map_one]
  have hp : e (S k * Di k) * e (D k) = e (S k) := by
    rw [← map_mul, mul_assoc, mul_comm (Di k), hD, mul_one]
  have hSe : e (S k) ^ 2 = 1 - 4 * C (k : ℚ) * X ^ 2 := by
    rw [← map_pow, hS]
    simp only [e, map_sub, map_one, map_mul, expand_X, expand_C, map_ofNat]
  have hDe : e (D k) = 1 - C (4 * k + 1 : ℚ) * X ^ 2 := by
    simp only [D, map_sub, map_one, map_mul, e, expand_X]
    rw [expand_C]
  have cc : constantCoeff (Ahat k) = 1 := by
    have h1 := congrArg constantCoeff (hD k)
    rw [map_mul, cD, one_mul, map_one] at h1
    unfold Ahat
    simp only [map_add, map_mul, constantCoeff_X, add_zero, constantCoeff_expand, h1,
      mul_one]
    simp [S]
  refine ⟨cc, ?_⟩
  have hAD : Ahat k * e (D k) = e (S k) + X := by
    unfold Ahat; rw [add_mul, hp, mul_assoc, hq, mul_one]
  have hne : e (D k) ≠ 0 := by
    intro h; rw [h, mul_zero] at hq; exact zero_ne_one hq
  have h1 : (Ahat k ^ 2 * e (D k)) * e (D k) = (1 + 2 * X * Ahat k) * e (D k) := by
    have : (Ahat k ^ 2 * e (D k)) * e (D k) = (Ahat k * e (D k)) ^ 2 := by ring
    rw [this, add_mul, mul_assoc, hAD, hDe]
    rw [hDe] at hAD
    have hC4 : C (4 * k + 1 : ℚ) = 4 * C (k : ℚ) + 1 := by
      simp only [map_add, map_mul, map_one, map_ofNat]
    linear_combination hSe + X ^ 2 * hC4
  have h2 := mul_right_cancel₀ hne h1
  rw [hDe] at h2
  rw [smul_eq_C_mul]
  linear_combination h2

theorem uniq (A B : PowerSeries ℚ) (hA : IsA k A) (hB : IsA k B) : A = B := by
  have h : (A - B) * ((A + B) * (1 - C (4 * k + 1 : ℚ) * X ^ 2) - 2 * X) = 0 := by
    have e1 := hA.2; have e2 := hB.2
    rw [smul_eq_C_mul] at e1 e2
    linear_combination e1 - e2
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    simp [hA.1, hB.1] at this

theorem coeff_Ahat (n : ℕ) : coeff (2 * n) (Ahat k) = coeff n (S k * Di k) := by
  unfold Ahat
  rw [map_add, coeff_expand_mul]
  rcases n with _ | m
  · simp
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
    simp

theorem u_zero : coeff 0 (S k * Di k) = 1 := by
  have h1 := congrArg constantCoeff (hD k)
  rw [map_mul, cD, one_mul, map_one] at h1
  rw [coeff_zero_eq_constantCoeff, map_mul, h1]; simp [S]

theorem u_succ (n : ℕ) : coeff (n + 1) (S k * Di k) =
    (4 * k + 1) * coeff n (S k * Di k) - 2 * (k : ℚ) ^ (n + 1) * catalan n := by
  have hP : (S k * Di k) * D k = S k := by rw [mul_assoc, mul_comm (Di k), hD, mul_one]
  have h := congrArg (coeff (n + 1)) hP
  unfold D at h
  have hh : S k * Di k * (1 - C (4 * k + 1 : ℚ) * X) =
      S k * Di k - C (4 * k + 1 : ℚ) * (X * (S k * Di k)) := by ring
  rw [hh, map_sub, coeff_C_mul, coeff_succ_X_mul] at h
  have hx : (2 : ℚ⟦X⟧) * C (k : ℚ) * X * Ck k = X * (C (2 * k : ℚ) * Ck k) := by
    rw [map_mul, map_ofNat]; ring
  have hs : coeff (n + 1) (S k) = -2 * (k : ℚ) ^ (n + 1) * catalan n := by
    unfold S
    rw [map_sub, hx, coeff_succ_X_mul, coeff_C_mul, Ck, coeff_rescale, coeff_Cq, coeff_one,
      if_neg (by omega)]
    ring
  rw [hs] at h
  linear_combination h

end

theorem solution_main :
    (∀ k : ℕ, ∃ A : PowerSeries ℚ, IsA k A) ∧
    (∀ k : ℕ, ∀ A : PowerSeries ℚ, IsA k A → ∀ n : ℕ,
      coeff (2 * n) A = ∑ i ∈ Finset.range (n + 1), a046521 n i * (k : ℚ) ^ (n - i)) := by
  refine ⟨fun k => ⟨Ahat k, Ahat_isA k⟩, fun k A hA n => ?_⟩
  rw [uniq k A (Ahat k) hA (Ahat_isA k), coeff_Ahat]
  show _ = U k n
  induction n with
  | zero => rw [u_zero, U_zero]
  | succ n ih => rw [u_succ, U_succ, ih]

end OMA.S_oeis_a277604

theorem OMA.solution : type_of% @OMA.S_oeis_a277604.main := OMA.S_oeis_a277604.solution_main
