import OMAStatements.S_oeis_a365095

/- The Omega Institute previously published the perturbation argument and the
integral triangular construction for this conjecture.
https://www.trureturing.org/research/oeis-a365095-perturbed-diagonal-square-divisibility/
-/

namespace OMA.S_oeis_a365095

open PowerSeries

private theorem pow_add_remainder {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ∃ r : R, (a + b) ^ (m + 1) = a ^ (m + 1) +
      ((m + 1 : ℕ) : R) * a ^ m * b + b ^ 2 * r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨(a + b) * r + ((m + 1 : ℕ) : R) * a ^ m, ?_⟩
      rw [pow_succ (a + b) (m + 1), hr, pow_succ a (m + 1), pow_succ a m]
      simp only [Nat.cast_succ]
      ring

private noncomputable def base (F : PowerSeries ℤ) (n : ℕ) (k : ℤ) : PowerSeries ℤ :=
  invOfUnit F 1 + C (k * (n : ℤ) - 1) * X * F

private theorem diagonal_eq_coeff_pow {F : PowerSeries ℤ} (hF : constantCoeff F = 1)
    (n : ℕ) (k : ℤ) : diagonal F n k = coeff (n - 1) (base F n k ^ n) := by
  have hi : F * invOfUnit F 1 = 1 := mul_invOfUnit F 1 (by simpa using hF)
  have hb : (1 + C (k * (n : ℤ) - 1) * X * F ^ 2) * invOfUnit F 1 =
      base F n k := by
    unfold base
    rw [add_mul, one_mul]
    congr 1
    calc
      C (k * (n : ℤ) - 1) * X * F ^ 2 * invOfUnit F 1 =
          C (k * (n : ℤ) - 1) * X * F * (F * invOfUnit F 1) := by ring
      _ = _ := by rw [hi, mul_one]
  rw [diagonal, ← mul_pow, hb]

/-- The degree-m coefficient of the (m+1)st power changes by −(m+1)
times the degree-m change in the input series. -/
private theorem diagonal_shift {F G W : PowerSeries ℤ}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1)
    {m : ℕ} (hm : 0 < m) (k : ℤ) (h : G - F = X ^ m * W) :
    diagonal G (m + 1) k = diagonal F (m + 1) k -
      ((m + 1 : ℕ) : ℤ) * constantCoeff W := by
  let c := C (k * ((m + 1 : ℕ) : ℤ) - 1) * (X : PowerSeries ℤ)
  let U := invOfUnit F 1
  let V := invOfUnit G 1
  have hFU : F * U = 1 := mul_invOfUnit F 1 (by simpa using hF)
  have hGV : G * V = 1 := mul_invOfUnit G 1 (by simpa using hG)
  have hInv : V - U = -(G - F) * U * V := by
    calc
      V - U = (F * U) * V - (G * V) * U := by rw [hFU, hGV, one_mul, one_mul]
      _ = _ := by ring
  let D := W * (c - U * V)
  have hBase : base G (m + 1) k = base F (m + 1) k + X ^ m * D := by
    have hSub : V + c * G - (U + c * F) = X ^ m * D := by
      calc
        _ = (V - U) + c * (G - F) := by ring
        _ = _ := by rw [hInv, h]; unfold D; ring
    change V + c * G = U + c * F + X ^ m * D
    linear_combination hSub
  obtain ⟨r, hr⟩ := pow_add_remainder (base F (m + 1) k) (X ^ m * D) m
  have hPow : base G (m + 1) k ^ (m + 1) = base F (m + 1) k ^ (m + 1) +
      X ^ m * (((m + 1 : ℕ) : PowerSeries ℤ) * base F (m + 1) k ^ m * D +
        X ^ m * D ^ 2 * r) := by
    rw [hBase, hr]
    ring
  rw [diagonal_eq_coeff_pow hG, diagonal_eq_coeff_pow hF, hPow, map_add]
  simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, base, D, c, U, V,
    Nat.ne_of_gt hm, sub_eq_add_neg]

/-- Differentiate the (m+2)nd power. The adjacent integers m+1 and m+2
force the degree-(m+1) coefficient to be a multiple of m+2. -/
private theorem dvd_coeff_pow (F : PowerSeries ℤ) (m : ℕ) :
    ((m + 2 : ℕ) : ℤ) ∣ coeff (m + 1) (F ^ (m + 2)) := by
  let q := coeff (m + 1) (F ^ (m + 2))
  let t := coeff m (F ^ (m + 2 - 1) * derivative ℤ F)
  have hd := coeff_derivative (F ^ (m + 2)) m
  rw [derivative_pow, mul_assoc, ← map_natCast C, coeff_C_mul] at hd
  change ((m + 2 : ℕ) : ℤ) * t = q * ((m : ℤ) + 1) at hd
  refine ⟨q - t, ?_⟩
  change q = ((m + 2 : ℕ) : ℤ) * (q - t)
  push_cast at hd ⊢
  linear_combination hd

private theorem coeff_truncation_stable {d i : ℕ} (h : d ≤ i) :
    coeff d (truncation i) = coeff d (truncation d) := by
  induction i with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ i ih =>
      by_cases he : d = i + 1
      · rw [he]
      · rw [truncation, map_add, coeff_monomial, if_neg he, add_zero]
        exact ih (by omega)

private theorem constantCoeff_truncation (i : ℕ) : constantCoeff (truncation i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncation_stable (Nat.zero_le i),
    coeff_zero_eq_constantCoeff_apply, truncation, constantCoeff_one]

private theorem constantCoeff_A : constantCoeff A = 1 := by
  simpa [A, coeff_zero_eq_constantCoeff_apply] using constantCoeff_truncation 0

private theorem diagonal_truncation (d : ℕ) : diagonal (truncation (d + 1)) (d + 2) 1 = 0 := by
  let q := diagonal (truncation d) (d + 2) 1
  let n : ℤ := ((d + 2 : ℕ) : ℤ)
  have hdvd : n ∣ q := by
    change ((d + 2 : ℕ) : ℤ) ∣ diagonal (truncation d) (d + 2) 1
    rw [diagonal_eq_coeff_pow (constantCoeff_truncation d)]
    exact dvd_coeff_pow _ d
  have he : truncation (d + 1) - truncation d = X ^ (d + 1) * C (q / n) := by
    rw [truncation, add_sub_cancel_left]
    ext j
    rw [mul_comm, coeff_C_mul_X_pow, coeff_monomial]
  have h := diagonal_shift (constantCoeff_truncation d) (constantCoeff_truncation (d + 1))
    (m := d + 1) (by omega) 1 he
  change diagonal (truncation (d + 1)) (d + 2) 1 =
    q - n * constantCoeff (C (q / n)) at h
  rw [h, constantCoeff_C, mul_comm n, Int.ediv_mul_cancel hdvd, sub_self]

private theorem A_defining (m : ℕ) (hm : 0 < m) : diagonal A (m + 1) 1 = 0 := by
  obtain ⟨W, hW⟩ : (X : PowerSeries ℤ) ^ (m + 1) ∣ A - truncation m := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, A, coeff_mk, coeff_truncation_stable (by omega : j ≤ m), sub_self]
  have h := diagonal_shift (constantCoeff_truncation m) constantCoeff_A hm 1
    (W := X * W) (by rw [hW, pow_succ, mul_assoc])
  rw [map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero] at h
  rw [h]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact diagonal_truncation d

end OMA.S_oeis_a365095

open PowerSeries OMA.S_oeis_a365095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365095.main := by
  intro n hn k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  by_cases hm : m = 0
  · subst m
    simp
  have hdef := A_defining m (Nat.pos_of_ne_zero hm)
  let B := base A (m + 1) 1
  let D := C (k - 1) * X * A
  let N : PowerSeries ℤ := ((m + 1 : ℕ) : PowerSeries ℤ)
  have hc : C (k * ((m + 1 : ℕ) : ℤ) - 1) =
      C (((m + 1 : ℕ) : ℤ) - 1) + N * C (k - 1) := by
    dsimp only [N]
    rw [← map_natCast C, ← map_mul, ← map_add]
    congr 1
    ring
  have hBase : base A (m + 1) k = B + N * D := by
    unfold B D base
    rw [one_mul, hc]
    ring
  obtain ⟨r, hr⟩ := pow_add_remainder B (N * D) m
  have hPow : base A (m + 1) k ^ (m + 1) =
      B ^ (m + 1) + C (((m + 1 : ℕ) : ℤ) ^ 2) * (B ^ m * D + D ^ 2 * r) := by
    rw [hBase, hr, map_pow, map_natCast]
    change B ^ (m + 1) + N * B ^ m * (N * D) + (N * D) ^ 2 * r = _
    ring
  refine ⟨coeff m (B ^ m * D + D ^ 2 * r), ?_⟩
  rw [diagonal_eq_coeff_pow constantCoeff_A, hPow, map_add, coeff_C_mul]
  rw [diagonal_eq_coeff_pow constantCoeff_A] at hdef
  simpa [B, hdef]
