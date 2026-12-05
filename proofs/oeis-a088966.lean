import OMAStatements.S_oeis_a088966

/-! The continued fraction collapses: Q(k) = 1 + x*(2*Q(k+1) + 2^k), which is solved by
Q(k) = 1/(1-2x) + 2^k*x/(1-4x). Its coefficients give a(n+1) = 2^(n+1) + 4^n for all n, but
4374 = 2*3^7 is a term (with m = 35) and is not of that form. -/

open PowerSeries

namespace A088966Aux

open OMA.S_oeis_a088966

theorem G_eq (c : ℚ) : mk (fun n => c ^ n) = 1 + X * (C c * mk fun n => c ^ n) := by
  ext (_ | n) <;> simp [coeff_succ_X_mul, pow_succ, mul_comm]

noncomputable def Qs (k : ℕ) : ℚ⟦X⟧ := mk (fun n => (2 : ℚ) ^ n) + 2 ^ k * X * mk fun n => (4 : ℚ) ^ n

noncomputable def W (k : ℕ) : ℚ⟦X⟧ := (2 + 2 ^ k * (Qs (k + 1))⁻¹)⁻¹

theorem cQ (k : ℕ) : constantCoeff (Qs k) = 1 := by
  rw [Qs, ← coeff_zero_eq_constantCoeff_apply]
  simp

theorem Qs_rec (k : ℕ) : Qs k = 1 + X * (2 * Qs (k + 1) + 2 ^ k) := by
  have h2 := G_eq 2
  have h4 := G_eq 4
  rw [map_ofNat] at h2 h4
  unfold Qs
  linear_combination h2 + (2 ^ k * X) * h4

end A088966Aux

open OMA.S_oeis_a088966 A088966Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a088966.main := by
  intro h
  have hR : ∀ k, (Qs (k + 1))⁻¹ * Qs (k + 1) = 1 := fun k =>
    PowerSeries.inv_mul_cancel _ (by rw [cQ]; norm_num)
  have hV : ∀ k, W k * (2 + 2 ^ k * (Qs (k + 1))⁻¹) = 1 := fun k =>
    PowerSeries.inv_mul_cancel _ (ne_of_gt (by
      rw [map_add, map_mul, constantCoeff_inv, cQ]; simp only [map_ofNat, map_pow, inv_one, mul_one]
      positivity))
  have key := h Qs _ (fun k => 2 * W k) (fun k => Qs k - 1) hR
    (fun k => by linear_combination (2 * X) * hV k)
    (fun k => by
      rw [Qs_rec k]
      linear_combination (-2 * X * Qs (k + 1)) * hV k + (2 * 2 ^ k * W k * X) * hR k)
    (fun k => by ring)
  have hcoef : ∀ n, (a (n + 1) : ℚ) = 2 ^ (n + 1) + 4 ^ n := fun n => by
    have e := congrArg (coeff (n + 1)) key
    rw [coeff_succ_X_mul, coeff_mk] at e
    simp [e, Qs, coeff_succ_X_mul, coeff_one]
  classical
  have hc := Nat.nth_count (show P 4374 from ⟨35, by norm_num, by norm_num, by decide +kernel,
    by decide +kernel⟩)
  have h1 := hcoef (Nat.count P 4374)
  simp only [a, Nat.add_sub_cancel, hc] at h1
  have h2 : (4374 : ℕ) = 2 ^ (Nat.count P 4374 + 1) + 4 ^ Nat.count P 4374 := by exact_mod_cast h1
  generalize Nat.count P 4374 = c at h2
  rcases Nat.lt_or_ge c 7 with hlt | hge
  · interval_cases c <;> norm_num at h2
  · have : 16384 ≤ 4 ^ c := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hge)
    have := Nat.zero_le (2 ^ c)
    omega
