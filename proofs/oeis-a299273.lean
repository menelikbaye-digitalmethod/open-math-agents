import OMAStatements.S_oeis_a299273
import Mathlib

namespace OMA.A299273proof

open OMA.S_oeis_a299273 PowerSeries

noncomputable def N : PowerSeries ℚ :=
  (X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3

noncomputable def D : PowerSeries ℚ := (1 - X ^ 3) ^ 3

lemma psum_eq : mk a * (1 - X) = N * D⁻¹ := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp [a, A299272, N, D]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk,
      show a (n + 1) = a n + A299272 (n + 1) from Finset.sum_range_succ _ _]
    unfold A299272 N D; ring

lemma gf : mk a * ((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) =
    (1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) := by
  have hD : constantCoeff D ≠ 0 := by simp [D]
  rw [show mk a * ((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) = mk a * (1 - X) * D by unfold D; ring,
    psum_eq, mul_assoc, PowerSeries.inv_mul_cancel D hD, mul_one]
  unfold N; ring

theorem a299273 : type_of% @OMA.S_oeis_a299273.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have h := congrArg (coeff n) gf
  rw [show mk a * ((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) =
      mk a - X ^ 1 * mk a - C 3 * (X ^ 3 * mk a) + C 3 * (X ^ 4 * mk a) + C 3 * (X ^ 6 * mk a)
        - C 3 * (X ^ 7 * mk a) - X ^ 9 * mk a + X ^ 10 * mk a by simp only [map_ofNat]; ring,
    show ((1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) : PowerSeries ℚ) =
      1 + C 6 * X ^ 1 + C 18 * X ^ 2 + C 34 * X ^ 3 + C 45 * X ^ 4 + C 45 * X ^ 5 + C 34 * X ^ 6
        + C 18 * X ^ 7 + C 6 * X ^ 8 + X ^ 9 by simp only [map_ofNat]; ring] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have h1 : ∀ j, j ≤ 10 → (j ≤ m + 10 ↔ True) := fun j hj => by simp; omega
  have h2 : ∀ j, j ≤ 9 → (m + 10 = j ↔ False) := fun j hj => by simp; omega
  have h3 : ∀ j, j ≤ 10 → m + 10 - j = m + (10 - j) := fun j hj => by omega
  simp (disch := omega) only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk,
    coeff_one, h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero, sub_zero, add_zero,
    show m + 10 ≠ 0 by omega] at h ⊢
  linear_combination h

end OMA.A299273proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299273.main := OMA.A299273proof.a299273
