import OMAStatements.S_oeis_a346370
import Mathlib

namespace A346370Aux

open PowerSeries

/-- Closed form of A008733 on the residue classes modulo 4. -/
def c (k : ℕ) : ℕ :=
  if k % 4 = 0 then (k / 4 + 1) ^ 2
  else if k % 4 = 1 then (k / 4) * (k / 4 + 1)
  else if k % 4 = 2 then (k / 4 + 1) * (k / 4 + 2)
  else (k / 4 + 1) ^ 2

lemma crec (j : ℕ) :
    c (j + 7) + c (j + 4) + c (j + 2) + c (j + 1) = c (j + 6) + c (j + 5) + c (j + 3) + c j := by
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ :
      ∃ t, j = 4 * t ∨ j = 4 * t + 1 ∨ j = 4 * t + 2 ∨ j = 4 * t + 3 := ⟨j / 4, by omega⟩
  all_goals
    simp only [c]
    ring_nf
    simp [show ∀ n, (n + t * 4) % 4 = n % 4 by omega, show ∀ n, (n + t * 4) / 4 = t + n / 4 by omega]
    ring

lemma v0 : c 0 = 1 := by decide
lemma v1 : c 1 = 0 := by decide
lemma v2 : c 2 = 2 := by decide
lemma v3 : c 3 = 1 := by decide
lemma v4 : c 4 = 4 := by decide
lemma v5 : c 5 = 2 := by decide
lemma v6 : c 6 = 6 := by decide

lemma coeff_term (f : ℕ → ℚ) (r : ℚ) (k n : ℕ) :
    coeff n (mk f * (C r * X ^ k)) = if k ≤ n then r * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C r), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

lemma gf : mk (fun k => (c k : ℚ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
    1 - X + X ^ 2 := by
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) =
      C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-1) * X ^ 2 + C 1 * X ^ 3 + C (-1) * X ^ 4
        + C 1 * X ^ 5 + C 1 * X ^ 6 + C (-1) * X ^ 7 := by
    simp only [map_one, map_neg]; ring
  have hN : (1 - X + X ^ 2 : ℚ⟦X⟧) = C 1 * X ^ 0 + C (-1) * X ^ 1 + C 1 * X ^ 2 := by
    simp only [map_one, map_neg]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · simp [v0]
  · simp [v0, v1]
  · simp [v0, v1, v2] <;> norm_num
  · simp [v0, v1, v2, v3] <;> norm_num
  · simp [v0, v1, v2, v3, v4] <;> norm_num
  · simp [v0, v1, v2, v3, v4, v5] <;> norm_num
  · simp [v0, v1, v2, v3, v4, v5, v6] <;> norm_num
  · have h := crec n
    have hq : (c (n + 7) : ℚ) + c (n + 4) + c (n + 2) + c (n + 1) =
        c (n + 6) + c (n + 5) + c (n + 3) + c n := by exact_mod_cast h
    simp
    linarith

lemma sq_even (t : ℕ) : (2 * t) ^ 2 / 4 = t ^ 2 := by
  rw [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

lemma sq_even2 (t : ℕ) : (2 * t + 2) ^ 2 / 4 = (t + 1) ^ 2 := by
  rw [show (2 * t + 2) ^ 2 = 4 * (t + 1) ^ 2 by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

lemma sq_odd (t : ℕ) : (2 * t + 1) ^ 2 / 4 = t ^ 2 + t := by
  rw [show (2 * t + 1) ^ 2 = 1 + 4 * (t ^ 2 + t) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
  norm_num

open OMA.S_oeis_a346370 in
lemma nat_id (n : ℕ) (hn : 1 ≤ n) : a n = c (n - 1) + A093907 n := by
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ :
      ∃ t, n = 4 * t + 1 ∨ n = 4 * t + 2 ∨ n = 4 * t + 3 ∨ n = 4 * t + 4 := ⟨(n - 1) / 4, by omega⟩
  all_goals
    unfold a A093907
    simp [c, show ∀ n, (4 * t + n) % 4 = n % 4 by omega, show ∀ n, (4 * t + n) / 4 = t + n / 4 by omega,
      show ∀ n, (4 * t + n) / 2 = 2 * t + n / 2 by omega, sq_even, sq_even2, sq_odd]
    ring_nf

end A346370Aux

open OMA.S_oeis_a346370 A346370Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a346370.main := by
  intro n hn
  have hG : ((1 - X + X ^ 2) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2))⁻¹ : ℚ⟦X⟧) =
      mk (fun k => (c k : ℚ)) := by
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    exact gf
  unfold A008733
  rw [hG, coeff_mk, nat_id n hn]
  push_cast
  ring
