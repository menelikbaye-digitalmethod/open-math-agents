import OMAStatements.S_oeis_a228012
import Mathlib


/-!
Proof. For n >= 5 write n = 4q + r. Evaluating the two floor divisions in each residue class
gives 8 a(n) = 2n^2 + n(1 - S(n)) + 1 - S(n) - E(n), where S(n) = (-1)^n and E(n) = 0, -2, 0, 2
for n = 0, 1, 2, 3 mod 4. Since i (-i)^n - i i^n = -E(n), this is the closed form. With
S(m+1) = -S(m) and E(m+2) = -E(m), the factor (x-1)^3 (x+1)^2 (x^2+1) annihilates the
coefficients from degree 12 on; lower coefficients are checked directly.
-/

namespace OMA.P_oeis_a228012
open OMA.S_oeis_a228012 PowerSeries

def S (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1
def E (n : ℕ) : ℤ := if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0

theorem closedZ (n : ℕ) (hn : 5 ≤ n) :
    8 * (a n : ℤ) = 2 * (n : ℤ) ^ 2 + n * (1 - S n) + 1 - S n - E n := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show (4 * q + 0 + 1) / 2 = 2 * q by omega,
      show 2 * q * (4 * q + 0) + 1 = 2 * (4 * q * q) + 1 by ring, Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 0) % 2 = 0 by omega, show (4 * q + 0) % 4 = 0 by omega]
    push_cast; ring
  · rw [show (4 * q + 1 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 1) + 1 = 2 * (4 * q * q + 3 * q + 1) + 0 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 1) % 2 = 1 by omega, show (4 * q + 1) % 4 = 1 by omega]
    push_cast; ring
  · rw [show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 2) + 1 = 2 * (4 * q * q + 4 * q + 1) + 1 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 2) % 2 = 0 by omega, show (4 * q + 2) % 4 = 2 by omega]
    push_cast; ring
  · rw [show (4 * q + 3 + 1) / 2 = 2 * q + 2 by omega,
      show (2 * q + 2) * (4 * q + 3) + 1 = 2 * (4 * q * q + 7 * q + 3) + 1 by ring,
      Nat.mul_add_div (by norm_num)]
    simp only [S, E, show (4 * q + 3) % 2 = 1 by omega, show (4 * q + 3) % 4 = 3 by omega]
    push_cast; ring

theorem IE (n : ℕ) : Complex.I * (-Complex.I) ^ n - Complex.I * Complex.I ^ n = -(E n : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, h4]; norm_num
  rw [pow_add, pow_add, pow_mul, pow_mul, h4, h4', one_pow, one_mul, one_mul]
  have hE : E (4 * q + r) = E r := by unfold E; congr 1 <;> simp [Nat.add_mod]
  rw [hE]
  interval_cases r <;> simp [E, pow_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem SC (n : ℕ) : ((-1 : ℂ)) ^ n = (S n : ℂ) := by
  unfold S
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; simp
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]; simp

theorem closedC (n : ℕ) (hn : 5 ≤ n) : (a n : ℂ) = (1 - (-1) ^ n + Complex.I * (-Complex.I) ^ n -
      Complex.I * Complex.I ^ n + n - (-1) ^ n * n + 2 * (n : ℂ) ^ 2) / 8 := by
  have h := closedZ n hn
  have hc : 8 * (a n : ℂ) = 2 * (n : ℂ) ^ 2 + n * (1 - (S n : ℂ)) + 1 - (S n : ℂ) - (E n : ℂ) := by
    exact_mod_cast h
  have hI := IE n
  rw [SC n]
  generalize (-Complex.I) ^ n = u at hI ⊢
  generalize Complex.I ^ n = v at hI ⊢
  linear_combination (1 / 8 : ℂ) * hc - (1 / 8 : ℂ) * hI


theorem rec12 (m : ℕ) : -(a (m + 12) : ℤ) + a (m + 11) + a (m + 10) - a (m + 9) + a (m + 8) -
    a (m + 7) - a (m + 6) + a (m + 5) = 0 := by
  have h := fun j => closedZ (m + 5 + j) (by omega)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q, m = 4 * q ∨ m = 4 * q + 1 ∨ m = 4 * q + 2 ∨ m = 4 * q + 3 :=
    ⟨m / 4, by omega⟩ <;> simp [S, E, add_assoc, show ∀ k j, (4 * k + j) % 2 = j % 2 by omega,
      show ∀ k j, (4 * k + j) % 4 = j % 4 by omega] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
    linarith
theorem tab : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 8 ∧ a 6 = 9 ∧ a 7 = 14 ∧
    a 8 = 16 ∧ a 9 = 23 ∧ a 10 = 25 ∧ a 11 = 33 := by decide

theorem gf : mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) := by
  have hD : ((X : ℤ⟦X⟧) - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1) =
      C (-1) * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2 + C (-1) * X ^ 3 + C 1 * X ^ 4 + C (-1) * X ^ 5 +
        C (-1) * X ^ 6 + C 1 * X ^ 7 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  have hR : (X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) : ℤ⟦X⟧) =
      C (-1) * X ^ 2 + C (-3) * X ^ 3 + C 1 * X ^ 6 + C 1 * X ^ 7 + C (-1) * X ^ 8 +
        C (-2) * X ^ 9 + C 1 * X ^ 11 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [hD, hR]
  ext n
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge 11 n with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have h := rec12 m
    simp
    linarith
  · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := tab
    interval_cases n <;> simp [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

end OMA.P_oeis_a228012

theorem OMA.solution : type_of% @OMA.S_oeis_a228012.main :=
  ⟨OMA.P_oeis_a228012.closedC, OMA.P_oeis_a228012.gf⟩
