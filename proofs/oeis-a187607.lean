import OMAStatements.S_oeis_a187607
import Mathlib

open OMA.S_oeis_a187607

namespace OMA.S_oeis_a187607

lemma a_poly (k : ℕ) : (a (k + 4) : ℚ) = 16 * ((k + 4 : ℕ) : ℚ) ^ 2 - 80 * ((k + 4 : ℕ) : ℚ) + 100 := by
  simp [a, moves, placements, starts, Int.card_Icc]
  have e1 : ((k : ℤ) + 4 + -2).toNat = k + 2 := by omega
  have e2 : ((k : ℤ) + 4 - 1 + -1).toNat = k + 2 := by omega
  have e3 : ((k : ℤ) + 4 - 1 - 2 + 1).toNat = k + 2 := by omega
  have e4 : ((k : ℤ) + 4 - 1 - 4 + 1).toNat = k := by omega
  simp only [e1, e2, e3, e4]
  push_cast
  ring

lemma a_poly' (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 16 * (n : ℚ) ^ 2 - 80 * n + 100 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact a_poly k

lemma a_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [a, moves, placements, starts, Int.card_Icc]

section
open PowerSeries
lemma gf3 (b : ℕ → ℚ) (n : ℕ) : coeff n (mk b * (1 - X) ^ 3) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 3 * (if 2 ≤ n then b (n - 2) else 0)
      - (if 3 ≤ n then b (n - 3) else 0) := by
  have : (1 - X : ℚ⟦X⟧) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 3 * X ^ 2) = C 3 * (mk b * X ^ 2) by ring]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]

lemma rhs_coeff (n : ℕ) : coeff n ((X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3)) =
    (if n = 3 then 9 else 0) + (if n = 4 then 9 else 0) + (if n = 5 then 19 else 0) - (if n = 6 then 5 else 0) := by
  have : (X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3) =
      C 9 * X ^ 3 + C 9 * X ^ 4 + C 19 * X ^ 5 - C 5 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp

end

end OMA.S_oeis_a187607

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a187607.main := by
  obtain ⟨s0, s1, s2, s3⟩ := a_small
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_poly' n (by omega)
  · intro X
    ext n
    show coeff n (mk (fun n => ((a n : ℕ) : ℚ)) * (1 - PowerSeries.X) ^ 3) = coeff n (PowerSeries.X ^ 3 * (9 + 9 * PowerSeries.X + 19 * PowerSeries.X ^ 2 - 5 * PowerSeries.X ^ 3))
    rw [gf3, rhs_coeff]
    have p4 : ((a 4 : ℕ) : ℚ) = 36 := by
      have := a_poly' 4 (by omega); norm_num at this; linarith
    have p5 : ((a 5 : ℕ) : ℚ) = 100 := by
      have := a_poly' 5 (by omega); norm_num at this; linarith
    have p6 : ((a 6 : ℕ) : ℚ) = 196 := by
      have := a_poly' 6 (by omega); norm_num at this; linarith
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp [s0, s1, s2, s3, p4, p5, p6] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have h0 := a_poly' (k + 7) (by omega)
      have h1 := a_poly' (k + 6) (by omega)
      have h2 := a_poly' (k + 5) (by omega)
      have h3 := a_poly' (k + 4) (by omega)
      simp only [show 1 ≤ k + 7 by omega, show 2 ≤ k + 7 by omega, show 3 ≤ k + 7 by omega, if_true,
        show k + 7 - 1 = k + 6 from rfl, show k + 7 - 2 = k + 5 from rfl, show k + 7 - 3 = k + 4 from rfl]
      simp only [show k + 7 ≠ 3 by omega, show k + 7 ≠ 4 by omega, show k + 7 ≠ 5 by omega, show k + 7 ≠ 6 by omega, if_false]
      push_cast at *
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h0 := a_poly' (k + 7) (by omega)
    have h1 := a_poly' (k + 6) (by omega)
    have h2 := a_poly' (k + 5) (by omega)
    have h3 := a_poly' (k + 4) (by omega)
    simp only [show k + 7 - 1 = k + 6 from rfl, show k + 7 - 2 = k + 5 from rfl, show k + 7 - 3 = k + 4 from rfl]
    push_cast at *
    linarith
