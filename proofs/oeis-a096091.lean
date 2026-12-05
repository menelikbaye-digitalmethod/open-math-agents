import OMAStatements.S_oeis_a096091
import Mathlib

namespace OMA.P096091

open OMA.S_oeis_a096091

lemma pow_mod9 (k : ℕ) : (10 : ℕ) ^ k % 9 = 1 := by
  rw [Nat.pow_mod]; norm_num

lemma digits_witness (i : ℕ) :
    Nat.digits 10 (10 ^ (i + 2) + 5) = 5 :: (List.replicate (i + 1) 0 ++ [1]) := by
  have h10 : Nat.digits 10 (10 ^ (i + 1)) = List.replicate (i + 1) 0 ++ [1] := by
    have h := Nat.digits_base_pow_mul (b := 10) (k := i + 1) (m := 1) (by norm_num) (by norm_num)
    rw [mul_one] at h
    rw [h]
    norm_num
  have hpos : 0 < 10 ^ (i + 2) + 5 := by positivity
  have e0 : (10 : ℕ) ^ (i + 2) = 10 * 10 ^ (i + 1) := by ring
  have e1 : (10 ^ (i + 2) + 5) % 10 = 5 := by omega
  have e2 : (10 ^ (i + 2) + 5) / 10 = 10 ^ (i + 1) := by omega
  rw [Nat.digits_def' (by norm_num) hpos, e1, e2, h10]

lemma witness_mem (i : ℕ) : A004185 (10 ^ (i + 2) + 5) ∣ A004186 (10 ^ (i + 2) + 5) := by
  have hA : A004186 (10 ^ (i + 2) + 5) = 10 ^ (i + 1) * 51 := by
    unfold A004186 sortedDigits
    simp only [digits_witness i]
    simp [List.count_cons, List.count_append, List.count_replicate, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, Nat.ofDigits]
  have hB : A004185 (10 ^ (i + 2) + 5) = 15 := by
    unfold A004185 sortedDigits
    simp only [digits_witness i]
    simp [List.count_cons, List.count_append, List.count_replicate, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, Nat.ofDigits]
  rw [hA, hB]
  exact ⟨10 ^ i * 34, by ring⟩

lemma witness_not_form (i d m k : ℕ) (hd1 : 1 < d) (hd2 : d < 10) :
    10 ^ (i + 2) + 5 ≠ d * 10 ^ m * ((10 ^ k - 1) / 9) := by
  intro h
  have hy : 0 < (10 : ℕ) ^ i := by positivity
  rw [show (10 : ℕ) ^ (i + 2) = 100 * 10 ^ i by ring] at h
  generalize (10 : ℕ) ^ i = y at h hy
  rcases m with _ | j
  · simp only [pow_zero, mul_one] at h
    rcases k with _ | _ | j
    · norm_num at h
    · norm_num at h; omega
    · have hx := pow_mod9 j
      rw [show (10 : ℕ) ^ (j + 1 + 1) = 100 * 10 ^ j by ring] at h
      generalize (10 : ℕ) ^ j = x at h hx
      interval_cases d <;> omega
  · have := Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 10 (show j + 1 ≠ 0 by omega)) d)
      ((10 ^ k - 1) / 9)
    omega

end OMA.P096091

open OMA.S_oeis_a096091 OMA.P096091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096091.main := by
  intro N
  refine ⟨10 ^ (N + 2) + 5, ?_, witness_mem N, ?_⟩
  · have := Nat.lt_pow_self (n := N + 2) (by norm_num : 1 < 10)
    omega
  · rintro ⟨d, m, k, h1, h2, h⟩
    exact witness_not_form N d m k h1 h2 h
