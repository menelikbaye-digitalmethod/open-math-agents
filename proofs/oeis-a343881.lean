import OMAStatements.S_oeis_a343881
import Mathlib

-- Problem: A343881 for k = 12: a064549(12) = 72, and 12^x * 72^y = 2^(2x+3y) 3^(x+2y) = c^p
-- forces p | 2x+3y and p | x+2y, hence p | y, impossible for 0 < y < p.

open OMA.S_oeis_a343881 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343881.main) := by
  intro h
  obtain ⟨P, hP⟩ := h 12 (by norm_num)
  obtain ⟨p, hPp, hp⟩ := Nat.exists_infinite_primes P
  have hT := hP p hp hPp
  have a12 : a064549 12 = 72 := by decide +kernel
  have hne : {m : ℕ | 12 < m ∧ IsGood p 12 m}.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    simp [T, hn, a12] at hT
  have hm := Nat.sInf_mem hne
  unfold T at hT
  rw [hT, a12] at hm
  obtain ⟨-, c, x, y, hc, hx, hy, hxp, hyp, h⟩ := hm
  have e : (12 : ℕ) ^ x * 72 ^ y = 2 ^ (2 * x + 3 * y) * 3 ^ (x + 2 * y) := by
    simp only [pow_add, pow_mul]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    norm_num
  rw [e] at h
  have v2 := congrArg (fun n => n.factorization 2) h
  have v3 := congrArg (fun n => n.factorization 3) h
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at v2 v3
  have d2 : p ∣ 2 * x + 3 * y := by rw [v2]; exact dvd_mul_right _ _
  have d3 : p ∣ 2 * (x + 2 * y) := by rw [v3]; exact (dvd_mul_right _ _).mul_left 2
  have dy := Nat.dvd_sub d3 d2
  rw [show 2 * (x + 2 * y) - (2 * x + 3 * y) = y by omega] at dy
  have := Nat.le_of_dvd hy dy
  omega
