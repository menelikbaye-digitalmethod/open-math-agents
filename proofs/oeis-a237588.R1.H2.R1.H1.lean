import OMAReductions.R_oeis_a237588_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset

/-! For `n = 2^k p^j` with `p` an odd prime and `j ≥ 1`, `σ(n) = 2n - 1` would give
`(2^{k+1} - p)(p^j - 1) = 0`. -/

lemma OMA.A237588.geom (q : ℤ) (j : ℕ) :
    (q - 1) * ∑ i ∈ range (j + 1), q ^ i + 1 = q ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]; ring

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1.H1 := by
  intro n _ _ hk ⟨k, p, j, hp, hn⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hk (k + j) (by rw [hn, pow_add])
  have hj : j ≠ 0 := by
    rintro rfl
    exact hk k (by rw [hn, pow_zero, mul_one])
  have hcop : Nat.Coprime (2 ^ k) (p ^ j) :=
    Nat.Coprime.pow k j ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  intro ha
  unfold OMA.S_oeis_a237588.a at ha
  rw [hn, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply_prime_pow hp] at ha
  push_cast at ha
  have g2 := OMA.A237588.geom 2 k
  have gp := OMA.A237588.geom (p : ℤ) j
  set S2 := ∑ i ∈ range (k + 1), (2 : ℤ) ^ i
  set Sp := ∑ i ∈ range (j + 1), (p : ℤ) ^ i
  have key : ((2 : ℤ) ^ (k + 1) - p) * ((p : ℤ) ^ j - 1) = 0 := by
    linear_combination ((p : ℤ) - 1) * ha - S2 * gp + (1 - (p : ℤ) * (p : ℤ) ^ j) * g2
  rcases mul_eq_zero.mp key with h | h
  · have hpe : (p : ℤ) = 2 ^ (k + 1) := by linarith
    have : 2 ∣ p := by
      have : (2 : ℤ) ∣ (p : ℤ) := by rw [hpe, pow_succ]; exact dvd_mul_left 2 _
      exact_mod_cast this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this).symm
  · have h1 : (p : ℤ) ^ j = 1 := by linarith
    have h1' : p ^ j = 1 := by exact_mod_cast h1
    rcases (pow_eq_one_iff).mp h1' with h | h
    · exact hp.one_lt.ne' h
    · exact hj h
