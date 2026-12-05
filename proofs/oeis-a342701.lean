import OMAStatements.S_oeis_a342701
import Mathlib

open OMA.S_oeis_a342701

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = (n : ℤ)) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

theorem cop1 (n t : ℕ) : Nat.Coprime n (t * n + 1) := by
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm, add_comm, Nat.gcd_add_mul_right_right]
  simp

theorem phi_eq (n t : ℕ) (hn : Even n) (h1 : (2 * n * t + 1).Prime) (h2 : (n * t + 1).Prime) :
    Nat.totient (n + n * (2 * n * t + 1)) = Nat.totient (n * (2 * n * t + 1)) := by
  have hc1 : Nat.Coprime n (2 * n * t + 1) := by
    have := cop1 n (2 * t); rwa [show 2 * t * n + 1 = 2 * n * t + 1 by ring] at this
  have hc2 : Nat.Coprime (2 * n) (n * t + 1) := by
    apply Nat.Coprime.mul
    · rw [Nat.coprime_two_left]
      obtain ⟨j, rfl⟩ := hn
      exact ⟨j * t, by ring⟩
    · have := cop1 n t; rwa [show t * n + 1 = n * t + 1 by ring] at this
  rw [show n + n * (2 * n * t + 1) = (2 * n) * (n * t + 1) by ring, Nat.totient_mul hc2,
    Nat.totient_mul hc1, Nat.totient_prime h1, Nat.totient_prime h2,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp hn)]
  simp only [Nat.add_sub_cancel]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a342701.main := by
  intro hD n hn0 hn
  have hS := hD 2 ![2 * (n : ℤ), (n : ℤ)] ![1, 1] (by
    intro i; fin_cases i <;> simp <;> omega) (by
    intro p hp
    refine ⟨0, ?_⟩
    simp only [Fin.prod_univ_two]
    simp
    first | exact hp.not_dvd_one | exact_mod_cast hp.not_dvd_one)
  have key : ∀ t ∈ {t : ℕ | ∀ i, 0 < (![2 * (n : ℤ), (n : ℤ)] : Fin 2 → ℤ) i * t +
      (![1, 1] : Fin 2 → ℤ) i ∧ ((![2 * (n : ℤ), (n : ℤ)] : Fin 2 → ℤ) i * t +
      (![1, 1] : Fin 2 → ℤ) i).natAbs.Prime},
      (2 * n * t + 1).Prime ∧ (n * t + 1).Prime := by
    intro t ht
    have h0 := (ht 0).2
    have h1 := (ht 1).2
    simp at h0 h1
    rw [natAbs_eq _ (2 * n * t + 1) (by push_cast; ring)] at h0
    rw [natAbs_eq _ (n * t + 1) (by push_cast; ring)] at h1
    exact ⟨h0, h1⟩
  obtain ⟨t1, ht1, -⟩ := hS.exists_gt 0
  obtain ⟨t2, ht2, hlt⟩ := hS.exists_gt t1
  obtain ⟨a1, b1⟩ := key t1 ht1
  obtain ⟨a2, b2⟩ := key t2 ht2
  refine ⟨n * (2 * n * t1 + 1), n * (2 * n * t2 + 1), by positivity, ?_, phi_eq n t1 hn a1 b1,
    phi_eq n t2 hn a2 b2⟩
  apply Nat.mul_lt_mul_of_pos_left _ hn0
  have : n * t1 < n * t2 := Nat.mul_lt_mul_of_pos_left hlt hn0
  nlinarith
