import OMAReductions.R_oeis_a376338_R1

namespace A7A376338

theorem odd_sub_totient_ne_two (m : ℕ) (hm : Odd m) : m ≠ Nat.totient m + 2 := by
  intro h
  rcases Nat.lt_or_ge 2 m with h2 | h2
  · obtain ⟨r, hr⟩ := Nat.totient_even h2
    obtain ⟨s, hs⟩ := hm
    omega
  · interval_cases m
    · exact absurd hm (by decide)
    · simp at h
    · exact absurd hm (by decide)

end A7A376338

open OMA.S_oeis_a376338 in
theorem OMA.solution : OMA.R_oeis_a376338_R1.H1 := by
  intro k hk ⟨_, heq⟩
  rw [Nat.totient_prime hk] at heq
  have hk2 := hk.two_le
  have hkN : k = 2 * Nat.totient (k + 1) + 3 := by
    have h' : ((k - 1 : ℕ) : ℚ) = 2 * (Nat.totient (k + 1) : ℚ) + 2 := by linarith
    have h'' : ((k - 1 : ℕ) : ℚ) = ((2 * Nat.totient (k + 1) + 2 : ℕ) : ℚ) := by
      rw [h']; push_cast; ring
    have := Nat.cast_injective h''
    omega
  obtain ⟨a, m, hm, hN⟩ := Nat.exists_eq_two_pow_mul_odd (n := k + 1) (by omega)
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hm)
  have htot : Nat.totient (k + 1) = Nat.totient (2 ^ a) * Nat.totient m := by
    rw [hN, Nat.totient_mul hcop]
  rcases a with _ | b
  · obtain ⟨s, hs⟩ := hm
    simp at hN
    omega
  · rw [Nat.totient_prime_pow_succ Nat.prime_two] at htot
    have hm0 : 0 < m := hm.pos
    have hle : Nat.totient m ≤ m := Nat.totient_le m
    have key : 2 ^ b * m = 2 ^ b * Nat.totient m + 2 := by
      have e1 : k + 1 = 2 * (2 ^ b * m) := by rw [hN]; ring
      have e2 : k + 1 = 2 * (2 ^ b * Nat.totient m) + 4 := by
        rw [hkN, htot]; ring
      omega
    rcases b with _ | _ | c
    · simp at key
      exact absurd key (A7A376338.odd_sub_totient_ne_two m hm)
    · have hφ : Nat.totient m = m - 1 := by omega
      have hmp : m.Prime := (Nat.totient_eq_iff_prime hm0).mp hφ
      refine ⟨m, hmp, ?_, ?_⟩
      · rintro rfl
        exact absurd hm (by decide)
      · simp at hN
        omega
    · have h4 : 4 ∣ 2 ^ (c + 2) := ⟨2 ^ c, by ring⟩
      have h1 : 4 ∣ 2 ^ (c + 2) * Nat.totient m + 2 := by
        rw [← key]; exact dvd_mul_of_dvd_left h4 _
      have h2 : 4 ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left h4 _)).mp h1
      omega

