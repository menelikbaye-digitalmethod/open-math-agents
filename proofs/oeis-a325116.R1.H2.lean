import OMAReductions.R_oeis_a325116_R1

-- Step oeis-a325116.R1.H2: no run of 16 consecutive even numbers all have 24 divisors.
-- Among 16 consecutive k one has k ≡ 8 (mod 16), so 2k = 16 · (odd) and d(2k) = 5 · d(odd), never 24.

theorem OMA.solution : OMA.R_oeis_a325116_R1.H2 := by
  intro n hn
  obtain ⟨m, hm, h⟩ := hn
  by_contra hlt
  push_neg at hlt
  have hc := h ((24 - m % 16) % 16) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, m + (24 - m % 16) % 16 = 16 * q + 8 :=
    ⟨(m + (24 - m % 16) % 16) / 16, by omega⟩
  have h2 : 2 * (m + (24 - m % 16) % 16) = 16 * (2 * q + 1) := by omega
  have hcop : Nat.Coprime 16 (2 * q + 1) := by
    have h1 : Nat.Coprime 2 (2 * q + 1) := Nat.coprime_two_left.mpr (odd_two_mul_add_one q)
    simpa using h1.pow_left 4
  rw [h2, Nat.Coprime.card_divisors_mul hcop] at hc
  have h16 : (16 : ℕ).divisors.card = 5 := by decide
  rw [h16] at hc
  omega
