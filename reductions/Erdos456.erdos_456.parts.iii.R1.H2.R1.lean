import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1

-- Reduction Erdos456.erdos_456.parts.iii.R1.H2.R1 of step Erdos456.erdos_456.parts.iii.R1.H2

/-!
# Totient-Free Prime Configuration Reduction of `Erdos456.erdos_456.parts.iii.R1.H2`

Splits the open prime-existence step into a provable Dickson-triple totient lemma (`H1`)
and a totient-free prime-configuration existence statement (`H2`), while discharging the
prime-witness arithmetic-progression case and the `4 * 3^b + 1` prime-power family directly.
-/

namespace OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1

private lemma prime_witness_passes {m r c : ℕ} (hm : 1 ≤ m) (hr : r.Prime) (hdvd : r ∣ 4 * m)
    (_hc0 : 0 < c) (hcr : c < r) (hp : (c * (4 * m / r) + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ k < 4 * m + 1 ∧ (4 * m / r) ∣ Nat.totient k := by
  refine ⟨c * (4 * m / r) + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hqpos : 0 < 4 * m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr.pos
    have hmul : c * (4 * m / r) + 1 ≤ (r - 1) * (4 * m / r) + (4 * m / r) := by
      have h1 : c * (4 * m / r) ≤ (r - 1) * (4 * m / r) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hback : (r - 1) * (4 * m / r) + (4 * m / r) = r * (4 * m / r) := by
      have hsub : 1 ≤ r := hr.pos
      calc
        (r - 1) * (4 * m / r) + (4 * m / r)
            = (r - 1) * (4 * m / r) + 1 * (4 * m / r) := by rw [Nat.one_mul]
        _ = (r - 1 + 1) * (4 * m / r) := by rw [Nat.add_mul]
        _ = r * (4 * m / r) := by rw [Nat.sub_add_cancel hsub]
    rw [hback, Nat.mul_div_cancel' hdvd] at hmul
    omega
  · rw [Nat.totient_prime hp, Nat.add_sub_cancel]
    exact dvd_mul_left _ _

private lemma four_mul_three_pow_passes {b : ℕ} (hb : 1 ≤ b) :
    ∀ r : ℕ, r.Prime → r ∣ 4 * 3 ^ b →
      ∃ k : ℕ, 0 < k ∧ k < 4 * 3 ^ b + 1 ∧ (4 * 3 ^ b / r) ∣ Nat.totient k := by
  intro r hr hdvd
  have hr_mem : r = 2 ∨ r = 3 := by
    have h23 : r ∣ 2 ^ 2 ∨ r ∣ 3 ^ b := hr.dvd_mul.mp (by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hdvd)
    rcases h23 with h2 | h3
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow h2) |>.resolve_left hr.ne_one)
    · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp (hr.dvd_of_dvd_pow h3) |>.resolve_left hr.ne_one)
  rcases hr_mem with rfl | rfl
  · refine ⟨3 ^ (b + 1), by positivity, ?_, ?_⟩
    · have hpow : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      rw [Nat.pow_succ']
      omega
    · rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
      have hdiv : 4 * 3 ^ b / 2 = 2 * 3 ^ b := by
        rw [show (4 : ℕ) * 3 ^ b = 2 * (2 * 3 ^ b) by ring, Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv]
      norm_num
      rw [mul_comm]
  · refine ⟨4 * 3 ^ b, by positivity, Nat.lt_succ_self _, ?_⟩
    have hpow : 3 ^ b = 3 * 3 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, Nat.pow_succ']
    have hdiv : 4 * 3 ^ b / 3 = 4 * 3 ^ (b - 1) := by
      rw [hpow, show 4 * (3 * 3 ^ (b - 1)) = 3 * (4 * 3 ^ (b - 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hcop : Nat.Coprime 4 (3 ^ b) := (by decide : Nat.Coprime 4 3).pow_right b
    rw [hdiv, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_three (by omega),
      show Nat.totient 4 = 2 by decide]
    norm_num
    rw [show 2 * (3 ^ (b - 1) * 2) = 4 * 3 ^ (b - 1) by ring]

/-- Totient realizability for Dickson prime triples (ℓ, 2ℓ + 1, 8ℓ + 1) with ℓ ≥ 3. -/
def H1 : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → (2 * ℓ + 1).Prime → (8 * ℓ + 1).Prime →
    ∀ r : ℕ, r.Prime → r ∣ (8 * ℓ) →
      ∃ k : ℕ, 0 < k ∧ k < 8 * ℓ + 1 ∧ ((8 * ℓ) / r) ∣ Nat.totient k

/-- Totient-free existence core: arbitrarily large m with 4m + 1 prime satisfying one of
three prime-witness or prime-power/Dickson-triple structural conditions. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (4 * m + 1).Prime ∧
    ((∀ r : ℕ, r.Prime → r ∣ (4 * m) → ∃ c : ℕ, 0 < c ∧ c < r ∧ (c * (4 * m / r) + 1).Prime) ∨
     (∃ b : ℕ, 1 ≤ b ∧ m = 3 ^ b) ∨
     (∃ ℓ : ℕ, ℓ.Prime ∧ 3 ≤ ℓ ∧ m = 2 * ℓ ∧ (2 * ℓ + 1).Prime))

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_iii_R1.H2 := by
  intro h1 h2 N
  obtain ⟨m, hmN, hqprime, hcond⟩ := h2 N
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact Nat.not_prime_one hqprime
  refine ⟨4 * m + 1, by omega, hqprime, by omega, ?_⟩
  intro r hr hdvd
  rw [Nat.add_sub_cancel] at hdvd ⊢
  rcases hcond with hpw | ⟨b, hb, rfl⟩ | ⟨ℓ, hℓ, hℓ3, rfl, h2ℓ⟩
  · obtain ⟨c, hc0, hcr, hp⟩ := hpw r hr hdvd
    exact prime_witness_passes hm1 hr hdvd hc0 hcr hp
  · exact four_mul_three_pow_passes hb r hr hdvd
  · have hq8 : (8 * ℓ + 1).Prime := by simpa [show 4 * (2 * ℓ) = 8 * ℓ by ring] using hqprime
    have hdvd8 : r ∣ 8 * ℓ := by simpa [show 4 * (2 * ℓ) = 8 * ℓ by ring] using hdvd
    simpa [show 4 * (2 * ℓ) = 8 * ℓ by ring] using h1 ℓ hℓ hℓ3 h2ℓ hq8 r hr hdvd8

end OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1
