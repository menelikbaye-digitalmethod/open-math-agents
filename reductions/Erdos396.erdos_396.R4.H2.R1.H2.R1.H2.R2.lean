import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2

/-- Just below a multiple of the factorial power, the valuations of the
offsets are fixed, and doubling has a long run of carries above them. -/
def H1 : Prop :=
  ∀ k t : ℕ, (k + 2).factorial ^ (2 * k + 2) ∣ t → ∀ m ∈ Set.Ico (t - k) t,
    ∀ p q : ℕ, p.Prime → p ≤ k → p ^ (q.centralBinom.factorization p + 1) * q ≠ m

/-- Only primes exceeding the block length are sieved here. The extra width
allows the block to be aligned with the factorial modulus afterwards. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∃ a : ℕ, ∀ p q : ℕ, p.Prime → k < p →
    p ^ (q.centralBinom.factorization p + 1) * q ∉
      Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H2 := by
  intro small large
  refine ⟨0, fun L => ?_⟩
  obtain ⟨k, hk, a, ha⟩ := large L
  let D := (k + 2).factorial ^ (2 * k + 2)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  let x := a + k
  let t := D * (x / D + 1)
  have hbounds : a + k < t ∧ t ≤ a + k + D := by
    have hr := Nat.mod_lt x hD
    have he := Nat.mod_add_div x D
    dsimp [t]
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [x] at *
    omega
  refine ⟨t - k - 1, ?_⟩
  intro p q hp _ hm
  obtain ⟨hlo, hhi⟩ := hm
  by_cases hpk : p ≤ k
  · apply small k t ⟨x / D + 1, rfl⟩ _ (Set.mem_Ico.mpr ⟨by omega, by omega⟩) p q hp hpk rfl
  · apply ha p q hp (by omega)
    change _ ∈ Set.Ioc a (a + k + D)
    exact ⟨by omega, by omega⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2
