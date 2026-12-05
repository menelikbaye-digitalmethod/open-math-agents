import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2

-- Just below a sufficiently large power-of-two multiple, the low binary
-- digits supply many carries and the trailing zero count is bounded.
def H1 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ a : ℕ, ∃ s : ℕ, s + K ≤ L ∧
    ∀ j < K, ∀ e : ℕ, 2 ^ e ∣ a + s + 1 + j →
      2 ^ e ∣ (a + s + 1 + j).centralBinom

-- The remaining simultaneous divisibility problem involves only odd divisors.
def H2 : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ i < L, ∀ d : ℕ, Odd d → d ∣ a + 1 + i →
    d ∣ (a + 1 + i).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H3 := by
  intro htwo hodd K
  obtain ⟨L, hL⟩ := htwo K
  obtain ⟨a, ha⟩ := hodd L
  obtain ⟨s, hs, hbin⟩ := hL a
  refine ⟨a + s, ?_⟩
  intro j hj
  let n := a + s + 1 + j
  obtain ⟨e, d, hd, heq⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by dsimp [n]; omega)
  have ht : 2 ^ e ∣ n := ⟨d, heq⟩
  have hdvd : d ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hshift : a + 1 + (s + j) = n := by dsimp [n]; omega
  have ho := ha (s + j) (by omega) d hd
  rw [hshift] at ho
  change n ∣ n.centralBinom
  nth_rw 1 [heq]
  exact (Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hd)).mul_dvd_of_dvd_of_dvd
    (hbin j hj e ht) (ho hdvd)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2
