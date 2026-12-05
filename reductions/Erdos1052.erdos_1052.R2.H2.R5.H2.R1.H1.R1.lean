import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 5 ∣ c →
    let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ m : ℕ, ¬ 5 ∣ V → Odd m → 3 ≤ m → ¬ 5 ∣ m → ∀ T : Finset ℕ,
      3 ≤ T.card → T ⊆ Finset.Icc 3 ((4 ^ m + 1) * V) →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ c ∧ p ≠ 5 ∧ p % 5 ≠ 4) →
      3 * ((4 ^ m + 1) / 5) * V * (∏ p ∈ T, (1 + p)) =
        4 ^ m * c * ∏ p ∈ T, p → T.card ≤ K

def H2 : Prop :=
  ∀ A B K : ℕ, 0 < A → 0 < B → ∃ M : ℕ, ∀ m : ℕ, ∀ T : Finset ℕ,
    T.card ≤ K → (∀ p ∈ T, 0 < p) →
    A * (4 ^ m + 1) * (∏ p ∈ T, (1 + p)) = B * 4 ^ m * ∏ p ∈ T, p → m ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1.H1 := by
  intro hcard hbound c hc hpow hc5
  let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hV : 0 < V := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨K, hk⟩ := hcard c hc hpow hc5
  obtain ⟨M, hM⟩ := hbound (3 * V) (5 * c) K (by positivity) (by
    have := hc.pos
    positivity)
  refine ⟨M, ?_⟩
  intro m hv hm hm3 hm5 T ht hs hp he
  apply hM m T (hk m hv hm hm3 hm5 T ht hs hp he) (fun p h => (hp p h).1.pos)
  have hd : 5 ∣ 4 ^ m + 1 := by simpa using hm.nat_add_dvd_pow_add_pow 4 1
  change 3 * ((4 ^ m + 1) / 5) * V * _ = _ at he
  calc
    _ = 5 * (3 * ((4 ^ m + 1) / 5) * V * ∏ p ∈ T, (1 + p)) := by
      have h := Nat.mul_div_cancel' hd
      calc
        _ = 3 * V * (5 * ((4 ^ m + 1) / 5)) * ∏ p ∈ T, (1 + p) := by rw [h]
        _ = _ := by ring
    _ = _ := by rw [he]; ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R1
