import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4

namespace OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    (p ∣ n.centralBinom ↔ ∃ a : ℕ, p ^ a ≤ 2 * (n % (p ^ a)))

-- Count indices admitting a shifted prime divisor with no carry at any depth.
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ B : ℕ, 3 ≤ B → k < B →
    ∀ u : ℕ, 2 ≤ u → ∃ T Y : ℕ, 1 ≤ T ∧ Y ^ (u + 2) ≤ T ∧
      64 * c ^ 2 * (k + 1) ^ 2 * B.factorial ^ ((k + 1) ^ 2) + 16 * c * (k + 1) ≤ T ∧
      ∃ E : Finset ℕ, E.card + T / c < T ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Y < p →
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          p ∣ n - i → (∀ a : ℕ, 2 * (n % (p ^ a)) < p ^ a) → t ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R4.H2 := by
  intro carry count k
  obtain ⟨c, hc, h⟩ := count k
  refine ⟨c, hc, ?_⟩
  intro B hB hk u hu
  obtain ⟨T, Y, hT, hY, hsize, E, hcard, hE⟩ := h B hB hk u hu
  refine ⟨T, Y, hT, hY, hsize, Finset.range T \ E, Finset.sdiff_subset, ?_, ?_⟩
  · have hle := Finset.le_card_sdiff E (Finset.range T)
    simp only [Finset.card_range] at hle
    omega
  · intro t ht p hp hYp
    dsimp only
    intro hd
    obtain ⟨i, hi, hdiv⟩ := OMA.R_Erdos396_erdos_396_R5.exists_shift_dvd hp hd
    apply (carry _ p hp).2
    by_contra hn
    push_neg at hn
    exact (Finset.mem_sdiff.mp ht).2
      (hE t (Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1) i hi p hp hYp hdiv hn)

end OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1
