import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1

-- Credit: @DTitovAI

/-!
For positive indices, the upper half of the prime range is exactly the
condition (N \le 2q - 1). The weights therefore agree term for term,
and dividing the assumed estimate by five gives the required bound.
-/

open Filter

theorem OMA.solution :
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h
  obtain ⟨N₀, hN₀, hbound⟩ := h
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hpos : 1 ≤ N := hN₀.trans hN
  have hrange :
      (Finset.Icc ((N + 2) / 2) N).filter (fun q => Nat.Prime q ∧ Squarefree (2 * q - 1)) =
        ((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlow, hhigh⟩, hprime, hsq⟩
      exact ⟨⟨⟨by omega, hhigh⟩, hprime⟩, by omega, hsq⟩
    · rintro ⟨⟨⟨_, hhigh⟩, hprime⟩, hlow, hsq⟩
      exact ⟨⟨by omega, hhigh⟩, hprime, hsq⟩
  rw [← hrange]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).2
  rw [mul_comm _ (5 : ℝ)]
  exact hbound N hN
