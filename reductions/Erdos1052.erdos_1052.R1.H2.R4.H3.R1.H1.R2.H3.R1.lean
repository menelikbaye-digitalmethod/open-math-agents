import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2_H3_R1

/-- Uniform bound for a matching between source primes and witness primes. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ (T : Finset ℕ) (g : ℕ → ℕ),
    Set.InjOn g (T : Set ℕ) → (∀ p ∈ T, p ∈ n.primeFactors ∧
      g p ∈ n.primeFactors ∧ g p ≠ 2 ∧ p ∣ (g p) ^ (n.factorization (g p)) + 1 ∧
      ∃ d : ℕ, Odd d ∧ 1 < d ∧ p ∣ (g p) ^ d + 1 ∧
        ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ (g p) ^ j + 1) → T.card ≤ M

/-- Uniform bound for the number of sources witnessed by one fixed prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors,
    ∀ U : Finset ℕ, (∀ q ∈ U, q ∈ n.primeFactors ∧ q ≠ 2 ∧
      p ∣ q ^ (n.factorization q) + 1 ∧ ∃ d : ℕ, Odd d ∧ 1 < d ∧
        p ∣ q ^ d + 1 ∧ ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ q ^ j + 1) → U.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H3 := by
  classical
  rintro ⟨M, hM⟩ ⟨B, hB⟩
  refine ⟨B * M, ?_⟩
  intro n hn S hS hedge
  choose! f hf using fun q hq => (hedge q hq).2
  have preimage : ∀ p ∈ S.image f, ∃ q ∈ S, f q = p :=
    fun _ hp => Finset.mem_image.mp hp
  choose! g hg hfg using preimage
  have distinct : Set.InjOn g (↑(S.image f) : Set ℕ) := by
    intro p hp r hr heq
    exact (hfg p hp).symm.trans ((congrArg f heq).trans (hfg r hr))
  have himage : (S.image f).card ≤ M := by
    apply hM n hn _ g distinct
    intro p hp
    have hq := hg p hp
    obtain ⟨hmem, hdvd, hfirst⟩ := hf (g p) hq
    rw [hfg p hp] at hmem hdvd hfirst
    exact ⟨hmem, hS hq, (hedge _ hq).1, hdvd, hfirst⟩
  apply le_trans (Finset.card_le_mul_card_image S B ?_) (Nat.mul_le_mul_left B himage)
  intro p hp
  have hmem := (hf (g p) (hg p hp)).1
  rw [hfg p hp] at hmem
  apply hB n hn p hmem
  intro q hq
  obtain ⟨hqS, rfl⟩ := Finset.mem_filter.mp hq
  exact ⟨hS hqS, (hedge _ hqS).1, (hf q hqS).2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2_H3_R1
