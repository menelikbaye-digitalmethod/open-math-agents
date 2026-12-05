import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2

-- Bound the number of departures exempt from the halving rule.
def H1 : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ w : ℕ → ℕ, w 0 = 2 → (∀ i ≤ m, w i ∈ n.primeFactors) →
    (∀ i < m, w (i+1) ∣ 1 + w i ^ n.factorization (w i)) →
    (∀ i < m, w i ≠ 2 → n.factorization (w i) = 1 →
      2 * w (i+1) ≤ 1 + w i) →
    (∀ i j : ℕ, i < j → j ≤ m →
      w i ≠ w j ∧ (i+1 < j → ¬ w j ∣ 1 + w i ^ n.factorization (w i))) →
    ((Finset.range m).filter fun i => w i = 2 ∨ n.factorization (w i) ≠ 1).card ≤ K

-- Every sufficiently long interval contains an exempt departure.
def H2 : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ w : ℕ → ℕ, w 0 = 2 → (∀ i ≤ m, w i ∈ n.primeFactors) →
    (∀ i < m, w (i+1) ∣ 1 + w i ^ n.factorization (w i)) →
    (∀ i < m, w i ≠ 2 → n.factorization (w i) = 1 →
      2 * w (i+1) ≤ 1 + w i) →
    (∀ i j : ℕ, i < j → j ≤ m →
      w i ≠ w j ∧ (i+1 < j → ¬ w j ∣ 1 + w i ^ n.factorization (w i))) →
    ∀ a : ℕ, a + (K+1) ≤ m →
      ∃ i : ℕ, a ≤ i ∧ i < a + (K+1) ∧ (w i = 2 ∨ n.factorization (w i) ≠ 1)

-- Disjoint consecutive blocks each use a different marked index.
def H3 : Prop :=
  ∀ (E : Finset ℕ) (m L : ℕ), 0 < L →
    (∀ a : ℕ, a + L ≤ m → ∃ i ∈ E, a ≤ i ∧ i < a + L) →
    m < (E.card + 1) * L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4.H2 := by
  classical
  intro hcount hgap hpack b
  obtain ⟨c, hc⟩ := hcount b
  obtain ⟨k, hk⟩ := hgap b
  let d := (c + 1) * (k + 1)
  refine ⟨d, ?_⟩
  intro n hn hp hb w hw hm he hh
  by_contra h
  have clean : ∀ i j : ℕ, i < j → j ≤ d+1 →
      w i ≠ w j ∧ (i+1 < j → ¬ w j ∣ 1 + w i ^ n.factorization (w i)) := by
    intro i j hij hj
    exact ⟨fun eq => h ⟨i, j, hij, hj, Or.inl eq⟩,
      fun hs hd => h ⟨i, j, hij, hj, Or.inr ⟨hs, hd⟩⟩⟩
  let E := (Finset.range (d+1)).filter fun i => w i = 2 ∨ n.factorization (w i) ≠ 1
  have hcard : E.card ≤ c := hc n _ hn hp hb w hw hm he hh clean
  have hlt := hpack E (d+1) (k+1) (by omega) (by
    intro a ha
    obtain ⟨i, hi, hj, hx⟩ := hk n _ hn hp hb w hw hm he hh clean a ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩, hi, hj⟩)
  have hle : (E.card + 1) * (k+1) ≤ d :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2
