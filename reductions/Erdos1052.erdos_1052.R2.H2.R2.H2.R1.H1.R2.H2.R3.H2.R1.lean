import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2.R3.H2
-- Credit: @idyllize

/-!
Split on `q mod 8`. Since `a` is odd and `q ∣ 2 ^ a + 1`, `-2 ≡ 2 ^ (a + 1)` is a quadratic
residue modulo `q`, so `q ≡ 1` or `3 (mod 8)` (proved here). `H1` is the case `q ≡ 1 (mod 8)`
(`1 + q` has exactly one factor 2), `H2` the case `q ≡ 3 (mod 8)` (exactly two factors 2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3_H2_R1

/-- Case `q ≡ 1 (mod 8)`, so `(1 + q).factorization 2 = 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → min p r ≤ B

/-- Case `q ≡ 3 (mod 8)`, so `(1 + q).factorization 2 = 2`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 3 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → min p r ≤ B

/-- For odd `a`, `-2 ≡ 2 ^ (a + 1)` is a square modulo any odd prime factor of `2 ^ a + 1`. -/
lemma mod_eight_of_odd {a q : ℕ} (ha : Odd a) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have := Fact.mk hq
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hsq : IsSquare (-2 : ZMod q) := ⟨2 ^ (k + 1), by
    have e : (2 : ZMod q) ^ (k + 1) * 2 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by ring
    rw [e]; linear_combination (-2 : ZMod q) * h0⟩
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3.H2 := by
  intro h1 h2 c hc hc2
  obtain ⟨B₁, h1⟩ := h1 c hc hc2
  obtain ⟨B₂, h2⟩ := h2 c hc hc2
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hao hS4 hSu hpr heq hdvd h3 q hqS hq3 h3q
  have hq8 := mod_eight_of_odd hao (hpr q hqS).1 (by omega) (dvd_of_mul_left_dvd h3q)
  rcases hq8 with h | h
  · intro p r hp hr hne hpq hrq hp1 hr1 hs hpr'
    exact (h1 a S ha hao hS4 hSu hpr heq hdvd h3 q hqS hq3 h3q h p r hp hr hne hpq hrq hp1 hr1 hs
      hpr').trans (le_max_left _ _)
  · intro p r hp hr hne hpq hrq hp1 hr1 hs hpr'
    exact (h2 a S ha hao hS4 hSu hpr heq hdvd h3 q hqS hq3 h3q h p r hp hr hne hpq hrq hp1 hr1 hs
      hpr').trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3_H2_R1
