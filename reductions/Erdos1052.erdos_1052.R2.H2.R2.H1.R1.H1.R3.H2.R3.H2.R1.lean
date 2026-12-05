import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3.H2
-- Credit: @idyllize

/-!
Parity split on the exponent `a`. For odd `a`, `3 ∣ 2 ^ a + 1` (proved here and handed to `H1`).
For even `a`, `-1` is a square modulo every prime factor of `2 ^ a + 1`, so all those primes are
`1 mod 4` (proved here via quadratic residues and handed to `H2`). The constants combine by `max`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3_H2_R1

/-- Odd exponent: then `3 ∣ 2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      3 ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

/-- Even exponent: then every prime factor of `2 ^ a + 1` is `1 mod 4`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (∀ p ∈ (2 ^ a + 1).primeFactors, p % 4 = 1) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

lemma three_dvd_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e]; omega

lemma mod_four_of_even {a p : ℕ} (hpos : 0 < a) (ha : Even a) (hp : p.Prime)
    (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := ha
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (m + m) := dvd_pow_self 2 (by omega)
    omega
  have h0 : ((2 ^ (m + m) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ m, by rw [← pow_add]; linear_combination -h0⟩
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3.H2 := by
  intro h1 h2 c hc hc2
  obtain ⟨K₁, B₁, h1⟩ := h1 c hc hc2
  obtain ⟨K₂, B₂, h2⟩ := h2 c hc hc2
  refine ⟨max K₁ K₂, max B₁ B₂, ?_⟩
  intro a S b u ha hS4 hK hSu hpr heq hdvd p r hp hr hpr' hpS hrS hne
  rcases Nat.even_or_odd a with he | ho
  · have hfac : ∀ q ∈ (2 ^ a + 1).primeFactors, q % 4 = 1 := fun q hq =>
      mod_four_of_even (by omega) he (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    exact (h2 a S ha he hS4 (lt_of_le_of_lt (le_max_right _ _) hK) hSu hpr heq hdvd hfac
      p r hp hr hpr' hpS hrS hne).trans (le_max_right _ _)
  · exact (h1 a S ha ho hS4 (lt_of_le_of_lt (le_max_left _ _) hK) hSu hpr heq hdvd
      (three_dvd_of_odd ho) p r hp hr hpr' hpS hrS hne).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3_H2_R1
