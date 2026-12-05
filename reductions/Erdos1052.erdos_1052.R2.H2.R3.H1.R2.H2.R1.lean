import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2

/-!
# Seed-core factorization, odd-demand divisibility, and prime-source tracing for Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2` into three steps:
- `H1`: exact seed-core factorization `u = (2 ^ a + 1) * σ*(c)` and `2 ^ a + 1 ∣ c * ∏ p ∈ S, p`.
- `H2`: odd-demand divisibility `(∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q` and the
  prime-source trichotomy for every `r ∈ S`.
- `H3`: target bound carrying `2 ^ a + 1 ∣ c * ∏ p ∈ S, p`, odd-demand divisibility, and
  prime-source tracing.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1

/-- Exact seed-core factorization `u = (2 ^ a + 1) * σ*(c)` and odd-part seed divisibility
`2 ^ a + 1 ∣ c * ∏ p ∈ S, p`. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u = (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
    2 ^ a + 1 ∣ c * ∏ p ∈ S, p

/-- Odd-demand divisibility `(∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q` and prime-source
trichotomy for every `r ∈ S`. -/
def H2 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q ∧
    ∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
      ∃ p ∈ S, r < p ∧ r ∣ 1 + p

/-- Target bound carrying seed divisibility, odd-demand divisibility, and prime-source trichotomy. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S, (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).card ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨L, hB⟩ := h3 c hc hpow
  refine ⟨L, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSsub hpS hbal
  obtain ⟨_, hseed⟩ := h1 c a hc ha5 S hbal
  obtain ⟨hodd, hsrc⟩ := h2 c a hc ha5 S hpS hbal
  exact hB a S ha5 hS4 hSsub hpS hbal hseed hodd hsrc

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
