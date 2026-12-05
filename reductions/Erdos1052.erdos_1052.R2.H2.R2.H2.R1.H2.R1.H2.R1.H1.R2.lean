import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Unitary Completion Reconstruction, Max-Prime Divisibility, and 2-adic Balance Reduction

Splits Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1 into four components:
1. H1: Unitary perfect reconstruction: any valid squarefree completion (c, a, S) yields an
   actual unitary perfect number n = (2 ^ a * c) * prod S with v_2(n) = a and v_p(n) = 1 on S.
2. H2: Largest-prime divisibility (max(S) divides sigma*(2 ^ a * c)) and strict squarefree
   abundancy inequality prod_{p in S} (1 + p) < 2 * prod_{p in S} p.
3. H3: Exact 2-adic valuation balance and mod-4 surplus bound relating S, c, and a.
4. H4: The open core enriched with these three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2

open scoped Classical

/-- Any valid squarefree completion (c, a, S) constructs a unitary perfect number. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    Erdos1052.IsUnitaryPerfect ((2 ^ a * c) * ∏ p ∈ S, p) ∧
      ((2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a ∧
      (∀ p ∈ S, ((2 ^ a * c) * ∏ p ∈ S, p).factorization p = 1)

/-- The largest prime in S divides sigma*(2 ^ a * c) and S has abundancy strictly below 2. -/
def H2 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → 4 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧
      m ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ∧
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

/-- Exact 2-adic valuation balance and mod-4 surplus bound on (c, a, S). -/
def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 ∧
    S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card ≤ a + 1

/-- Open core enriched with unitary reconstruction, max-prime divisibility, and 2-adic balance. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      Erdos1052.IsUnitaryPerfect (b * ∏ p ∈ S, p) →
      (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ m ∣ u) →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      (∑ p ∈ S, (1 + p).factorization 2) +
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 →
      S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card ≤ a + 1 →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ c.primeFactors →
      p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → p * r ∣ 1 + q →
      min p r ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hc h1c hpow
  obtain ⟨B, hB⟩ := h4 c hc h1c hpow
  refine ⟨B, fun a S hm0 hm1 hm2 hm3 hm4 => ?_⟩
  have hup := (h1 c a S hc hm0 hm3 hm4).1
  obtain ⟨hmax, hlt⟩ := h2 c a S hc hm0 hm1 hm3 hm4
  obtain ⟨hsum2, hcard2⟩ := h3 c a S hc hm0 hm3 hm4
  exact hB a S hm0 hm1 hm2 hm3 hm4 hup hmax hlt hsum2 hcard2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2
