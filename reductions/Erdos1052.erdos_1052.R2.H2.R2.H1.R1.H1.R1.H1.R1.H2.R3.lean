import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1

/-!
# Unitary Completion Reconstruction, Max-Prime Divisibility, and 2-adic Balance Reduction

Splits Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2 into four components:
1. H1: Unitary perfect reconstruction: any valid squarefree completion (c, a, S) yields an
   actual unitary perfect number n = (2 ^ a * c) * prod S with v_2(n) = a and v_p(n) = 1 on S.
2. H2: Largest-prime divisibility (max(S) divides sigma*(2 ^ a * c)) and strict squarefree
   abundancy inequality prod_{p in S} (1 + p) < 2 * prod_{p in S} p.
3. H3: Exact 2-adic valuation balance and mod-4 surplus bound relating S, c, and a.
4. H4: The open core enriched with these three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3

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
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      Erdos1052.IsUnitaryPerfect (b * ∏ p ∈ S, p) →
      (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ m ∣ u) →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      (∑ p ∈ S, (1 + p).factorization 2) +
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 →
      S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card ≤ a + 1 →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      a = 2 ^ padicValNat 2 a

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨X1, X2, hX⟩ := h4 c hc hpow
  refine ⟨X1, X2, fun a S hm0 hm1 hm2 hm3 hm4 hm5 hm6 => ?_⟩
  have hup := (h1 c a S hc hm0 hm5 hm6).1
  obtain ⟨hmax, hlt⟩ := h2 c a S hc hm0 hm1 hm5 hm6
  obtain ⟨hsum2, hcard2⟩ := h3 c a S hc hm0 hm5 hm6
  exact hX a S hm0 hm1 hm2 hm3 hm4 hm5 hm6 hup hmax hlt hsum2 hcard2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3
