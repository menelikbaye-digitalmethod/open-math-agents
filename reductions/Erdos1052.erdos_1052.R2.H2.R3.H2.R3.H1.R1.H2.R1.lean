import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1

/-!
Primes t in S whose shift 1 + t is a power of two are t = 2^j - 1 with distinct exponents j >= 2, and the
2-adic valuation of the defining equation gives sum over S of v2(1 + t) <= a + 1; hence the number m of
them satisfies m (m + 3) <= 2 (a + 1) (H1, proved). So the count is bounded once a is bounded in this
setting (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H2
  intro c hc hcf
  obtain ⟨A, hA⟩ := h2 c hc hcf
  refine ⟨2 * (A + 1), ?_⟩
  intro a S
  dsimp only
  intro ha h4 hS hP heq
  have hb := h1 c hc hcf a S ha hS hP heq
  have haA := hA a S ha h4 hS hP heq
  have hm : (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1
