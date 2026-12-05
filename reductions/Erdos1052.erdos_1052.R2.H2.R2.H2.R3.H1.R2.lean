import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Prefix-tail split and non-Mersenne witness support-closure

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1` by splitting Mersenne shifts at the
prefix threshold `X = 4096 * (Ω c + 1)`:
1. `H1`: at most `A.card` Mersenne shifts lie in `≤ X`, and every tail Mersenne shift `t > X`
   has exponent `13 ≤ (1 + t).factorization 2`.
2. `H2`: any large witness pair `p * r ∣ 1 + q` (`max 2 c < min p r`) satisfies `p, r ∈ S`,
   `2 * (p * r) ∣ 1 + q`, and `ordCompl[2] (1 + q) ≠ 1`.
3. `H3`: bounding the tail Mersenne shifts (`t > X`, `13 ≤ v₂(1 + t)`) given the support-closed
   non-Mersenne witness.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- Mersenne shifts below `4096 * (Ω c + 1)` are bounded by `A.card`, while tail Mersenne shifts
have 2-adic valuation at least `13`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1))).card ≤ A.card ∧
      ∀ t ∈ S, ordCompl[2] (1 + t) = 1 → 4096 * (Ω c + 1) < t →
        13 ≤ (1 + t).factorization 2 ∧ 1 + t = 2 ^ (1 + t).factorization 2

/-- A large prime pair dividing `1 + q` lies inside `S` and certifies `ordCompl[2] (1 + q) ≠ 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
        p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ ordCompl[2] (1 + q) ≠ 1

/-- Bounding tail Mersenne shifts (`4096 * (Ω c + 1) < t`, `13 ≤ v₂(1 + t)`) with a support-closed
non-Mersenne witness `q`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ q ∈ S, ordCompl[2] (1 + q) ≠ 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 * (Ω c + 1) < t ∧
        13 ≤ (1 + t).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1 := by
  classical
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨M₀, K₀, hMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨max M₀ (max 2 c), A.card + K₀, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  have hM0 : M₀ < min p r := lt_of_le_of_lt (le_max_left _ _) hM
  have hMc : max 2 c < min p r := lt_of_le_of_lt (le_max_right _ _) hM
  obtain ⟨hpref_card, htail_exp⟩ := h1 c hc hcore A hA hA4 a S ha hpref hsub hS
  obtain ⟨hpS, hrS, h2pr, hqne⟩ := h2 c hc hcore a S ha hsub hS hbal q hq p r hp hr hdiv hMc
  have htail_card := hMK a S ha hpref hsub hS hbal q hq hqne p r hp hr hpS hrS h2pr hM0
  have hcov : S.filter (fun t => ordCompl[2] (1 + t) = 1) ⊆
      S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1)) ∪
      S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 * (Ω c + 1) < t ∧
        13 ≤ (1 + t).factorization 2) := by
    intro t ht
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp ht
    by_cases hle : t ≤ 4096 * (Ω c + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htS, htoc, hle⟩)
    · have hgt : 4096 * (Ω c + 1) < t := lt_of_not_ge hle
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htS, htoc, hgt, (htail_exp t htS htoc hgt).1⟩)
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2
