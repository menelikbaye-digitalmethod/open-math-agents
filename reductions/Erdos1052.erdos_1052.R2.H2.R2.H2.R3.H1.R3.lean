import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Triangular 2-adic bound and seed-or-shift source of large Mersenne shifts

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1` by isolating:
1. `H1`: distinct Mersenne exponents `≥ 2` within the 2-adic budget force
   `M.card * (M.card + 3) ≤ 2 * (a + 1)`.
2. `H2`: every support prime `t > c + 1` is fed either by `2 ^ a + 1` or by some shift `1 + y`.
3. `H3`: bounding large Mersenne shifts (`c + 1 < t`) fed by `2 ^ a + 1` or `1 + y` under the
   quadratic exponent bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- The Mersenne subset `M` of `S` satisfies the triangular bound `M.card * (M.card + 3) ≤ 2 * (a + 1)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      M.card * (M.card + 3) ≤ 2 * (a + 1)

/-- Every support prime exceeding `c + 1` divides either `2 ^ a + 1` or `1 + y` for some `y ∈ S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y

/-- Bounding large Mersenne shifts (`c + 1 < t`) fed by `2 ^ a + 1` or a support shift under the
triangular 2-adic bound. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ c + 1 < t ∧
        (t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1 := by
  classical
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨M₀, K₀, hMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨M₀, (c + 2) + K₀, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  have htri := h1 c hc hcore a S ha hsub hS hbal
  have hsrc := h2 c hc hcore a S ha hsub hS hbal
  have hlarge := hMK a S ha hpref hsub hS hbal htri q hq p r hp hr hdiv hM
  have hcov : S.filter (fun t => ordCompl[2] (1 + t) = 1) ⊆
      Finset.range (c + 2) ∪
      S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ c + 1 < t ∧
        (t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y)) := by
    intro t ht
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp ht
    by_cases hle : t ≤ c + 1
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have hgt : c + 1 < t := lt_of_not_ge hle
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htS, htoc, hgt, hsrc t htS hgt⟩)
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hle
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
