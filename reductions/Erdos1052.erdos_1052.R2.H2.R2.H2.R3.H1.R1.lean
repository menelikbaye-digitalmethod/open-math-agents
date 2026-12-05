import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Mersenne exponent characterization and 2-adic valuation budget

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1` by showing:
1. `H1`: every `t ∈ S` with `ordCompl[2] (1 + t) = 1` is a Mersenne prime `1 + t = 2 ^ k`
   with prime exponent `k = (1 + t).factorization 2 ≥ 2`, and `t ↦ k` is injective on such shifts.
2. `H2`: the exact balance equation enforces the 2-adic budget `∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1`.
3. `H3`: bounding the image of prime Mersenne exponents under this 2-adic valuation budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- Shifts with `ordCompl[2] (1 + t) = 1` are Mersenne primes with prime exponent `k ≥ 2`,
uniquely determined by `k = (1 + t).factorization 2`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      (∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
        2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
          1 + t = 2 ^ (1 + t).factorization 2) ∧
      Set.InjOn (fun t => (1 + t).factorization 2)
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ)

/-- Exact 2-adic budget: the sum of 2-adic valuations of `1 + t` over `S` is at most `a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1

/-- Bounding the set of prime Mersenne exponents in `S` under the 2-adic valuation budget. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 →
      (∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
        ((1 + t).factorization 2).Prime ∧ 1 + t = 2 ^ (1 + t).factorization 2) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).image (fun t => (1 + t).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H1 := by
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨M, K, hMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨M, K, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  obtain ⟨hchar, hinj⟩ := h1 c hc hcore a S ha hsub hS
  obtain ⟨hsum, _⟩ := h2 c hc hcore a S ha hsub hS hbal
  have himg := hMK a S ha hpref hsub hS hbal hsum
    (fun t ht hoc => ⟨(hchar t ht hoc).2.1, (hchar t ht hoc).2.2⟩) q hq p r hp hr hdiv hM
  rwa [Finset.card_image_of_injOn hinj] at himg

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1
