import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Large support-child extraction and witness support-closure for Y-rough shifts

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2` by showing:
1. `H1`: for `Y ≥ c`, every non-Mersenne `Y`-rough shift `t ∈ S` has a support child `v ∈ S`
   with `Y < v`, `v ∣ 1 + t`, and `2 * v ≤ 1 + t`.
2. `H2`: any large witness pair `p * r ∣ 1 + q` (`max 2 c < min p r`) lies inside `S` with
   `2 * (p * r) ∣ 1 + q` and the 2-adic budget `∑ s ∈ S, (1 + s).factorization 2 ≤ a + 1`.
3. `H3`: bounding `Y`-rough shifts possessing a large support child `v ∈ S` (`Y < v`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- For `Y ≥ c`, every `Y`-rough shift with nontrivial odd part has a support child `v ∈ S`
satisfying `Y < v`, `v ∣ 1 + t`, and `2 * v ≤ 1 + t`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
        (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        ∃ v ∈ S, Y < v ∧ v ∣ 1 + t ∧ 2 * v ≤ 1 + t

/-- Support-closure of a large witness pair `p * r ∣ 1 + q` together with the exact 2-adic budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
        p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ (∑ s ∈ S, (1 + s).factorization 2) ≤ a + 1

/-- Bounding `Y`-rough shifts with a large support child `v ∈ S` under support-closed witness and
2-adic valuation budget. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ Y M K : ℕ, c ≤ Y ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (∑ s ∈ S, (1 + s).factorization 2) ≤ a + 1 →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → M < min p r →
      (S.filter (fun t => (∃ v ∈ S, Y < v ∧ v ∣ 1 + t ∧ 2 * v ≤ 1 + t) ∧
        ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2 := by
  classical
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨Y, M₀, K, hcY, hYMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨Y, max M₀ (max 2 c), K, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  have hM0 : M₀ < min p r := lt_of_le_of_lt (le_max_left _ _) hM
  have hMc : max 2 c < min p r := lt_of_le_of_lt (le_max_right _ _) hM
  obtain ⟨hpS, hrS, h2pr, hsum⟩ := h2 c hc hcore a S ha hsub hS hbal q hq p r hp hr hdiv hMc
  have hchild := h1 c hc hcore Y hcY a S ha hsub hS hbal
  have hbound := hYMK a S ha hpref hsub hS hbal hsum q hq p r hp hr hpS hrS h2pr hM0
  have hsubf : S.filter (fun t => ordCompl[2] (1 + t) ≠ 1 ∧
        ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) ⊆
      S.filter (fun t => (∃ v ∈ S, Y < v ∧ v ∣ 1 + t ∧ 2 * v ≤ 1 + t) ∧
        ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) := by
    intro t ht
    obtain ⟨htS, htoc, hrough⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htS, hchild t htS htoc hrough, hrough⟩
  exact (Finset.card_le_card hsubf).trans hbound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1
