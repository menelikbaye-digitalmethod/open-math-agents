import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Exact 2-adic factorization and squarefree-tail divisibility for Y-rough shifts

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2` by isolating:
1. `H1`: exact 2-adic factorization `2 ^ v₂(1 + t) * ordCompl[2] (1 + t) = 1 + t` with
   `1 ≤ v₂(1 + t)`, `Y < ordCompl[2] (1 + t)`, and `Odd (ordCompl[2] (1 + t))`.
2. `H2`: for `c ≤ Y`, the product of `ordCompl[2] (1 + t)` over any `Y`-rough subset `T ⊆ S`
   divides the squarefree tail product `∏ s ∈ S.filter (fun s => Y < s), s`.
3. `H3`: bounding the `Y`-rough non-Mersenne set `T` under exact 2-adic factorization and
   squarefree-tail divisibility.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- Every `Y`-rough shift with nontrivial odd part has positive 2-adic valuation and odd part
strictly exceeding `Y`. -/
def H1 : Prop :=
  ∀ c : ℕ, ∀ Y : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
      (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
      1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
        Odd (ordCompl[2] (1 + t)) ∧
        2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t

/-- Squarefree-tail divisibility: for `c ≤ Y`, the product of odd parts over any `Y`-rough
subset `T ⊆ S` divides the product of support primes exceeding `Y`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
    ∀ T : Finset ℕ, T ⊆ S →
      (∀ t ∈ T, ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
      (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s

/-- Bounding `Y`-rough non-Mersenne shifts given exact 2-adic factorization and squarefree-tail
divisibility of their odd parts. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ Y M K : ℕ, c ≤ Y ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      ∀ T : Finset ℕ, T ⊆ S →
        (∀ t ∈ T, 1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
          Odd (ordCompl[2] (1 + t)) ∧
          2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t ∧
          ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s →
        T.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2 := by
  classical
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨Y, M, K, hcY, hYMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨Y, M, K, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  let T := S.filter (fun t => ordCompl[2] (1 + t) ≠ 1 ∧
    ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t)
  have hTS : T ⊆ S := Finset.filter_subset _ S
  have hTrough : ∀ t ∈ T, ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t :=
    fun t ht => (Finset.mem_filter.mp ht).2.2
  have hTdvd := h2 c hc Y hcY a S hsub hS hbal T hTS hTrough
  have hTprop : ∀ t ∈ T, 1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
      Odd (ordCompl[2] (1 + t)) ∧
      2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t ∧
      ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t := by
    intro t ht
    obtain ⟨htS, htoc, hrough⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1f, hYoc, hodd, heq⟩ := h1 c Y a S hsub hS t htS htoc hrough
    exact ⟨h1f, hYoc, hodd, heq, hrough⟩
  exact hYMK a S ha hpref hsub hS hbal q hq p r hp hr hdiv hM T hTS hTprop hTdvd

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
