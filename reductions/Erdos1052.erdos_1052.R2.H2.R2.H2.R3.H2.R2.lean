import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3

/-!
# Prime vs composite odd-part decomposition and prefix exclusion for Y-rough shifts

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2` by decomposing `Y`-rough non-Mersenne
shifts into prime-odd-part versus composite-odd-part shifts outside the fixed prefix `A`:
1. `H1`: every `Y`-rough shift with `ordCompl[2] (1 + t) ≠ 1` has either a prime odd part `> Y`
   or two prime factors `v, w > Y` with `v * w ∣ ordCompl[2] (1 + t)`.
2. `H2`: once `4096 * (Ω c + 1) ≤ Y`, every such shift satisfies `2 * Y < t` and `t ∉ A`.
3. `H3`: bounding the prime-odd-part and composite-odd-part `Y`-rough tail shifts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2

open scoped BigOperators ArithmeticFunction.Omega Classical
open ArithmeticFunction

/-- Every `Y`-rough shift with nontrivial odd part either has prime odd part `> Y` or carries a
product `v * w ∣ ordCompl[2] (1 + t)` of two primes exceeding `Y`. -/
def H1 : Prop :=
  ∀ Y : ℕ, ∀ t : ℕ,
    ordCompl[2] (1 + t) ≠ 1 →
    (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
    ((ordCompl[2] (1 + t)).Prime ∧ Y < ordCompl[2] (1 + t)) ∨
    (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧ v * w ∣ ordCompl[2] (1 + t))

/-- When `4096 * (Ω c + 1) ≤ Y`, every `Y`-rough non-Mersenne shift satisfies `2 * Y < t` and `t ∉ A`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ∀ A : Finset ℕ, ∀ Y : ℕ, 4096 * (Ω c + 1) ≤ Y →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
        (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        2 * Y < t ∧ t ∉ A

/-- Bounding tail `Y`-rough shifts (`2 * Y < t`, `t ∉ A`) separated into prime odd part and
composite odd part. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ Y M K : ℕ, 4096 * (Ω c + 1) ≤ Y ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      (S.filter (fun t => 2 * Y < t ∧ t ∉ A ∧
        ((ordCompl[2] (1 + t)).Prime ∧ Y < ordCompl[2] (1 + t)))).card +
      (S.filter (fun t => 2 * Y < t ∧ t ∉ A ∧
        (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧ v * w ∣ ordCompl[2] (1 + t)))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.H2 := by
  classical
  intro h1 h2 h3 c hc hcore A hA hA4
  obtain ⟨Y, M, K, hY, hYMK⟩ := h3 c hc hcore A hA hA4
  refine ⟨Y, M, K, ?_⟩
  intro a S b u ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  have hsum := hYMK a S ha hpref hsub hS hbal q hq p r hp hr hdiv hM
  have hcov : S.filter (fun t => ordCompl[2] (1 + t) ≠ 1 ∧
        ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) ⊆
      S.filter (fun t => 2 * Y < t ∧ t ∉ A ∧
        ((ordCompl[2] (1 + t)).Prime ∧ Y < ordCompl[2] (1 + t))) ∪
      S.filter (fun t => 2 * Y < t ∧ t ∉ A ∧
        (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧ v * w ∣ ordCompl[2] (1 + t))) := by
    intro t ht
    obtain ⟨htS, htoc, hrough⟩ := Finset.mem_filter.mp ht
    obtain ⟨h2Yt, htA⟩ := h2 c hc A Y hY a S hpref hsub hS t htS htoc hrough
    rcases h1 Y t htoc hrough with hpr | hcomp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htS, h2Yt, htA, hpr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htS, h2Yt, htA, hcomp⟩)
  exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans hsum

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2
