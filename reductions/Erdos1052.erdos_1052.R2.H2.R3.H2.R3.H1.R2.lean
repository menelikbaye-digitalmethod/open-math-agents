import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-!
# Mod-3 Parity Lock and Lower-Bound Reduction for High-Jump Chain Heads (`R2.H2.R3.H2.R3.H1.R2`)

For every high-jump chain head `q ∈ S` with `r = ordCompl[2] (1 + q) ∈ S` and `32 ∣ 1 + q`,
since `r ≥ 3` and `q` is prime we have `95 ≤ q`, `q % 3 ≠ 0`, `q % 5 ≠ 0`, and whenever
`r % 3 = 1`, the 2-adic valuation `(1 + q).factorization 2` must be odd and `q % 3 = 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1` into:
1. `H1`: local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions.
2. `H2`: uniform chain-head count bound intersected with these local modular invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2

/-- Local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 3 ≤ r → 32 ∣ 1 + q → ordCompl[2] (1 + q) = r →
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
      (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)

/-- Uniform chain-head count bound refined by the local modular invariants. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hhead⟩ := Finset.mem_filter.mp hq
    have hqprime := (hpS q hqS).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨h95, hq3, hq5, hlock⟩ := h1 q (ordCompl[2] (1 + q)) hqprime hr3 h32 rfl
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hhead, h95, hq3, hq5, hlock⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2
