import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1
import Mathlib

/-!
# Quadratic-reciprocity seed exclusion and 2-adic weight bound for `32 ∣ 1 + q` chains

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3` (bounding `E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s))`).

- `H1`: factors `u` and establishes the exact 2-adic valuation balance and `5 * (S.filter (32 ∣ 1 + ·)).card ≤ a + 1`.
- `H2`: proves by quadratic reciprocity that every prime `q` with `32 ∣ 1 + q` satisfies `q % 32 = 31`,
  `5 ≤ (1 + q).factorization 2`, and `¬ q ∣ 2 ^ a + 1` for every `a`.
- `H3`: derives the uniform mod-3 bound `(S.filter (· % 3 = 2)).card ≤ c.factorization 3 + 1`
  and `1 + q = 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)`.
- `H4`: reduces the target to the structurally enriched regime with all derived invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4

open scoped BigOperators

def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) = a + 1 ∧
    5 * (S.filter (fun q => 32 ∣ 1 + q)).card ≤ a + 1

def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 32 ∣ 1 + q →
    q % 32 = 31 ∧ 5 ≤ (1 + q).factorization 2 ∧ ¬ q ∣ 2 ^ a + 1

def H3 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 ∧
    (∀ q ∈ S, 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q)

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      5 * (S.filter (fun q => 32 ∣ 1 + q)).card ≤ a + 1 →
      (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (∀ q ∈ E, q % 32 = 31 ∧ 5 ≤ (1 + q).factorization 2 ∧ ¬ q ∣ 2 ^ a + 1 ∧
        2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q) →
      (E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s))).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hc_odd hc_pow
  obtain ⟨K, hK⟩ := h4 c hc_odd hc_pow
  refine ⟨K, ?_⟩
  intro a S
  dsimp only
  intro ha hScard hSsub hS hbal
  obtain ⟨_, h5E⟩ := h1 c a S hc_odd ha hS hbal
  obtain ⟨hmod3, hord_eq⟩ := h3 c a S hc_odd ha hS hbal
  have hEprop : ∀ q ∈ S.filter (fun q =>
      let r := ordCompl[2] (1 + q)
      r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
      r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2)),
      q % 32 = 31 ∧ 5 ≤ (1 + q).factorization 2 ∧ ¬ q ∣ 2 ^ a + 1 ∧
      2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q := by
    intro q hq
    have hqm := Finset.mem_filter.mp hq
    have h2' := h2 q a (hS q hqm.1).1 hqm.2.2.1
    exact ⟨h2'.1, h2'.2.1, h2'.2.2, hord_eq q hqm.1⟩
  exact hK a S ha hScard hSsub hS hbal h5E hmod3 hEprop

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
