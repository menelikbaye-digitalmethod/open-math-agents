import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

open scoped BigOperators

def H1 : Prop :=
  ∀ D k a : ℕ, ∀ T : Finset ℕ,
    Odd D → 1 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
    let M := T.filter (fun t => ordCompl[2] (1 + t) = 1)
    M.card * (M.card + 3) ≤ 2 * (a + 1 - k)

def H2 : Prop :=
  ∀ D k a : ℕ, ∀ T : Finset ℕ,
    Odd D → 1 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
    ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ D ∨ r ∈ T

def H3 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
      (T.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((T.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ d ∨ r ∈ T}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H2 := by
  intro hH1 hH2 hH3 d k hd hd1 hdk hk2d hcard hno
  refine (hH3 d k hd hd1 hdk hk2d hcard hno).subset fun a ha => ?_
  obtain ⟨hamax, T, hTp, hbal⟩ := ha
  have h1a : 1 ≤ a := by omega
  have hT2 : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hTp p hp).1, (hTp p hp).2.1⟩
  have htri := hH1 d k a T hd h1a hT2 hbal
  have hsh := hH2 d k a T hd h1a hT2 hbal
  exact ⟨hamax, T, hTp, hbal, htri, hsh⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
