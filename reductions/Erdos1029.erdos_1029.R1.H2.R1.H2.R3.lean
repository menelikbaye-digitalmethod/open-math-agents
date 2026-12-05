import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R3 of step Erdos1029.erdos_1029.R1.H2.R1.H2
-- Credit: @Saschadss

/-!
# Alon–Spencer Exponential Asymmetric LLL Reduction for `k = 4s + 2` (Erdős Problem 1029)

Reduces `Erdos1029.erdos_1029.R1.H2.R1.H2` (multiplicative asymmetric-LLL weighted Ramsey graph
distributions for `k = 4s + 2`) to the additive exponential LLL criterion of Alon and Spencer:

* `H1` (Alon–Spencer Exponential Asymmetric LLL Criterion, standalone provable theorem):
  whenever `Γ i ⊆ I`, `0 ≤ x i ≤ 1 / 2`, and `p i ≤ x i * exp (-2 * ∑ j ∈ Γ i, x j)` on `I`,
  the multiplicative LLL inequality `p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)` holds for all `i ∈ I`.
* `H2` (Additive exponential-LLL weighted Ramsey distributions for `k = 4s + 2`):
  replaces the neighborhood product `∏ j ∈ Γ i, (1 - x j)` by the linearized additive exponential
  `exp (-2 * ∑ j ∈ Γ i, x j)` with `x i ∈ [0, 1 / 2]`.
  Lossless: any Ramsey graph on `Fin n` satisfies this with `m = 0, M = 1, K = 0, I = ∅`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3

open SimpleGraph Finset
open scoped BigOperators

/-- Alon–Spencer Exponential Asymmetric LLL Parameter Criterion:
if `Γ i ⊆ I`, `0 ≤ x i ≤ 1 / 2`, and `p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)` for all
`i ∈ I`, then `p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)` for all `i ∈ I`. -/
def H1 : Prop :=
  ∀ (K : ℕ) (I : Finset (Fin K)) (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
    (∀ i ∈ I, Γ i ⊆ I) →
    (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) →
    (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) →
    ∀ i ∈ I, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)

/-- Additive exponential-LLL weighted Ramsey distributions with alteration budget `m` for
`k = 4s + 2`. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M K : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ i ∈ I, Γ i ⊆ I) ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) ∧
      (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
          p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R1.H2 := by
  intro hExpLLL hFam a
  obtain ⟨N, hN⟩ := hFam a
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨m, M, K, g, w, I, E, Γ, p, x, hw0, hwpos, hΓ, hx, hp, hcond, havoid⟩ := hN s hs
  refine ⟨m, M, K, g, w, I, E, Γ, p, x, hw0, hwpos, hΓ, ?_, ?_, hcond, havoid⟩
  · intro i hi
    exact ⟨(hx i hi).1, by linarith [(hx i hi).2]⟩
  · exact hExpLLL K I Γ p x hΓ hx hp

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3
