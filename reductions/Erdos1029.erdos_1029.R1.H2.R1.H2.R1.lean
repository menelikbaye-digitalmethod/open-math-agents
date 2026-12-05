import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H2.R1.H2
-- Credit: @Saschadss

/-!
# Symmetric Lovász Local Lemma and uniform-family reduction for `k = 4s + 2` (Erdős Problem 1029)

Reduces `Erdos1029.erdos_1029.R1.H2.R1.H2` (existence of general asymmetric-LLL weighted Ramsey
graph distributions for `k = 4s + 2`) to:

* `H1` (Symmetric-to-asymmetric LLL parameter specialization, standalone provable lemma):
  whenever `0 ≤ p` and `exp 1 * p * (D + 1) ≤ 1`, there exists `x ∈ [0, 1)` with
  `p ≤ x * (1 - x) ^ D`.
* `H2` (Uniform unweighted symmetric-LLL Ramsey families with alteration budget `m`):
  eliminates arbitrary real weights `w`, per-event probabilities `p i`, and per-event slack
  parameters `x i`, replacing them with uniform cardinality bounds and a single dependency
  degree `D` satisfying `exp 1 * p * (D + 1) ≤ 1`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators

/-- Symmetric-to-asymmetric LLL parameter specialization: whenever `0 ≤ p` and
`exp 1 * p * (D + 1) ≤ 1`, there exists `x ∈ [0, 1)` with `p ≤ x * (1 - x) ^ D`. -/
def H1 : Prop :=
  ∀ (D : ℕ) (p : ℝ), 0 ≤ p → Real.exp 1 * p * ((D : ℝ) + 1) ≤ 1 →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ p ≤ x * (1 - x) ^ D

/-- Uniform unweighted symmetric-LLL Ramsey graph families with alteration budget `m` for `k = 4s + 2`. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M K D : ℕ) (g : Fin M → SimpleGraph (Fin (n + m)))
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p : ℝ),
      0 < M ∧ 0 ≤ p ∧ Real.exp 1 * p * ((D : ℝ) + 1) ≤ 1 ∧
      (∀ i ∈ I, Γ i ⊆ I ∧ (Γ i).card ≤ D) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (((E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) ≤
          p * ((((Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ))) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

lemma pow_le_prod_const_of_card_le {α : Type*} {s : Finset α} {x : ℝ} {D : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hcard : s.card ≤ D) :
    (1 - x) ^ D ≤ ∏ _j ∈ s, (1 - x) := by
  rw [Finset.prod_const]
  exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R1.H2 := by
  intro hSym hFam a
  obtain ⟨N, hN⟩ := hFam a
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨m, M, K, D, g, I, E, Γ, p, hM, hp0, hlll, hΓ, hcond, havoid⟩ := hN s hs
  obtain ⟨x, hx0, hx1, hpx⟩ := hSym D p hp0 hlll
  refine ⟨m, M, K, g, (fun _ => (1 : ℝ)), I, E, Γ, (fun _ => p), (fun _ => x),
    ?_, ?_, ?_, ?_, ?_, ?_, havoid⟩
  · intro _
    exact zero_le_one
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hM
  · intro i hi
    exact (hΓ i hi).1
  · intro _ _
    exact ⟨hx0, hx1⟩
  · intro i hi
    have hpow := pow_le_prod_const_of_card_le hx0 hx1 (hΓ i hi).2
    exact hpx.trans (mul_le_mul_of_nonneg_left hpow hx0)
  · intro i hi S hSI hiS hdisj
    have hc := hcond i hi S hSI hiS hdisj
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hc

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R1
