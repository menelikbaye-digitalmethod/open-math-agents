import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1
import Mathlib

/-!
H1 turns a power-type lower bound y>=x^exp(-delta) into an additive upper
bound delta on the loss in log log. H2 is an explicit power-length version
of the open density-increment core: its length loss is bounded by the drop
in C*p^beta. Main combines H1 with that drop and the input budget to prove
the parent's output budget. H2 is a sufficient quantitative core; this
reduction does not claim to prove or weaken that open core.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ x y δ : ℝ, 1 < x → 1 < y → x ^ exp (-δ) ≤ y →
    log (log x) - δ ≤ log (log y)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ β C T R₀ : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ (N : ℕ) (S : Finset ℕ),
      2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      let p := max 2 (log (2 * (N : ℝ) / (S.card : ℝ)))
      T < p → C * p ^ β + R ≤ log (log (N : ℝ)) →
      ∃ (a q M : ℕ) (δ : ℝ), 0 < q ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
        let p' := max 2 (log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ p' + 1 ≤ p ∧
          (N : ℝ) ^ exp (-δ) ≤ (M : ℝ) ∧ δ ≤ C * (p ^ β - p' ^ β)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1.H1 := by
  intro logloss core k hk
  obtain ⟨β, C, T, R₀, hβ, hβ1, hC, hstep⟩ := core k hk
  refine ⟨β, C, T, R₀, hβ, hβ1, hC, ?_⟩
  intro R hR N S hN hS hcard hfree p hT hbudget
  obtain ⟨a, q, M, δ, hq, hM, hinside, hU, hdrop, hlength, hδ⟩ :=
    hstep R hR N S hN hS hcard hfree hT hbudget
  refine ⟨a, q, M, hq, hM, hinside, hU, hdrop, ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hloss := logloss (N : ℝ) (M : ℝ) δ hN1 hM1 hlength
  dsimp [p] at hbudget
  nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2
