import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
import Mathlib

/-!
# Uniform-Threshold Smoothness Reduction via Upper-Window Truncation

This reduction removes both the shift-dependent smoothness threshold
`p ^ 2 ≤ 2 * (M * (t + 1) - 1)` and the auxiliary prime cutoff `B` from the
simultaneous square-root smoothness density problem.

`H1` is a provable combinatorial and arithmetic truncation lemma: from any
subset `A₀ ⊆ range X` of density at least `1 / K`, discarding the initial
prefix `2 * K * (t + 1) < X` preserves density at least `1 / (2 * K)` while
upgrading the uniform smoothness bound `2 * K * p ^ 2 ≤ M * X` to the local
bound `p ^ 2 ≤ 2 * (M * (t + 1) - 1)` for every surviving shift `t`.

`H2` isolates the remaining simultaneous smoothness density problem with a
uniform scale-only prime bound `2 * K * p ^ 2 ≤ M * 4 ^ m` and no cutoff `B`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2

open Finset

/-- Upper-window prefix truncation: removing shifts with `2 * K * (t + 1) < X`
from a `1 / K`-dense subset `A₀ ⊆ range X` leaves a `1 / (2 * K)`-dense subset
on which the uniform bound `2 * K * p ^ 2 ≤ M * X` implies the local bound
`p ^ 2 ≤ 2 * (M * (t + 1) - 1)`. -/
def H1 : Prop :=
  ∀ K M X : ℕ, 0 < K → 2 ≤ M →
    ∀ A₀ : Finset ℕ, A₀ ⊆ range X → X ≤ K * A₀.card →
      ∃ A : Finset ℕ, A ⊆ A₀ ∧ X ≤ 2 * K * A.card ∧
        ∀ t ∈ A, ∀ p : ℕ, 2 * K * p ^ 2 ≤ M * X → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

/-- Uniform-threshold simultaneous square-root smoothness density in shifted
arithmetic progressions, independent of any auxiliary prime cutoff `B`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ M H : ℕ, k + 1 < M →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * 4 ^ m

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2.H2 := by
  intro h1 h2 k
  obtain ⟨K, hK, hsmooth⟩ := h2 k
  refine ⟨2 * K, by omega, fun B M H hM _ => ?_⟩
  obtain ⟨m, hm, A₀, hA₀_sub, hA₀_card, hA₀_p⟩ := hsmooth M H hM
  obtain ⟨A, hA_sub, hA_card, hA_lift⟩ := h1 K M (4 ^ m) hK (by omega) A₀ hA₀_sub hA₀_card
  refine ⟨m, hm, A, hA_sub.trans hA₀_sub, hA_card, ?_⟩
  intro t ht p hp _ i hi hdvd
  exact hA_lift t ht p (hA₀_p t (hA_sub ht) i hi p hp hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2
