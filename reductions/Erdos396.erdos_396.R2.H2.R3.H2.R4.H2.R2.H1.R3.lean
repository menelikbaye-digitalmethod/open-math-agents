import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

/-!
# Decoupled Budget Calibration and Uniform-Scale Smoothness Reduction

This reduction decomposes `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1`
into two elementary, self-contained provable lemmas (`H1` and `H2`) and one
pure uniform-threshold simultaneous smoothness density conjecture (`H3`):

1. `H1` (Asymptotic budget calibration): any uniform linear lower density bound
   `T ≤ K * S` beats the sieve budget `c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))`
   once `B ≥ max (2 * k + 2) (3 * K * c * (k + 1))` and `T` is large enough
   relative to `k`, `c`, `K`, and `M`.
2. `H2` (Upper-window prefix truncation): discarding shifts `t` with
   `2 * K * (t + 1) < T` converts a `1 / K`-dense set satisfying the uniform
   prime bound `2 * K * p ^ 2 ≤ M * T` into a `1 / (2 * K)`-dense subset of
   the local `√(2n)`-smooth tuple filter.
3. `H3` (Uniform-scale simultaneous square-root smoothness density): for each
   `k`, there is `K > 0` such that along every progression `M * (t + 1) - 1`
   with `M > k + 1`, eventually a `1 / K` fraction of `t < T` satisfy the
   uniform prime bound `2 * K * p ^ 2 ≤ M * T` on all `k + 1` offsets.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3

open Finset
open scoped Classical

/-- Asymptotic budget calibration turning any uniform linear lower density
`T ≤ K * S` into strict domination over the sieve budget
`c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))` for all large `B` and `T`. -/
def H1 : Prop :=
  ∀ k c K : ℕ, 1 ≤ c → 0 < K →
    ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
      ∀ B M : ℕ, B₁ ≤ B →
        ∃ T₁ : ℕ, ∀ T S : ℕ, T₁ ≤ T → T ≤ K * S →
          c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < S

/-- Upper-window truncation converting uniform-threshold simultaneous smoothness
density `1 / K` on `range T` into local square-root smoothness density
`1 / (2 * K)` for every prime cutoff `B`. -/
def H2 : Prop :=
  ∀ k K B M T : ℕ, 0 < K → k + 1 < M →
    T ≤ K * ((range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime →
        p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card →
    T ≤ 2 * K * ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

/-- Uniform-scale eventual simultaneous square-root smoothness density along
shifted arithmetic progressions `M * (t + 1) - 1`, free of `c`, `B`, and
shift-dependent prime bounds. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        T ≤ K * ((range T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime →
            p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1 := by
  intro h1 h2 h3 k c hc
  obtain ⟨K, hK, hsmooth⟩ := h3 k
  obtain ⟨B₁, hB₁, hcal⟩ := h1 k c (2 * K) hc (by omega)
  refine ⟨B₁, hB₁, fun B hB M hM _ => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hsmooth M hM
  obtain ⟨T₁, hT₁⟩ := hcal B M hB
  refine ⟨max T₀ T₁, fun T hT => ?_⟩
  have hunif := hT₀ T ((le_max_left T₀ T₁).trans hT)
  have hloc := h2 k K B M T hK hM hunif
  exact hT₁ T _ ((le_max_right T₀ T₁).trans hT) hloc

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3
