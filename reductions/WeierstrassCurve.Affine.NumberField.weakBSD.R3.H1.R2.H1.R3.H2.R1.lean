import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3
import Mathlib

/-!
# Locally Uniform Convergence of Smoothed L-Series via Pointwise Limit and Compact Uniform Cauchy

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2` (locally uniform
convergence on `{s : ℂ | 1 / 2 < s.re}` of the exponentially smoothed partial sums
`S_n(s) = ∑ m ∈ Finset.range n, exp(-m / (n + 1)) * LSeries.term E.LFunction s m`) to
two canonical analytic hypotheses:

- `H1` (Pointwise convergence on `{s : ℂ | 1 / 2 < s.re}`): there exists `G : ℂ → ℂ`
  such that `S_n(s) → G(s)` for every `s` with `1 / 2 < s.re`.
- `H2` (Uniform Cauchy criterion on compact subsets of `{s : ℂ | 1 / 2 < s.re}`): for
  every compact subset `C ⊆ {s : ℂ | 1 / 2 < s.re}` and every `ε > 0`, there exists `N`
  such that `‖S_n(s) - S_m(s)‖ ≤ ε` for all `n, m ≥ N` and all `s ∈ C`.

In `main`, we use openness of `{s : ℂ | 1 / 2 < s.re}` to reduce locally uniform
convergence to uniform convergence on compact subsets `C`, and pass to the limit `m → ∞`
in the uniform Cauchy bound `‖S_n(s) - S_m(s)‖ ≤ ε / 2` via `H1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1

open Filter Topology

/-- Pointwise convergence of the exponentially smoothed partial sums of `E.LSeries` on
`{s : ℂ | 1 / 2 < s.re}`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re →
      Tendsto
        (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
          Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        atTop (𝓝 (G s))

/-- Uniform Cauchy criterion on every compact subset `C ⊆ {s : ℂ | 1 / 2 < s.re}` for
the exponentially smoothed partial sums of `E.LSeries`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ), C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H2 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨G, hG⟩ := h1 K E
  refine ⟨G, ?_⟩
  let S : ℕ → ℂ → ℂ := fun n s ↦
    ∑ m ∈ Finset.range n,
      Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
        LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m
  have hU_open : IsOpen {s : ℂ | 1 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro C hCU hC
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h2 K E C hCU hC (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
  have hts : Tendsto (fun m ↦ S m s) atTop (𝓝 (G s)) := hG s (hCU hs)
  have htn : Tendsto (fun m ↦ ‖S n s - S m s‖) atTop (𝓝 ‖S n s - G s‖) :=
    (tendsto_const_nhds.sub hts).norm
  have hev : ∀ᶠ m in atTop, ‖S n s - S m s‖ ≤ ε / 2 :=
    Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hN n m hn hm s hs⟩
  have hle : ‖S n s - G s‖ ≤ ε / 2 := le_of_tendsto htn hev
  rw [dist_eq_norm, norm_sub_rev]
  linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1
