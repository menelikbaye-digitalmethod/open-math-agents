import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

/-!
# Non-vanishing of the Hasse-Weil meromorphic continuation from `LFunction 1 = 1` and finite abscissa

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2`
(`meromorphicOrderAt L 1 ≠ ⊤` for every meromorphic continuation `L` of `E.LSeries` over a
number field `K`) to:
- `H1`: Normalization `E.LFunction 1 = 1`.
- `H2`: Finite abscissa of absolute convergence `LSeries.abscissaOfAbsConv (E.LFunction) < ⊤`.

In `main`, if `meromorphicOrderAt L 1 = ⊤`, the identity principle for meromorphic functions
forces `meromorphicOrderAt L x₀ = ⊤` at every point `x₀ ∈ ℂ`, so `L` vanishes on a punctured
neighborhood of `x₀`. On the other hand, `LSeries.tendsto_atTop` together with `H1` and `H2`
implies `E.LSeries x → 1 ≠ 0` as `x → +∞`, contradicting `L = E.LSeries` on `Re s > 3/2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1

open Filter
open scoped Topology

/-- Normalization of the first coefficient `E.LFunction 1 = 1` over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.LFunction 1 = 1

/-- Finite abscissa of absolute convergence for `E.LSeries` over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) < ⊤

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E hE L hL htop
  have htend : Tendsto (fun x : ℝ ↦ E.LSeries (x : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h := LSeries.tendsto_atTop (h2 K E)
    have h1c : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by
      rw [h1 K E]
      simp
    simpa [WeierstrassCurve.LSeries, Function.comp_def, h1c] using h
  have hne_ev : ∀ᶠ x : ℝ in atTop, E.LSeries (x : ℂ) ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hne_ev
  let x₀ : ℝ := max M 2
  have htop_x₀ : meromorphicOrderAt L (x₀ : ℂ) = ⊤ := by
    by_contra hne
    exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨(x₀ : ℂ), hne⟩ 1) htop
  have hzero_ev : ∀ᶠ w in 𝓝[≠] (x₀ : ℂ), L w = 0 :=
    meromorphicOrderAt_eq_top_iff.mp htop_x₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hzero_ev
  obtain ⟨r, hr_pos, hr⟩ := hzero_ev
  let w : ℝ := x₀ + r / 2
  have hw_ne : (w : ℂ) ≠ (x₀ : ℂ) := by
    intro heq
    have hreal : w = x₀ := Complex.ofReal_injective heq
    dsimp only [w] at hreal
    linarith
  have hw_dist : dist (w : ℂ) (x₀ : ℂ) < r := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsub : w - x₀ = r / 2 := by dsimp only [w]; ring
    rw [hsub, abs_of_pos (half_pos hr_pos)]
    linarith
  have hLw : L (w : ℂ) = 0 := hr hw_dist hw_ne
  have hw_re : (3 / 2 : ℝ) < (w : ℂ).re := by
    rw [Complex.ofReal_re]
    have hx2 : (2 : ℝ) ≤ x₀ := le_max_right M 2
    dsimp only [w]
    linarith
  have hLw_eq : L (w : ℂ) = E.LSeries (w : ℂ) := hL.2 (w : ℂ) hw_re
  have hw_ge : M ≤ w := by
    have hxM : M ≤ x₀ := le_max_left M 2
    dsimp only [w]
    linarith
  exact hM w hw_ge (hLw_eq.symm.trans hLw)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1
