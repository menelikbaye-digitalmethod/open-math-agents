import OMAStatements.S_mo_409232
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
Disproof of mo-409232: "When are nodal lines on a sphere geodesics?"

On the standard round unit sphere `S² ⊂ ℝ³`, we exhibit the explicit smooth potential and
nonzero smooth kernel function:
  `q₀(x, y, z) = (48 z² + 12 z - 8) / (5 + 4 z²)`
  `u₀(x, y, z) = (2 z - 1)(5 + 4 z²)`.

We prove:
1. `q₀, u₀ ∈ C^∞(ℝ³)` and `u₀(0, 0, 1) = 9 ≠ 0`.
2. On `S²`, `Δ_{S²} u₀ + q₀ u₀ = 0` (exact algebraic identity).
3. The nodal set `{p ∈ S² : u₀(p) = 0} = {p ∈ S² : z = 1/2}` is a latitude circle at `z = 1/2`,
   hence NOT a great circle (closed geodesic) of `S²`.
4. `L = Δ_{S²} + q₀` has Morse index equal to 1:
   - Index ≥ 1: the polynomial test function `v₀(x, y, z) = 5 + 4 z²` satisfies
     `Q_{q₀}(v₀) = -1184 π / 5 < 0`.
   - Index ≤ 1: for every `v ∈ C^∞(ℝ³)` satisfying `∫_{-π}^π v(σ(π/3, φ)) dφ = 0` (a
     codimension-1 linear constraint), decomposing `V(θ, φ) = v₀(θ) + Vt(θ, φ)` into zonal
     average and zero-mean part:
     * The zonal part `v₀` vanishes at `θ = π/3`, and Picone factorization with `U(θ) = u₀(σ(θ, 0))`
       gives `I₀ ≥ 0`.
     * The non-zonal part `Vt` vanishes at the poles `θ = 0, π` and satisfies Wirtinger's inequality
       `∫ Vt² dφ ≤ ∫ (∂_φ Vt)² dφ` (proved via Parseval `tsum_sq_fourierCoeffOn`); Picone
       factorization with `P(θ) = sin θ (1 + cos² θ)` and the positivity
       `2 - 3 z + 5 z² - 3 z³ = (1 - z)² (2 + z) + z² (5 - 4 z) > 0` on `[-1, 1]` gives
       `I_nonzonal ≥ 0`.
-/

namespace OMA.P_mo_409232

open MeasureTheory Filter Topology
open scoped ContDiff
open OMA.S_mo_409232

-- ============================================================================
-- Section 1: Explicit counterexample `(q₀, u₀)` and basic properties
-- ============================================================================

private noncomputable def qz (z : ℝ) : ℝ :=
  (48 * z ^ 2 + 12 * z - 8) / (5 + 4 * z ^ 2)

private noncomputable def uz (z : ℝ) : ℝ :=
  (2 * z - 1) * (5 + 4 * z ^ 2)

private noncomputable def q₀ (p : ℝ × ℝ × ℝ) : ℝ := qz p.2.2

private noncomputable def u₀ (p : ℝ × ℝ × ℝ) : ℝ := uz p.2.2

private lemma denom_pos (z : ℝ) : 0 < 5 + 4 * z ^ 2 := by nlinarith [sq_nonneg z]

private lemma contDiff_q₀ : ContDiff ℝ ∞ q₀ := by
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 48 * p.2.2 ^ 2 + 12 * p.2.2 - 8) :=
    ((contDiff_const.mul (hz.pow 2)).add (contDiff_const.mul hz)).sub contDiff_const
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 5 + 4 * p.2.2 ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hz.pow 2))
  exact hnum.div hden (fun p => (denom_pos p.2.2).ne')

private lemma contDiff_u₀ : ContDiff ℝ ∞ u₀ := by
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const.mul hz).sub contDiff_const).mul
    (contDiff_const.add (contDiff_const.mul (hz.pow 2)))

private lemma u₀_nonzero_on_S2 : ∃ p ∈ S2, u₀ p ≠ 0 := by
  refine ⟨(0, 0, 1), ?_, ?_⟩
  · show (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1; norm_num
  · unfold u₀ uz; norm_num

private lemma nodal_set_not_greatCircle : ¬ IsGreatCircle {p ∈ S2 | u₀ p = 0} := by
  rintro ⟨⟨n₁, n₂, n₃⟩, hne, hEq⟩
  have hmem_iff : ∀ p : ℝ × ℝ × ℝ, p ∈ S2 → (u₀ p = 0 ↔ p.2.2 = 1 / 2) := fun p _ => by
    unfold u₀ uz
    have hd : 5 + 4 * p.2.2 ^ 2 ≠ 0 := (denom_pos p.2.2).ne'
    constructor
    · intro h
      have h0 := (mul_eq_zero.mp h).resolve_right hd
      linarith
    · intro h; rw [h]; norm_num
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp1_S2 : (Real.sqrt 3 / 2, 0, 1 / 2) ∈ S2 := by
    show (Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 = 1; nlinarith
  have hp2_S2 : (-Real.sqrt 3 / 2, 0, 1 / 2) ∈ S2 := by
    show (-Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 = 1; nlinarith
  have hp3_S2 : (0, Real.sqrt 3 / 2, 1 / 2) ∈ S2 := by
    show (0 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 + (1 / 2) ^ 2 = 1; nlinarith
  have hp1 : (Real.sqrt 3 / 2, 0, 1 / 2) ∈ {p ∈ S2 | u₀ p = 0} :=
    ⟨hp1_S2, (hmem_iff _ hp1_S2).mpr rfl⟩
  have hp2 : (-Real.sqrt 3 / 2, 0, 1 / 2) ∈ {p ∈ S2 | u₀ p = 0} :=
    ⟨hp2_S2, (hmem_iff _ hp2_S2).mpr rfl⟩
  have hp3 : (0, Real.sqrt 3 / 2, 1 / 2) ∈ {p ∈ S2 | u₀ p = 0} :=
    ⟨hp3_S2, (hmem_iff _ hp3_S2).mpr rfl⟩
  rw [hEq] at hp1 hp2 hp3
  have e1 : n₁ * (Real.sqrt 3 / 2) + n₂ * 0 + n₃ * (1 / 2) = 0 := hp1.2
  have e2 : n₁ * (-Real.sqrt 3 / 2) + n₂ * 0 + n₃ * (1 / 2) = 0 := hp2.2
  have e3 : n₁ * 0 + n₂ * (Real.sqrt 3 / 2) + n₃ * (1 / 2) = 0 := hp3.2
  have hn3 : n₃ = 0 := by linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hn1 : n₁ = 0 := by nlinarith
  have hn2 : n₂ = 0 := by nlinarith
  exact hne (by simp [hn1, hn2, hn3])

-- ============================================================================
-- Section 2: Spherical Laplacian of zonal functions & PDE verification
-- ============================================================================

private lemma hasDerivAt_inv_sqrt_sum (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2))⁻¹)
      (-a / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) a := by
  set r := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt hpos.le
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2 + c ^ 2) (2 * a) a := by
    have h1 := ((hasDerivAt_pow 2 a).add_const (b ^ 2)).add_const (c ^ 2)
    simpa using h1
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) (a / r) a := by
    have h := hpoly.sqrt hpos.ne'
    have hv : 2 * a / (2 * r) = a / r := by field_simp [hr_pos.ne']
    rwa [hv] at h
  have hinv := hsq.inv hr_pos.ne'
  have hv : -(a / r) / r ^ 2 = -a / r ^ 3 := by field_simp [hr_pos.ne']
  rwa [hv] at hinv

private lemma hasDerivAt_div_sqrt_other (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t : ℝ => c / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2))
      (-a * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) a := by
  have h := (hasDerivAt_inv_sqrt_sum a b c hpos).const_mul c
  have hfn : (fun t : ℝ => c * (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2))⁻¹) =
      fun t => c / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) := by ext t; rw [div_eq_mul_inv]
  have hv : c * (-a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 3) =
      -a * c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by ring
  rwa [hfn, hv] at h

private lemma hasDerivAt_div_sqrt_self (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t : ℝ => t / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2))
      ((a ^ 2 + b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) c := by
  set r := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt hpos.le
  have hinv : HasDerivAt (fun t : ℝ => (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2))⁻¹) (-c / r ^ 3) c := by
    have h := hasDerivAt_inv_sqrt_sum c a b (by linarith)
    have hfn : (fun t : ℝ => (Real.sqrt (t ^ 2 + a ^ 2 + b ^ 2))⁻¹) =
        fun t => (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2))⁻¹ := by ext t; congr 2; ring
    have hv : -c / Real.sqrt (c ^ 2 + a ^ 2 + b ^ 2) ^ 3 = -c / r ^ 3 := by
      dsimp [r]; congr 3; ring
    rwa [hfn, hv] at h
  have hprod := (hasDerivAt_id' c).mul hinv
  have hfn : ((fun x : ℝ => x) * fun t : ℝ => (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2))⁻¹) =
      fun t => t / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) := by ext t; simp [div_eq_mul_inv]
  have hv : 1 * r⁻¹ + c * (-c / r ^ 3) = (a ^ 2 + b ^ 2) / r ^ 3 := by
    field_simp [hr_pos.ne']; linarith
  rwa [hfn, hv] at hprod

private lemma sphereLaplacian_zonal {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ z, HasDerivAt f (f' z) z)
    (hf2 : ∀ z, HasDerivAt f' (f'' z) z)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S2) :
    sphereLaplacian (fun q => f q.2.2) p =
      (1 - p.2.2 ^ 2) * f'' p.2.2 - 2 * p.2.2 * f' p.2.2 := by
  rcases p with ⟨x, y, z⟩
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hp
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) = 1 := by rw [hS, Real.sqrt_one]
  let w : ℝ × ℝ × ℝ → ℝ := radialExt (fun q => f q.2.2)
  have hw_eq : ∀ a b c : ℝ, w (a, b, c) = f (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := fun _ _ _ => rfl
  -- Compute `dx w`, `dy w`, `dz w` everywhere on `{a^2 + b^2 + c^2 > 0}`.
  have hdx_w : ∀ a b c : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      dx w (a, b, c) = f' (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) *
        (-a * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) := by
    intro a b c hpos
    unfold dx
    have h1 := (hf1 (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))).comp a (hasDerivAt_div_sqrt_other a b c hpos)
    exact h1.deriv
  have hdy_w : ∀ a b c : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      dy w (a, b, c) = f' (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) *
        (-b * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) := by
    intro a b c hpos
    unfold dy
    have hinner : HasDerivAt (fun t : ℝ => c / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2))
        (-b * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) b := by
      have h := hasDerivAt_div_sqrt_other b a c (by linarith)
      have hfn : (fun t : ℝ => c / Real.sqrt (t ^ 2 + a ^ 2 + c ^ 2)) =
          fun t => c / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) := by ext t; congr 2; ring
      have hv : -b * c / Real.sqrt (b ^ 2 + a ^ 2 + c ^ 2) ^ 3 =
          -b * c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by congr 3; ring
      rwa [hfn, hv] at h
    exact ((hf1 _).comp b hinner).deriv
  have hdz_w : ∀ a b c : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      dz w (a, b, c) = f' (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) *
        ((a ^ 2 + b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) := by
    intro a b c hpos
    unfold dz
    exact ((hf1 _).comp c (hasDerivAt_div_sqrt_self a b c hpos)).deriv
  -- Second partials at `(x, y, z)` where `x^2 + y^2 + z^2 = 1`.
  have hopen_x : {t : ℝ | 0 < t ^ 2 + y ^ 2 + z ^ 2} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (((continuous_pow 2).add continuous_const).add continuous_const)).mem_nhds
      (show 0 < x ^ 2 + y ^ 2 + z ^ 2 by linarith)
  have hopen_y : {t : ℝ | 0 < x ^ 2 + t ^ 2 + z ^ 2} ∈ 𝓝 y :=
    (isOpen_lt continuous_const ((continuous_const.add (continuous_pow 2)).add continuous_const)).mem_nhds
      (show 0 < x ^ 2 + y ^ 2 + z ^ 2 by linarith)
  have hopen_z : {t : ℝ | 0 < x ^ 2 + y ^ 2 + t ^ 2} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2))).mem_nhds
      (show 0 < x ^ 2 + y ^ 2 + z ^ 2 by linarith)
  have hinv3_x : HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ)) (-3 * x) x := by
    have h1 := hasDerivAt_inv_sqrt_sum x y z (by linarith)
    have h2 := (hasDerivAt_pow 3 (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹).comp x h1
    have hfn : ((fun u : ℝ => u ^ 3) ∘ fun t : ℝ => (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
        fun t : ℝ => (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ) := by
      ext t; simp [zpow_neg, inv_pow]
    rw [hfn] at h2
    have hv : (3 : ℕ) * ((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) ^ (3 - 1) *
        (-x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3) = -3 * x := by rw [hr1]; norm_num
    rwa [hv] at h2
  have hinv3_y : HasDerivAt (fun t : ℝ => (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ (-3 : ℤ)) (-3 * y) y := by
    have h1 := hasDerivAt_inv_sqrt_sum y x z (by linarith)
    have hfn0 : (fun t : ℝ => (Real.sqrt (t ^ 2 + x ^ 2 + z ^ 2))⁻¹) =
        fun t => (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2))⁻¹ := by ext t; congr 2; ring
    have hv0 : -y / Real.sqrt (y ^ 2 + x ^ 2 + z ^ 2) ^ 3 = -y := by
      have : y ^ 2 + x ^ 2 + z ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rw [hfn0, hv0] at h1
    have h2 := (hasDerivAt_pow 3 (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹).comp y h1
    have hfn : ((fun u : ℝ => u ^ 3) ∘ fun t : ℝ => (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2))⁻¹) =
        fun t : ℝ => (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ (-3 : ℤ) := by
      ext t; simp [zpow_neg, inv_pow]
    rw [hfn] at h2
    have hv : (3 : ℕ) * ((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) ^ (3 - 1) * -y = -3 * y := by
      rw [hr1]; norm_num
    rwa [hv] at h2
  have hinv3_z : HasDerivAt (fun t : ℝ => (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ (-3 : ℤ)) (-3 * z) z := by
    have h1 := hasDerivAt_inv_sqrt_sum z x y (by linarith)
    have hfn0 : (fun t : ℝ => (Real.sqrt (t ^ 2 + x ^ 2 + y ^ 2))⁻¹) =
        fun t => (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2))⁻¹ := by ext t; congr 2; ring
    have hv0 : -z / Real.sqrt (z ^ 2 + x ^ 2 + y ^ 2) ^ 3 = -z := by
      have : z ^ 2 + x ^ 2 + y ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rw [hfn0, hv0] at h1
    have h2 := (hasDerivAt_pow 3 (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹).comp z h1
    have hfn : ((fun u : ℝ => u ^ 3) ∘ fun t : ℝ => (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2))⁻¹) =
        fun t : ℝ => (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ (-3 : ℤ) := by
      ext t; simp [zpow_neg, inv_pow]
    rw [hfn] at h2
    have hv : (3 : ℕ) * ((Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) ^ (3 - 1) * -z = -3 * z := by
      rw [hr1]; norm_num
    rwa [hv] at h2
  have hdxx : dx (dx w) (x, y, z) = f'' z * (-x * z) ^ 2 + f' z * (-z + 3 * x ^ 2 * z) := by
    have hev : (fun t => dx w (t, y, z)) =ᶠ[𝓝 x]
        fun t => f' (z / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) *
          ((-t * z) * (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ)) := by
      filter_upwards [hopen_x] with t ht
      rw [hdx_w t y z ht, div_eq_mul_inv, zpow_neg]; norm_cast
    have ha : HasDerivAt (fun t : ℝ => f' (z / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)))
        (f'' z * (-x * z)) x := by
      have h := (hf2 (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))).comp x
        (hasDerivAt_div_sqrt_other x y z (by linarith))
      simpa [Function.comp_def, hr1] using h
    have hb : HasDerivAt (fun t : ℝ => (-t * z) * (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ))
        (-z + 3 * x ^ 2 * z) x := by
      have hlin : HasDerivAt (fun t : ℝ => -t * z) (-z) x := by
        simpa using (hasDerivAt_id x).neg.mul_const z
      have h := hlin.mul hinv3_x
      have hv : -z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ) + (-x * z) * (-3 * x) =
          -z + 3 * x ^ 2 * z := by rw [hr1]; norm_num; ring
      rwa [hv] at h
    have hprod := (ha.mul hb).congr_of_eventuallyEq hev
    have hval : f'' z * (-x * z) * (-x * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ)) +
        f' (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) * (-z + 3 * x ^ 2 * z) =
        f'' z * (-x * z) ^ 2 + f' z * (-z + 3 * x ^ 2 * z) := by
      rw [hr1]; norm_num; ring
    rw [hval] at hprod
    exact hprod.deriv
  have hdyy : dy (dy w) (x, y, z) = f'' z * (-y * z) ^ 2 + f' z * (-z + 3 * y ^ 2 * z) := by
    have hev : (fun t => dy w (x, t, z)) =ᶠ[𝓝 y]
        fun t => f' (z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) *
          ((-t * z) * (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ (-3 : ℤ)) := by
      filter_upwards [hopen_y] with t ht
      rw [hdy_w x t z ht, div_eq_mul_inv, zpow_neg]; norm_cast
    have ha : HasDerivAt (fun t : ℝ => f' (z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)))
        (f'' z * (-y * z)) y := by
      have hinner : HasDerivAt (fun t : ℝ => z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) (-y * z) y := by
        have h := hasDerivAt_div_sqrt_other y x z (by linarith)
        have hfn : (fun t : ℝ => z / Real.sqrt (t ^ 2 + x ^ 2 + z ^ 2)) =
            fun t => z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2) := by ext t; congr 2; ring
        have hv : -y * z / Real.sqrt (y ^ 2 + x ^ 2 + z ^ 2) ^ 3 = -y * z := by
          have : y ^ 2 + x ^ 2 + z ^ 2 = 1 := by linarith
          rw [this, Real.sqrt_one]; norm_num
        rwa [hfn, hv] at h
      have h := (hf2 (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))).comp y hinner
      simpa [Function.comp_def, hr1] using h
    have hb : HasDerivAt (fun t : ℝ => (-t * z) * (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ (-3 : ℤ))
        (-z + 3 * y ^ 2 * z) y := by
      have hlin : HasDerivAt (fun t : ℝ => -t * z) (-z) y := by
        simpa using (hasDerivAt_id y).neg.mul_const z
      have h := hlin.mul hinv3_y
      have hv : -z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ) + (-y * z) * (-3 * y) =
          -z + 3 * y ^ 2 * z := by rw [hr1]; norm_num; ring
      rwa [hv] at h
    have hprod := (ha.mul hb).congr_of_eventuallyEq hev
    have hval : f'' z * (-y * z) * (-y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ)) +
        f' (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) * (-z + 3 * y ^ 2 * z) =
        f'' z * (-y * z) ^ 2 + f' z * (-z + 3 * y ^ 2 * z) := by
      rw [hr1]; norm_num; ring
    rw [hval] at hprod
    exact hprod.deriv
  have hdzz : dz (dz w) (x, y, z) = f'' z * (x ^ 2 + y ^ 2) ^ 2 + f' z * (-3 * z * (x ^ 2 + y ^ 2)) := by
    have hev : (fun t => dz w (x, y, t)) =ᶠ[𝓝 z]
        fun t => f' (t / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) *
          ((x ^ 2 + y ^ 2) * (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ (-3 : ℤ)) := by
      filter_upwards [hopen_z] with t ht
      rw [hdz_w x y t ht, div_eq_mul_inv, zpow_neg]; norm_cast
    have ha : HasDerivAt (fun t : ℝ => f' (t / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)))
        (f'' z * (x ^ 2 + y ^ 2)) z := by
      have h := (hf2 (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))).comp z
        (hasDerivAt_div_sqrt_self x y z (by linarith))
      simpa [Function.comp_def, hr1] using h
    have hb : HasDerivAt (fun t : ℝ => (x ^ 2 + y ^ 2) * (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ (-3 : ℤ))
        (-3 * z * (x ^ 2 + y ^ 2)) z := by
      have h := hinv3_z.const_mul (x ^ 2 + y ^ 2)
      have hv : (x ^ 2 + y ^ 2) * (-3 * z) = -3 * z * (x ^ 2 + y ^ 2) := by ring
      rwa [hv] at h
    have hprod := (ha.mul hb).congr_of_eventuallyEq hev
    have hval : f'' z * (x ^ 2 + y ^ 2) * ((x ^ 2 + y ^ 2) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ (-3 : ℤ)) +
        f' (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) * (-3 * z * (x ^ 2 + y ^ 2)) =
        f'' z * (x ^ 2 + y ^ 2) ^ 2 + f' z * (-3 * z * (x ^ 2 + y ^ 2)) := by
      rw [hr1]; norm_num; ring
    rw [hval] at hprod
    exact hprod.deriv
  show dx (dx w) (x, y, z) + dy (dy w) (x, y, z) + dz (dz w) (x, y, z) = _
  rw [hdxx, hdyy, hdzz]
  linear_combination (f'' z * (x ^ 2 + y ^ 2 + 1)) * hS

private lemma pde_holds : ∀ p ∈ S2, sphereLaplacian u₀ p + q₀ p * u₀ p = 0 := by
  intro p hp
  have hf1 : ∀ z : ℝ, HasDerivAt uz (24 * z ^ 2 - 8 * z + 10) z := fun z => by
    have hrew : uz = fun t : ℝ => 8 * t ^ 3 - 4 * t ^ 2 + 10 * t - 5 := by
      ext t; unfold uz; ring
    rw [hrew]
    have h := ((((hasDerivAt_pow 3 z).const_mul 8).sub ((hasDerivAt_pow 2 z).const_mul 4)).add
      ((hasDerivAt_id z).const_mul 10)).sub_const 5
    have hv : 8 * ((3 : ℕ) * z ^ (3 - 1)) - 4 * ((2 : ℕ) * z ^ (2 - 1)) + 10 * 1 =
        24 * z ^ 2 - 8 * z + 10 := by norm_num; ring
    rwa [hv] at h
  have hf2 : ∀ z : ℝ, HasDerivAt (fun t : ℝ => 24 * t ^ 2 - 8 * t + 10) (48 * z - 8) z := fun z => by
    have h := (((hasDerivAt_pow 2 z).const_mul 24).sub ((hasDerivAt_id z).const_mul 8)).add_const 10
    have hv : 24 * ((2 : ℕ) * z ^ (2 - 1)) - 8 * 1 = 48 * z - 8 := by norm_num; ring
    rwa [hv] at h
  have hlap := sphereLaplacian_zonal hf1 hf2 hp
  change sphereLaplacian (fun q => uz q.2.2) p + qz p.2.2 * uz p.2.2 = 0
  rw [hlap]
  unfold qz uz
  have hd : 5 + 4 * p.2.2 ^ 2 ≠ 0 := (denom_pos p.2.2).ne'
  field_simp [hd]
  ring

-- ============================================================================
-- Section 3: Spherical gradient squared formula in spherical coordinates
-- ============================================================================

private lemma sphereParam_mem_S2 (θ φ : ℝ) : sphereParam θ φ ∈ S2 := by
  show (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (Real.cos θ) ^ 2 = 1
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ) ^ 2 * h1 + h2

private lemma hasDerivAt_prod3 {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ x : ℝ}
    (h1 : HasDerivAt f₁ d₁ x) (h2 : HasDerivAt f₂ d₂ x) (h3 : HasDerivAt f₃ d₃ x) :
    HasDerivAt (fun t => (f₁ t, f₂ t, f₃ t)) (d₁, d₂, d₃) x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (d₁, d₂, d₃) =
      (ContinuousLinearMap.toSpanSingleton ℝ d₁).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ d₂).prod
          (ContinuousLinearMap.toSpanSingleton ℝ d₃)) := by
    apply ContinuousLinearMap.ext_ring
    simp
  rw [heq]
  exact h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h3.hasFDerivAt)

private lemma dx_eq_fderiv {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (p : ℝ × ℝ × ℝ) :
    dx v p = fderiv ℝ v p (1, 0, 0) := by
  have hv_at : DifferentiableAt ℝ v p := (hv.differentiable (by decide)).differentiableAt
  exact (hv_at.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_prod3 (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2.1) (hasDerivAt_const p.1 p.2.2))).deriv

private lemma dy_eq_fderiv {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (p : ℝ × ℝ × ℝ) :
    dy v p = fderiv ℝ v p (0, 1, 0) := by
  have hv_at : DifferentiableAt ℝ v p := (hv.differentiable (by decide)).differentiableAt
  exact (hv_at.hasFDerivAt.comp_hasDerivAt p.2.1
    (hasDerivAt_prod3 (hasDerivAt_const p.2.1 p.1) (hasDerivAt_id p.2.1) (hasDerivAt_const p.2.1 p.2.2))).deriv

private lemma dz_eq_fderiv {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (p : ℝ × ℝ × ℝ) :
    dz v p = fderiv ℝ v p (0, 0, 1) := by
  have hv_at : DifferentiableAt ℝ v p := (hv.differentiable (by decide)).differentiableAt
  exact (hv_at.hasFDerivAt.comp_hasDerivAt p.2.2
    (hasDerivAt_prod3 (hasDerivAt_const p.2.2 p.1) (hasDerivAt_const p.2.2 p.2.1) (hasDerivAt_id p.2.2))).deriv

private lemma hasDerivAt_radialExt_x {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S2) :
    dx (radialExt v) p =
      dx v p - (p.1 * dx v p + p.2.1 * dy v p + p.2.2 * dz v p) * p.1 := by
  rcases p with ⟨x, y, z⟩
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hp
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) = 1 := by rw [hS, Real.sqrt_one]
  have hv_at : DifferentiableAt ℝ v (x, y, z) := (hv.differentiable (by decide)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) (y ^ 2 + z ^ 2) x := by
    have h := hasDerivAt_div_sqrt_self y z x (by linarith)
    have hfn : (fun t : ℝ => t / Real.sqrt (y ^ 2 + z ^ 2 + t ^ 2)) =
        fun t => t / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2) := by ext t; congr 2; ring
    have hv' : (y ^ 2 + z ^ 2) / Real.sqrt (y ^ 2 + z ^ 2 + x ^ 2) ^ 3 = y ^ 2 + z ^ 2 := by
      have : y ^ 2 + z ^ 2 + x ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rwa [hfn, hv'] at h
  have h2 : HasDerivAt (fun t : ℝ => y / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) (-x * y) x := by
    have h := hasDerivAt_div_sqrt_other x z y (by linarith)
    have hfn : (fun t : ℝ => y / Real.sqrt (t ^ 2 + z ^ 2 + y ^ 2)) =
        fun t => y / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2) := by ext t; congr 2; ring
    have hv' : -x * y / Real.sqrt (x ^ 2 + z ^ 2 + y ^ 2) ^ 3 = -x * y := by
      have : x ^ 2 + z ^ 2 + y ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rwa [hfn, hv'] at h
  have h3 : HasDerivAt (fun t : ℝ => z / Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) (-x * z) x := by
    have h := hasDerivAt_div_sqrt_other x y z (by linarith)
    have hv' : -x * z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 = -x * z := by rw [hr1]; norm_num
    rwa [hv'] at h
  have hγ := hasDerivAt_prod3 h1 h2 h3
  have hpt : (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2), y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2),
      z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) = (x, y, z) := by simp [hr1]
  have hcomp := (hpt ▸ hv_at.hasFDerivAt).comp_hasDerivAt x hγ
  rw [hpt] at hcomp
  have hvec : ((y ^ 2 + z ^ 2, -x * y, -x * z) : ℝ × ℝ × ℝ) =
      (y ^ 2 + z ^ 2) • (1, 0, 0) + (-x * y) • (0, 1, 0) + (-x * z) • (0, 0, 1) := by
    ext <;> simp
  have hval : fderiv ℝ v (x, y, z) (y ^ 2 + z ^ 2, -x * y, -x * z) =
      dx v (x, y, z) - (x * dx v (x, y, z) + y * dy v (x, y, z) + z * dz v (x, y, z)) * x := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      ← dx_eq_fderiv hv, ← dy_eq_fderiv hv, ← dz_eq_fderiv hv]
    simp only [smul_eq_mul]
    linear_combination dx v (x, y, z) * hS
  rw [hval] at hcomp
  exact hcomp.deriv

private lemma hasDerivAt_radialExt_y {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S2) :
    dy (radialExt v) p =
      dy v p - (p.1 * dx v p + p.2.1 * dy v p + p.2.2 * dz v p) * p.2.1 := by
  rcases p with ⟨x, y, z⟩
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hp
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) = 1 := by rw [hS, Real.sqrt_one]
  have hv_at : DifferentiableAt ℝ v (x, y, z) := (hv.differentiable (by decide)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => x / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) (-x * y) y := by
    have h := hasDerivAt_div_sqrt_other y z x (by linarith)
    have hfn : (fun t : ℝ => x / Real.sqrt (t ^ 2 + z ^ 2 + x ^ 2)) =
        fun t => x / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2) := by ext t; congr 2; ring
    have hv' : -y * x / Real.sqrt (y ^ 2 + z ^ 2 + x ^ 2) ^ 3 = -x * y := by
      have : y ^ 2 + z ^ 2 + x ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num; ring
    rwa [hfn, hv'] at h
  have h2 : HasDerivAt (fun t : ℝ => t / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) (x ^ 2 + z ^ 2) y := by
    have h := hasDerivAt_div_sqrt_self x z y (by linarith)
    have hfn : (fun t : ℝ => t / Real.sqrt (x ^ 2 + z ^ 2 + t ^ 2)) =
        fun t => t / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2) := by ext t; congr 2; ring
    have hv' : (x ^ 2 + z ^ 2) / Real.sqrt (x ^ 2 + z ^ 2 + y ^ 2) ^ 3 = x ^ 2 + z ^ 2 := by
      have : x ^ 2 + z ^ 2 + y ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rwa [hfn, hv'] at h
  have h3 : HasDerivAt (fun t : ℝ => z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) (-y * z) y := by
    have h := hasDerivAt_div_sqrt_other y x z (by linarith)
    have hfn : (fun t : ℝ => z / Real.sqrt (t ^ 2 + x ^ 2 + z ^ 2)) =
        fun t => z / Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2) := by ext t; congr 2; ring
    have hv' : -y * z / Real.sqrt (y ^ 2 + x ^ 2 + z ^ 2) ^ 3 = -y * z := by
      have : y ^ 2 + x ^ 2 + z ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num
    rwa [hfn, hv'] at h
  have hγ := hasDerivAt_prod3 h1 h2 h3
  have hpt : (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2), y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2),
      z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) = (x, y, z) := by simp [hr1]
  have hcomp := (hpt ▸ hv_at.hasFDerivAt).comp_hasDerivAt y hγ
  rw [hpt] at hcomp
  have hvec : ((-x * y, x ^ 2 + z ^ 2, -y * z) : ℝ × ℝ × ℝ) =
      (-x * y) • (1, 0, 0) + (x ^ 2 + z ^ 2) • (0, 1, 0) + (-y * z) • (0, 0, 1) := by
    ext <;> simp
  have hval : fderiv ℝ v (x, y, z) (-x * y, x ^ 2 + z ^ 2, -y * z) =
      dy v (x, y, z) - (x * dx v (x, y, z) + y * dy v (x, y, z) + z * dz v (x, y, z)) * y := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      ← dx_eq_fderiv hv, ← dy_eq_fderiv hv, ← dz_eq_fderiv hv]
    simp only [smul_eq_mul]
    linear_combination dy v (x, y, z) * hS
  rw [hval] at hcomp
  exact hcomp.deriv

private lemma hasDerivAt_radialExt_z {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S2) :
    dz (radialExt v) p =
      dz v p - (p.1 * dx v p + p.2.1 * dy v p + p.2.2 * dz v p) * p.2.2 := by
  rcases p with ⟨x, y, z⟩
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hp
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) = 1 := by rw [hS, Real.sqrt_one]
  have hv_at : DifferentiableAt ℝ v (x, y, z) := (hv.differentiable (by decide)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => x / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) (-x * z) z := by
    have h := hasDerivAt_div_sqrt_other z y x (by linarith)
    have hfn : (fun t : ℝ => x / Real.sqrt (t ^ 2 + y ^ 2 + x ^ 2)) =
        fun t => x / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2) := by ext t; congr 2; ring
    have hv' : -z * x / Real.sqrt (z ^ 2 + y ^ 2 + x ^ 2) ^ 3 = -x * z := by
      have : z ^ 2 + y ^ 2 + x ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num; ring
    rwa [hfn, hv'] at h
  have h2 : HasDerivAt (fun t : ℝ => y / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) (-y * z) z := by
    have h := hasDerivAt_div_sqrt_other z x y (by linarith)
    have hfn : (fun t : ℝ => y / Real.sqrt (t ^ 2 + x ^ 2 + y ^ 2)) =
        fun t => y / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2) := by ext t; congr 2; ring
    have hv' : -z * y / Real.sqrt (z ^ 2 + x ^ 2 + y ^ 2) ^ 3 = -y * z := by
      have : z ^ 2 + x ^ 2 + y ^ 2 = 1 := by linarith
      rw [this, Real.sqrt_one]; norm_num; ring
    rwa [hfn, hv'] at h
  have h3 : HasDerivAt (fun t : ℝ => t / Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) (x ^ 2 + y ^ 2) z := by
    have h := hasDerivAt_div_sqrt_self x y z (by linarith)
    have hv' : (x ^ 2 + y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 = x ^ 2 + y ^ 2 := by
      rw [hr1]; norm_num
    rwa [hv'] at h
  have hγ := hasDerivAt_prod3 h1 h2 h3
  have hpt : (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2), y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2),
      z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) = (x, y, z) := by simp [hr1]
  have hcomp := (hpt ▸ hv_at.hasFDerivAt).comp_hasDerivAt z hγ
  rw [hpt] at hcomp
  have hvec : ((-x * z, -y * z, x ^ 2 + y ^ 2) : ℝ × ℝ × ℝ) =
      (-x * z) • (1, 0, 0) + (-y * z) • (0, 1, 0) + (x ^ 2 + y ^ 2) • (0, 0, 1) := by
    ext <;> simp
  have hval : fderiv ℝ v (x, y, z) (-x * z, -y * z, x ^ 2 + y ^ 2) =
      dz v (x, y, z) - (x * dx v (x, y, z) + y * dy v (x, y, z) + z * dz v (x, y, z)) * z := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      ← dx_eq_fderiv hv, ← dy_eq_fderiv hv, ← dz_eq_fderiv hv]
    simp only [smul_eq_mul]
    linear_combination dz v (x, y, z) * hS
  rw [hval] at hcomp
  exact hcomp.deriv

private lemma sphereGradSq_sphereParam {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    sphereGradSq v (sphereParam θ φ) =
      (Real.cos θ * Real.cos φ * dx v (sphereParam θ φ) +
       Real.cos θ * Real.sin φ * dy v (sphereParam θ φ) -
       Real.sin θ * dz v (sphereParam θ φ)) ^ 2 +
      (-Real.sin φ * dx v (sphereParam θ φ) + Real.cos φ * dy v (sphereParam θ φ)) ^ 2 := by
  have hp := sphereParam_mem_S2 θ φ
  unfold sphereGradSq
  dsimp only
  rw [hasDerivAt_radialExt_x hv hp, hasDerivAt_radialExt_y hv hp, hasDerivAt_radialExt_z hv hp]
  dsimp [sphereParam]
  set gx := dx v (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)
  set gy := dy v (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)
  set gz := dz v (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)
  have hs1 := Real.sin_sq_add_cos_sq θ
  have hs2 := Real.sin_sq_add_cos_sq φ
  have hS : (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2 = 1 := by
    linear_combination Real.sin θ ^ 2 * hs2 + hs1
  have hLHS : (gx - (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) *
        (Real.sin θ * Real.cos φ)) ^ 2 +
      (gy - (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) *
        (Real.sin θ * Real.sin φ)) ^ 2 +
      (gz - (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) *
        Real.cos θ) ^ 2 =
      gx ^ 2 + gy ^ 2 + gz ^ 2 -
        (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) ^ 2 := by
    linear_combination (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) ^ 2 * hS
  have hRHS : (Real.cos θ * Real.cos φ * gx + Real.cos θ * Real.sin φ * gy - Real.sin θ * gz) ^ 2 +
      (-Real.sin φ * gx + Real.cos φ * gy) ^ 2 =
      gx ^ 2 + gy ^ 2 + gz ^ 2 -
        (Real.sin θ * Real.cos φ * gx + Real.sin θ * Real.sin φ * gy + Real.cos θ * gz) ^ 2 := by
    linear_combination (gx ^ 2 + gy ^ 2) * hs2 + (gx * Real.cos φ + gy * Real.sin φ) ^ 2 * hs1 + gz ^ 2 * hs1
  linarith

private lemma hasDerivAt_sphereParam_θ {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => v (sphereParam t φ))
      (Real.cos θ * Real.cos φ * dx v (sphereParam θ φ) +
       Real.cos θ * Real.sin φ * dy v (sphereParam θ φ) -
       Real.sin θ * dz v (sphereParam θ φ)) θ := by
  have hv_at : DifferentiableAt ℝ v (sphereParam θ φ) := (hv.differentiable (by decide)).differentiableAt
  have hγ : HasDerivAt (fun t : ℝ => sphereParam t φ)
      (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) θ :=
    hasDerivAt_prod3 ((Real.hasDerivAt_sin θ).mul_const (Real.cos φ))
      ((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)) (Real.hasDerivAt_cos θ)
  have hcomp := hv_at.hasFDerivAt.comp_hasDerivAt θ hγ
  have hvec : ((Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) : ℝ × ℝ × ℝ) =
      (Real.cos θ * Real.cos φ) • (1, 0, 0) + (Real.cos θ * Real.sin φ) • (0, 1, 0) +
      (-Real.sin θ) • (0, 0, 1) := by ext <;> simp
  have hval : fderiv ℝ v (sphereParam θ φ) (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) =
      Real.cos θ * Real.cos φ * dx v (sphereParam θ φ) +
      Real.cos θ * Real.sin φ * dy v (sphereParam θ φ) -
      Real.sin θ * dz v (sphereParam θ φ) := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      ← dx_eq_fderiv hv, ← dy_eq_fderiv hv, ← dz_eq_fderiv hv]
    simp only [smul_eq_mul]; ring
  rwa [hval] at hcomp

private lemma hasDerivAt_sphereParam_φ {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (θ φ : ℝ) :
    HasDerivAt (fun ψ : ℝ => v (sphereParam θ ψ))
      (Real.sin θ * (-Real.sin φ * dx v (sphereParam θ φ) + Real.cos φ * dy v (sphereParam θ φ))) φ := by
  have hv_at : DifferentiableAt ℝ v (sphereParam θ φ) := (hv.differentiable (by decide)).differentiableAt
  have h1 : HasDerivAt (fun ψ : ℝ => Real.sin θ * Real.cos ψ) (-(Real.sin θ * Real.sin φ)) φ := by
    have h := (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    have hv' : Real.sin θ * -Real.sin φ = -(Real.sin θ * Real.sin φ) := by ring
    rwa [hv'] at h
  have hγ : HasDerivAt (fun ψ : ℝ => sphereParam θ ψ)
      (-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0) φ :=
    hasDerivAt_prod3 h1 ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)) (hasDerivAt_const φ (Real.cos θ))
  have hcomp := hv_at.hasFDerivAt.comp_hasDerivAt φ hγ
  have hvec : ((-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0) : ℝ × ℝ × ℝ) =
      (-(Real.sin θ * Real.sin φ)) • (1, 0, 0) + (Real.sin θ * Real.cos φ) • (0, 1, 0) +
      (0 : ℝ) • (0, 0, 1) := by ext <;> simp
  have hval : fderiv ℝ v (sphereParam θ φ) (-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0) =
      Real.sin θ * (-Real.sin φ * dx v (sphereParam θ φ) + Real.cos φ * dy v (sphereParam θ φ)) := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      ← dx_eq_fderiv hv, ← dy_eq_fderiv hv, ← dz_eq_fderiv hv]
    simp only [smul_eq_mul]; ring
  rwa [hval] at hcomp

-- ============================================================================
-- Section 4: Index ≥ 1 via polynomial test function `v₀(x, y, z) = 5 + 4 z²`
-- ============================================================================

private lemma index_ge_one : ∃ v₀ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ v₀ ∧ indexForm q₀ v₀ < 0 := by
  let v₀ : ℝ × ℝ × ℝ → ℝ := fun p => 5 + 4 * p.2.2 ^ 2
  have hv₀_cd : ContDiff ℝ ∞ v₀ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2))
  refine ⟨v₀, hv₀_cd, ?_⟩
  unfold indexForm sphereIntegral
  have hdx0 : ∀ p : ℝ × ℝ × ℝ, dx v₀ p = 0 := fun p => by unfold dx v₀; simp
  have hdy0 : ∀ p : ℝ × ℝ × ℝ, dy v₀ p = 0 := fun p => by unfold dy v₀; simp
  have hdz0 : ∀ p : ℝ × ℝ × ℝ, dz v₀ p = 8 * p.2.2 := fun p => by
    unfold dz v₀
    have h := ((hasDerivAt_pow 2 p.2.2).const_mul 4).const_add 5
    have hv : 4 * ((2 : ℕ) * p.2.2 ^ (2 - 1)) = 8 * p.2.2 := by norm_num; ring
    rw [hv] at h; exact h.deriv
  have hinner : ∀ θ φ : ℝ,
      sphereGradSq v₀ (sphereParam θ φ) - q₀ (sphereParam θ φ) * (v₀ (sphereParam θ φ)) ^ 2 =
        -256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 - 144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40 := by
    intro θ φ
    rw [sphereGradSq_sphereParam hv₀_cd θ φ, hdx0, hdy0, hdz0]
    unfold q₀ qz v₀ sphereParam
    dsimp only
    have hd : 5 + 4 * Real.cos θ ^ 2 ≠ 0 := (denom_pos (Real.cos θ)).ne'
    field_simp [hd]
    ring_nf
    simp only [Real.sin_sq]
    ring
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  have hrew : (fun θ : ℝ => Real.sin θ * ((Real.pi - -Real.pi) *
      (-256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 - 144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40))) =
      fun θ : ℝ => (2 * Real.pi) * (Real.sin θ *
        (-256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 - 144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40)) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  let Q : ℝ → ℝ := fun θ =>
    (256 / 5) * Real.cos θ ^ 5 + 12 * Real.cos θ ^ 4 + 48 * Real.cos θ ^ 3 +
      30 * Real.cos θ ^ 2 - 40 * Real.cos θ
  have hQ_deriv : ∀ θ : ℝ, HasDerivAt Q
      (Real.sin θ * (-256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 -
        144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40)) θ := fun θ => by
    have hc := Real.hasDerivAt_cos θ
    have h5 := ((hasDerivAt_pow 5 (Real.cos θ)).comp θ hc).const_mul (256 / 5 : ℝ)
    have h4 := ((hasDerivAt_pow 4 (Real.cos θ)).comp θ hc).const_mul (12 : ℝ)
    have h3 := ((hasDerivAt_pow 3 (Real.cos θ)).comp θ hc).const_mul (48 : ℝ)
    have h2 := ((hasDerivAt_pow 2 (Real.cos θ)).comp θ hc).const_mul (30 : ℝ)
    have h1 := hc.const_mul (40 : ℝ)
    have htot := (((h5.add h4).add h3).add h2).sub h1
    have hv : 256 / 5 * ((5 : ℕ) * Real.cos θ ^ (5 - 1) * -Real.sin θ) +
        12 * ((4 : ℕ) * Real.cos θ ^ (4 - 1) * -Real.sin θ) +
        48 * ((3 : ℕ) * Real.cos θ ^ (3 - 1) * -Real.sin θ) +
        30 * ((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ) -
        40 * -Real.sin θ =
        Real.sin θ * (-256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 -
          144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40) := by norm_num; ring
    rwa [hv] at htot
  have hcont : Continuous (fun θ : ℝ => Real.sin θ * (-256 * Real.cos θ ^ 4 - 48 * Real.cos θ ^ 3 -
      144 * Real.cos θ ^ 2 - 60 * Real.cos θ + 40)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hQ_deriv θ) (hcont.intervalIntegrable 0 Real.pi)]
  dsimp [Q]
  rw [Real.cos_pi, Real.cos_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

-- ============================================================================
-- Section 5: Wirtinger inequality on `[-π, π]` via Parseval
-- ============================================================================

private lemma fourier_neg_pi (n : ℤ) (x : ℝ) :
    fourier (T := Real.pi - (-Real.pi)) (-n) (x : AddCircle (Real.pi - (-Real.pi))) =
      Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have h2pi : ((Real.pi - (-Real.pi) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [h2pi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma wirtinger_interval {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ φ : ℝ, HasDerivAt g (g' φ) φ)
    (hper : g (-Real.pi) = g Real.pi)
    (hmean : ∫ φ in (-Real.pi)..Real.pi, g φ = 0) :
    ∫ φ in (-Real.pi)..Real.pi, (g φ) ^ 2 ≤ ∫ φ in (-Real.pi)..Real.pi, (g' φ) ^ 2 := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let gc : ℝ → ℂ := fun φ => (g φ : ℂ)
  let g'c : ℝ → ℂ := fun φ => (g' φ : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg
  have hg'c_cont : Continuous g'c := Complex.continuous_ofReal.comp hg'
  have hL2_g : MemLp gc 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hgc_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hgc_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hL2_g' : MemLp g'c 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg'c_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hg'c_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hpg := tsum_sq_fourierCoeffOn hpi hL2_g
  have hpg' := tsum_sq_fourierCoeffOn hpi hL2_g'
  -- `c_0(g) = 0`.
  have hc0 : fourierCoeffOn hpi gc 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp_rw [fourier_neg_pi, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
    have hint : ∫ φ in (-Real.pi)..Real.pi, gc φ = ((∫ φ in (-Real.pi)..Real.pi, g φ : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hint, hmean, Complex.ofReal_zero, smul_zero]
  -- `c_n(g') = I * n * c_n(g)` by 1D FTC.
  have hcn : ∀ n : ℤ, fourierCoeffOn hpi g'c n = Complex.I * (n : ℂ) * fourierCoeffOn hpi gc n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp_rw [fourier_neg_pi, smul_eq_mul]
    have hderiv_prod : ∀ φ : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * gc x)
          (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ)) φ := by
      intro φ
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)))
          (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * (-Complex.I * (n : ℂ))) φ := by
        have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (n : ℂ) * (x : ℂ))
            (-Complex.I * (n : ℂ)) φ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (n : ℂ))
        exact hlin.cexp
      have h2 : HasDerivAt gc (g'c φ) φ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (hderiv φ))
      have hp := h1.mul h2
      have hv : Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * (-Complex.I * (n : ℂ)) * gc φ +
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ =
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ) := by ring
      rwa [hv] at hp
    have hc1 : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg'c_cont
    have hc2 : Continuous (fun φ : ℝ => Complex.I * (n : ℂ) *
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ)) :=
      continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hgc_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv_prod φ)
      ((hc1.sub hc2).intervalIntegrable (-Real.pi) Real.pi)
    have hbd_zero : Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) * gc Real.pi -
        Complex.exp (-Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) * gc (-Real.pi) = 0 := by
      have hexp_eq : Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        have harg : -Complex.I * (n : ℂ) * (Real.pi : ℂ) =
            -Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp_eq, show gc (-Real.pi) = gc Real.pi from congr_arg Complex.ofReal hper, sub_self]
    rw [hbd_zero, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    have hint_eq : ∫ φ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ =
        Complex.I * (n : ℂ) * ∫ φ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ := by
      linear_combination hftc
    rw [hint_eq, Complex.real_smul, Complex.real_smul]
    ring
  have hterm_le : ∀ n : ℤ, ‖fourierCoeffOn hpi gc n‖ ^ 2 ≤ ‖fourierCoeffOn hpi g'c n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [hcn n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
      have h1 : (1 : ℝ) ≤ (|(n : ℝ)|) ^ 2 := by
        have hge : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have hge' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hge
        nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn hpi gc n‖]
  have hsum_le : ∑' n : ℤ, ‖fourierCoeffOn hpi gc n‖ ^ 2 ≤ ∑' n : ℤ, ‖fourierCoeffOn hpi g'c n‖ ^ 2 :=
    Summable.tsum_le_tsum hterm_le
      (hasSum_sq_fourierCoeffOn hpi hL2_g).summable
      (hasSum_sq_fourierCoeffOn hpi hL2_g').summable
  rw [hpg, hpg', smul_eq_mul, smul_eq_mul] at hsum_le
  have hnorm_g : ∀ φ : ℝ, ‖gc φ‖ ^ 2 = (g φ) ^ 2 := fun φ => by
    dsimp [gc]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g' : ∀ φ : ℝ, ‖g'c φ‖ ^ 2 = (g' φ) ^ 2 := fun φ => by
    dsimp [g'c]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_g, hnorm_g'] at hsum_le
  have hpos : 0 < (Real.pi - -Real.pi)⁻¹ := inv_pos.mpr (by linarith [Real.pi_pos])
  exact le_of_mul_le_mul_left hsum_le hpos

-- ============================================================================
-- Section 6: Index ≤ 1 via zonal/non-zonal splitting + Picone factorizations
-- ============================================================================

private lemma intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_intervalIntegral_of_continuous {f : ℝ → ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) :
    Continuous (fun r : ℝ => ∫ y in c..d, f r y) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => f q.1 q.2)
      (Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlen_pos : 0 < d - c + 1 := by linarith
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (d - c + 1)) (div_pos hε hlen_pos) with
    ⟨δ, hδ, hdist⟩
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun r hr => ?_⟩
  have hr_Icc : r ∈ Set.Icc (r₀ - 1) (r₀ + 1) := by
    rw [Real.dist_eq] at hr
    have hlt : |r - r₀| < 1 := lt_of_lt_of_le hr (min_le_left _ _)
    rcases abs_lt.mp hlt with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hr0_Icc : r₀ ∈ Set.Icc (r₀ - 1) (r₀ + 1) := ⟨by linarith, by linarith⟩
  have hcr : Continuous (fun y => f r y) := hf.comp (continuous_const.prodMk continuous_id)
  have hcr0 : Continuous (fun y => f r₀ y) := hf.comp (continuous_const.prodMk continuous_id)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcr.intervalIntegrable c d) (hcr0.intervalIntegrable c d)]
  have hbd : ∀ y ∈ Set.uIoc c d, ‖f r y - f r₀ y‖ ≤ ε / (d - c + 1) := by
    intro y hy
    rw [Set.uIoc_of_le hcd] at hy
    have hq1 : (r, y) ∈ Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d := ⟨hr_Icc, ⟨hy.1.le, hy.2⟩⟩
    have hq2 : (r₀, y) ∈ Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d := ⟨hr0_Icc, ⟨hy.1.le, hy.2⟩⟩
    have hd : dist (r, y) (r₀, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hr (min_le_right _ _)
    exact le_of_lt (by simpa [Real.dist_eq] using hdist (r, y) hq1 (r₀, y) hq2 hd)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
  calc |∫ y in c..d, (f r y - f r₀ y)| ≤ ε / (d - c + 1) * (d - c) := hnorm
    _ < ε / (d - c + 1) * (d - c + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
    _ = ε := div_mul_cancel₀ ε hlen_pos.ne'

private lemma zonal_part_nonneg {w w' : ℝ → ℝ}
    (hw : Continuous w) (hw' : Continuous w')
    (hderiv : ∀ θ : ℝ, HasDerivAt w (w' θ) θ)
    (hzero : w (Real.pi / 3) = 0) :
    0 ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2) := by
  let U : ℝ → ℝ := fun θ => uz (Real.cos θ)
  let U' : ℝ → ℝ := fun θ => -Real.sin θ * (24 * Real.cos θ ^ 2 - 8 * Real.cos θ + 10)
  have hU_deriv : ∀ θ : ℝ, HasDerivAt U (U' θ) θ := fun θ => by
    have huz : HasDerivAt uz (24 * Real.cos θ ^ 2 - 8 * Real.cos θ + 10) (Real.cos θ) := by
      have hrew : uz = fun t : ℝ => 8 * t ^ 3 - 4 * t ^ 2 + 10 * t - 5 := by ext t; unfold uz; ring
      rw [hrew]
      have h := ((((hasDerivAt_pow 3 (Real.cos θ)).const_mul 8).sub
        ((hasDerivAt_pow 2 (Real.cos θ)).const_mul 4)).add
        ((hasDerivAt_id (Real.cos θ)).const_mul 10)).sub_const 5
      have hv : 8 * ((3 : ℕ) * Real.cos θ ^ (3 - 1)) - 4 * ((2 : ℕ) * Real.cos θ ^ (2 - 1)) + 10 * 1 =
          24 * Real.cos θ ^ 2 - 8 * Real.cos θ + 10 := by norm_num; ring
      rwa [hv] at h
    have h := huz.comp θ (Real.hasDerivAt_cos θ)
    have hv : (24 * Real.cos θ ^ 2 - 8 * Real.cos θ + 10) * -Real.sin θ = U' θ := by dsimp [U']; ring
    rwa [hv] at h
  -- `(sin θ * U' θ)' = -qz (cos θ) * sin θ * U θ`.
  have hsinU'_deriv : ∀ θ : ℝ, HasDerivAt (fun t => Real.sin t * U' t)
      (-qz (Real.cos θ) * Real.sin θ * U θ) θ := fun θ => by
    have hc := Real.hasDerivAt_cos θ
    have hs := Real.hasDerivAt_sin θ
    have hpoly : HasDerivAt (fun t => 24 * Real.cos t ^ 2 - 8 * Real.cos t + 10)
        (-Real.sin θ * (48 * Real.cos θ - 8)) θ := by
      have h2 := ((hasDerivAt_pow 2 (Real.cos θ)).comp θ hc).const_mul 24
      have h1 := hc.const_mul 8
      have h := (h2.sub h1).add_const 10
      have hv : 24 * ((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ) - 8 * -Real.sin θ =
          -Real.sin θ * (48 * Real.cos θ - 8) := by norm_num; ring
      rwa [hv] at h
    have hrew : (fun t => Real.sin t * U' t) =
        fun t => -(Real.sin t ^ 2) * (24 * Real.cos t ^ 2 - 8 * Real.cos t + 10) := by
      ext t; dsimp [U']; ring
    rw [hrew]
    have hsin2 : HasDerivAt (fun t => -(Real.sin t ^ 2)) (-2 * Real.sin θ * Real.cos θ) θ := by
      have h := ((hasDerivAt_pow 2 (Real.sin θ)).comp θ hs).neg
      have hv : -((2 : ℕ) * Real.sin θ ^ (2 - 1) * Real.cos θ) = -2 * Real.sin θ * Real.cos θ := by
        norm_num
      rwa [hv] at h
    have hprod := hsin2.mul hpoly
    have hd : 5 + 4 * Real.cos θ ^ 2 ≠ 0 := (denom_pos (Real.cos θ)).ne'
    have hv : -2 * Real.sin θ * Real.cos θ * (24 * Real.cos θ ^ 2 - 8 * Real.cos θ + 10) +
        -(Real.sin θ ^ 2) * (-Real.sin θ * (48 * Real.cos θ - 8)) =
        -qz (Real.cos θ) * Real.sin θ * U θ := by
      unfold U qz uz
      field_simp [hd]
      have hsin3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
        rw [show Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 by ring, Real.sin_sq]
      ring_nf
      rw [hsin3]
      ring
    rwa [hv] at hprod
  -- Nonvanishing of `U` on `[0, π] \ {π/3}`.
  have hU_ne : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, θ ≠ Real.pi / 3 → U θ ≠ 0 := by
    intro θ hθ hne
    unfold U uz
    have hd : 5 + 4 * Real.cos θ ^ 2 ≠ 0 := (denom_pos (Real.cos θ)).ne'
    refine mul_ne_zero (fun h0 => hne ?_) hd
    have hcos : Real.cos θ = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
    exact Real.injOn_cos hθ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
  -- Picone lower bound on any interval `[a, b] ⊆ [0, π]` avoiding `π / 3`.
  let B : ℝ → ℝ := fun θ => Real.sin θ * (U' θ / U θ) * (w θ) ^ 2
  have hpicone : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      (∀ θ ∈ Set.Icc a b, θ ≠ Real.pi / 3) →
      B b - B a ≤ ∫ θ in a..b, Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2) := by
    intro a b ha hab hb havoid
    have hB_deriv : ∀ θ ∈ Set.Icc a b,
        HasDerivAt B (Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2) -
          Real.sin θ * (w' θ - (U' θ / U θ) * w θ) ^ 2) θ := by
      intro θ hθ
      have hU0 : U θ ≠ 0 := hU_ne θ ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩ (havoid θ hθ)
      have hq_d : HasDerivAt (fun t => Real.sin t * U' t / U t)
          ((-qz (Real.cos θ) * Real.sin θ * U θ * U θ - Real.sin θ * U' θ * U' θ) / (U θ) ^ 2) θ :=
        (hsinU'_deriv θ).div (hU_deriv θ) hU0
      have hw2_d : HasDerivAt (fun t => (w t) ^ 2) (2 * w θ * w' θ) θ := by
        have h := (hasDerivAt_pow 2 (w θ)).comp θ (hderiv θ)
        have hv : (2 : ℕ) * w θ ^ (2 - 1) * w' θ = 2 * w θ * w' θ := by norm_num
        rwa [hv] at h
      have hrew : B = fun t => (Real.sin t * U' t / U t) * (w t) ^ 2 := by ext t; dsimp [B]; ring
      rw [hrew]
      have hprod := hq_d.mul hw2_d
      have hv : (-qz (Real.cos θ) * Real.sin θ * U θ * U θ - Real.sin θ * U' θ * U' θ) / U θ ^ 2 * w θ ^ 2 +
          Real.sin θ * U' θ / U θ * (2 * w θ * w' θ) =
          Real.sin θ * (w' θ ^ 2 - qz (Real.cos θ) * w θ ^ 2) -
            Real.sin θ * (w' θ - U' θ / U θ * w θ) ^ 2 := by
        field_simp [hU0]; ring
      rwa [hv] at hprod
    have hcont_rhs : ContinuousOn (fun θ => Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2) -
        Real.sin θ * (w' θ - (U' θ / U θ) * w θ) ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      have hq_c : Continuous (fun θ => qz (Real.cos θ)) := by
        unfold qz
        refine Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos (Real.cos θ)).ne')
      have hU_c : Continuous U := by unfold U uz; fun_prop
      have hU'_c : Continuous U' := by dsimp [U']; fun_prop
      have hdiv_c : ContinuousOn (fun θ => U' θ / U θ) (Set.Icc a b) :=
        hU'_c.continuousOn.div hU_c.continuousOn (fun θ hθ => hU_ne θ ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩ (havoid θ hθ))
      exact ((Real.continuous_sin.continuousOn.mul ((hw'.continuousOn.pow 2).sub
        (hq_c.continuousOn.mul (hw.continuousOn.pow 2)))).sub
        (Real.continuous_sin.continuousOn.mul ((hw'.continuousOn.sub (hdiv_c.mul hw.continuousOn)).pow 2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hB_deriv θ (by rwa [Set.uIcc_of_le hab] at hθ)) hcont_rhs.intervalIntegrable
    have hcont_main : Continuous (fun θ => Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2)) := by
      have hq_c : Continuous (fun θ => qz (Real.cos θ)) := by
        unfold qz
        exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos (Real.cos θ)).ne')
      exact Real.continuous_sin.mul ((hw'.pow 2).sub (hq_c.mul (hw.pow 2)))
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hab hcont_rhs.intervalIntegrable (hcont_main.intervalIntegrable a b) ?_
    intro θ hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans ha hθ.1) (le_trans hθ.2 hb)
    have hsq : 0 ≤ Real.sin θ * (w' θ - U' θ / U θ * w θ) ^ 2 := mul_nonneg hsin_nn (sq_nonneg _)
    linarith
  -- Pass to the limit `ε_n = π / (4 * (n + 2)) → 0⁺`.
  let f : ℝ → ℝ := fun θ => Real.sin θ * ((w' θ) ^ 2 - qz (Real.cos θ) * (w θ) ^ 2)
  have hf_cont : Continuous f := by
    have hq_c : Continuous (fun θ => qz (Real.cos θ)) := by
      unfold qz
      exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos (Real.cos θ)).ne')
    exact Real.continuous_sin.mul ((hw'.pow 2).sub (hq_c.mul (hw.pow 2)))
  have hB0 : B 0 = 0 := by simp [B]
  have hBpi : B Real.pi = 0 := by simp [B]
  have hB_tend : Tendsto B (𝓝[≠] (Real.pi / 3)) (𝓝 0) := by
    have hU_at : U (Real.pi / 3) = 0 := by unfold U uz; rw [Real.cos_pi_div_three]; norm_num
    have hU'_ne : U' (Real.pi / 3) ≠ 0 := by
      dsimp [U']
      rw [Real.sin_pi_div_three, Real.cos_pi_div_three]
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hsub_t : Tendsto (fun θ : ℝ => θ - Real.pi / 3) (𝓝[≠] (Real.pi / 3)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h0 : Tendsto (fun θ : ℝ => θ - Real.pi / 3) (𝓝 (Real.pi / 3)) (𝓝 (Real.pi / 3 - Real.pi / 3)) :=
          (continuous_sub_right (Real.pi / 3)).continuousAt.tendsto
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (fun θ hθ => sub_ne_zero.mpr hθ)⟩
    have hw_slope : Tendsto (fun θ => (w θ - w (Real.pi / 3)) / (θ - Real.pi / 3))
        (𝓝[≠] (Real.pi / 3)) (𝓝 (w' (Real.pi / 3))) := by
      have h := (hderiv (Real.pi / 3)).tendsto_slope_zero.comp hsub_t
      refine h.congr (fun θ => ?_)
      simp [div_eq_inv_mul]
    have hU_slope : Tendsto (fun θ => (U θ - U (Real.pi / 3)) / (θ - Real.pi / 3))
        (𝓝[≠] (Real.pi / 3)) (𝓝 (U' (Real.pi / 3))) := by
      have h := (hU_deriv (Real.pi / 3)).tendsto_slope_zero.comp hsub_t
      refine h.congr (fun θ => ?_)
      simp [div_eq_inv_mul]
    have hratio : Tendsto (fun θ => w θ / U θ) (𝓝[≠] (Real.pi / 3)) (𝓝 (w' (Real.pi / 3) / U' (Real.pi / 3))) := by
      have hdiv := hw_slope.div hU_slope hU'_ne
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hsub : θ - Real.pi / 3 ≠ 0 := sub_ne_zero.mpr hθ
      rw [Pi.div_apply, hzero, hU_at, sub_zero, sub_zero, div_div_div_cancel_right₀ hsub]
    have hB_rew : B = fun θ => Real.sin θ * U' θ * (w θ / U θ) * w θ := by ext θ; dsimp [B]; ring
    rw [hB_rew]
    have hsin_t : Tendsto Real.sin (𝓝[≠] (Real.pi / 3)) (𝓝 (Real.sin (Real.pi / 3))) :=
      Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hU'_t : Tendsto U' (𝓝[≠] (Real.pi / 3)) (𝓝 (U' (Real.pi / 3))) :=
      (by dsimp [U']; fun_prop : Continuous U').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hw_t : Tendsto w (𝓝[≠] (Real.pi / 3)) (𝓝 0) := by
      rw [← hzero]; exact hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((hsin_t.mul hU'_t).mul hratio).mul hw_t
  let ε : ℕ → ℝ := fun n => Real.pi / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => div_pos Real.pi_pos (by positivity)
  have hε_lt : ∀ n : ℕ, ε n < Real.pi / 4 := fun n => by
    dsimp [ε]
    have hn : (4 : ℝ) < 4 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hn
  have hbound : ∀ n : ℕ,
      B (Real.pi / 3 - ε n) - B (Real.pi / 3 + ε n) +
        (∫ θ in (Real.pi / 3 - ε n)..(Real.pi / 3 + ε n), f θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    intro n
    have h1 := hpicone 0 (Real.pi / 3 - ε n) le_rfl (by linarith [hε_lt n, Real.pi_pos])
      (by linarith [hε_pos n, Real.pi_pos]) (fun θ hθ hEq => by linarith [hθ.2, hε_pos n])
    have h2 := hpicone (Real.pi / 3 + ε n) Real.pi (by linarith [hε_pos n, Real.pi_pos])
      (by linarith [hε_lt n, Real.pi_pos]) le_rfl (fun θ hθ hEq => by linarith [hθ.1, hε_pos n])
    rw [hB0, sub_zero] at h1
    rw [hBpi, zero_sub] at h2
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 (Real.pi / 3 - ε n))
      (hf_cont.intervalIntegrable (Real.pi / 3 - ε n) (Real.pi / 3 + ε n))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 (Real.pi / 3 + ε n))
      (hf_cont.intervalIntegrable (Real.pi / 3 + ε n) Real.pi)
    linarith
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hl_tend : Tendsto (fun n => Real.pi / 3 - ε n) atTop (𝓝[≠] (Real.pi / 3)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hε_tend,
      Eventually.of_forall (fun n h => by simp only [Set.mem_singleton_iff] at h; linarith [hε_pos n])⟩
  have hr_tend : Tendsto (fun n => Real.pi / 3 + ε n) atTop (𝓝[≠] (Real.pi / 3)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hε_tend,
      Eventually.of_forall (fun n h => by simp only [Set.mem_singleton_iff] at h; linarith [hε_pos n])⟩
  have hprim_cont : Continuous (fun x : ℝ => ∫ θ in (0 : ℝ)..x, f θ) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).continuousAt
  have hmid_tend : Tendsto (fun n => ∫ θ in (Real.pi / 3 - ε n)..(Real.pi / 3 + ε n), f θ) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, (∫ θ in (Real.pi / 3 - ε n)..(Real.pi / 3 + ε n), f θ) =
        (∫ θ in (0 : ℝ)..(Real.pi / 3 + ε n), f θ) - ∫ θ in (0 : ℝ)..(Real.pi / 3 - ε n), f θ := fun n => by
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable 0 (Real.pi / 3 - ε n))
        (hf_cont.intervalIntegrable (Real.pi / 3 - ε n) (Real.pi / 3 + ε n))
      linarith
    simp_rw [hrew]
    have h1 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(Real.pi / 3 + ε n), f θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 3), f θ)) :=
      hprim_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hε_tend)
    have h2 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(Real.pi / 3 - ε n), f θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 3), f θ)) :=
      hprim_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hε_tend)
    simpa using h1.sub h2
  have hLHS_tend : Tendsto (fun n => B (Real.pi / 3 - ε n) - B (Real.pi / 3 + ε n) +
      ∫ θ in (Real.pi / 3 - ε n)..(Real.pi / 3 + ε n), f θ) atTop (𝓝 0) := by
    simpa using ((hB_tend.comp hl_tend).sub (hB_tend.comp hr_tend)).add hmid_tend
  exact le_of_tendsto hLHS_tend (Eventually.of_forall hbound)

private lemma poly_R_nonneg (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    0 ≤ 2 - 3 * z + 5 * z ^ 2 - 3 * z ^ 3 := by
  have hid : 2 - 3 * z + 5 * z ^ 2 - 3 * z ^ 3 = (1 - z) ^ 2 * (2 + z) + z ^ 2 * (5 - 4 * z) := by
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (sq_nonneg _) (by linarith))

private lemma nonzonal_picone_1d {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    ((Real.cos b * (3 * Real.cos b ^ 2 - 1)) / (1 + Real.cos b ^ 2)) * (g b) ^ 2 -
    ((Real.cos a * (3 * Real.cos a ^ 2 - 1)) / (1 + Real.cos a ^ 2)) * (g a) ^ 2 ≤
      ∫ θ in a..b, (Real.sin θ * (g' θ) ^ 2 + (g θ) ^ 2 / Real.sin θ -
        qz (Real.cos θ) * Real.sin θ * (g θ) ^ 2) := by
  let P : ℝ → ℝ := fun θ => Real.sin θ * (1 + Real.cos θ ^ 2)
  let P' : ℝ → ℝ := fun θ => Real.cos θ * (3 * Real.cos θ ^ 2 - 1)
  let B : ℝ → ℝ := fun θ => ((Real.cos θ * (3 * Real.cos θ ^ 2 - 1)) / (1 + Real.cos θ ^ 2)) * (g θ) ^ 2
  have hsin_pos : ∀ θ ∈ Set.Icc a b, 0 < Real.sin θ := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hθ.1) (lt_of_le_of_lt hθ.2 hb)
  have hP_pos : ∀ θ ∈ Set.Icc a b, 0 < P θ := fun θ hθ =>
    mul_pos (hsin_pos θ hθ) (by positivity)
  have hP_deriv : ∀ θ : ℝ, HasDerivAt P (P' θ) θ := fun θ => by
    have h1 := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun t => 1 + Real.cos t ^ 2) (-2 * Real.cos θ * Real.sin θ) θ := by
      have h := ((hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).const_add 1
      have hv : (2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ = -2 * Real.cos θ * Real.sin θ := by
        norm_num
      rwa [hv] at h
    have hprod := h1.mul h2
    have hsc := Real.sin_sq_add_cos_sq θ
    have hv : Real.cos θ * (1 + Real.cos θ ^ 2) + Real.sin θ * (-2 * Real.cos θ * Real.sin θ) = P' θ := by
      dsimp [P']; linear_combination -(2 * Real.cos θ) * hsc
    rwa [hv] at hprod
  have hB_deriv : ∀ θ ∈ Set.Icc a b,
      HasDerivAt B
        (Real.sin θ * (g' θ) ^ 2 + (g θ) ^ 2 / Real.sin θ - qz (Real.cos θ) * Real.sin θ * (g θ) ^ 2 -
          Real.sin θ * (g' θ - (P' θ / P θ) * g θ) ^ 2 -
          Real.sin θ * (4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
            ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2))) * (g θ) ^ 2) θ := by
    intro θ hθ
    have hs_ne : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    have h1c_ne : 1 + Real.cos θ ^ 2 ≠ 0 := by positivity
    have hd_ne : 5 + 4 * Real.cos θ ^ 2 ≠ 0 := (denom_pos (Real.cos θ)).ne'
    have hP_ne : P θ ≠ 0 := (hP_pos θ hθ).ne'
    have hnum_d : HasDerivAt (fun t => Real.cos t * (3 * Real.cos t ^ 2 - 1))
        (-Real.sin θ * (9 * Real.cos θ ^ 2 - 1)) θ := by
      have hc := Real.hasDerivAt_cos θ
      have h3 : HasDerivAt (fun t => 3 * Real.cos t ^ 2 - 1) (-6 * Real.cos θ * Real.sin θ) θ := by
        have h := (((hasDerivAt_pow 2 (Real.cos θ)).comp θ hc).const_mul 3).sub_const 1
        have hfn : (fun t => 3 * ((fun x : ℝ => x ^ 2) ∘ Real.cos) t - 1) =
            fun t => 3 * Real.cos t ^ 2 - 1 := rfl
        have hv : 3 * ((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ) = -6 * Real.cos θ * Real.sin θ := by
          norm_num; ring
        rwa [hfn, hv] at h
      have h := hc.mul h3
      have hv : -Real.sin θ * (3 * Real.cos θ ^ 2 - 1) + Real.cos θ * (-6 * Real.cos θ * Real.sin θ) =
          -Real.sin θ * (9 * Real.cos θ ^ 2 - 1) := by ring
      rwa [hv] at h
    have hden_d : HasDerivAt (fun t => 1 + Real.cos t ^ 2) (-2 * Real.cos θ * Real.sin θ) θ := by
      have h := ((hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).const_add 1
      have hv : (2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ = -2 * Real.cos θ * Real.sin θ := by
        norm_num
      rwa [hv] at h
    have hq_d := hnum_d.div hden_d h1c_ne
    have hg2_d : HasDerivAt (fun t => (g t) ^ 2) (2 * g θ * g' θ) θ := by
      have h := (hasDerivAt_pow 2 (g θ)).comp θ (hderiv θ)
      have hv : (2 : ℕ) * g θ ^ (2 - 1) * g' θ = 2 * g θ * g' θ := by norm_num
      rwa [hv] at h
    have hprod := hq_d.mul hg2_d
    have hv : (-Real.sin θ * (9 * Real.cos θ ^ 2 - 1) * (1 + Real.cos θ ^ 2) -
          Real.cos θ * (3 * Real.cos θ ^ 2 - 1) * (-2 * Real.cos θ * Real.sin θ)) /
          (1 + Real.cos θ ^ 2) ^ 2 * g θ ^ 2 +
        Real.cos θ * (3 * Real.cos θ ^ 2 - 1) / (1 + Real.cos θ ^ 2) * (2 * g θ * g' θ) =
        Real.sin θ * g' θ ^ 2 + g θ ^ 2 / Real.sin θ - qz (Real.cos θ) * Real.sin θ * g θ ^ 2 -
          Real.sin θ * (g' θ - P' θ / P θ * g θ) ^ 2 -
          Real.sin θ * (4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
            ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2))) * g θ ^ 2 := by
      unfold P P' qz
      field_simp [hs_ne, h1c_ne, hd_ne]
      ring_nf
      simp only [Real.sin_sq]
      ring
    have hrew_prod : (((fun t => Real.cos t * (3 * Real.cos t ^ 2 - 1)) / fun t => 1 + Real.cos t ^ 2) *
        fun t => g t ^ 2) = B := rfl
    rw [hrew_prod] at hprod
    have hprod' : HasDerivAt B
        ((-Real.sin θ * (9 * Real.cos θ ^ 2 - 1) * (1 + Real.cos θ ^ 2) -
            Real.cos θ * (3 * Real.cos θ ^ 2 - 1) * (-2 * Real.cos θ * Real.sin θ)) /
          (1 + Real.cos θ ^ 2) ^ 2 * g θ ^ 2 +
        Real.cos θ * (3 * Real.cos θ ^ 2 - 1) / (1 + Real.cos θ ^ 2) * (2 * g θ * g' θ)) θ := hprod
    rwa [hv] at hprod'
  have hcont_sub : ContinuousOn (fun θ =>
      Real.sin θ * (g' θ) ^ 2 + (g θ) ^ 2 / Real.sin θ - qz (Real.cos θ) * Real.sin θ * (g θ) ^ 2 -
        Real.sin θ * (g' θ - (P' θ / P θ) * g θ) ^ 2 -
        Real.sin θ * (4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
          ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2))) * (g θ) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hq_c : Continuous (fun θ => qz (Real.cos θ)) := by
      unfold qz; exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos _).ne')
    have hinv_s : ContinuousOn (fun θ => (g θ) ^ 2 / Real.sin θ) (Set.Icc a b) :=
      (hg.continuousOn.pow 2).div Real.continuous_sin.continuousOn (fun θ hθ => (hsin_pos θ hθ).ne')
    have hP_c : Continuous P := by dsimp [P]; fun_prop
    have hP'_c : Continuous P' := by dsimp [P']; fun_prop
    have hP_div : ContinuousOn (fun θ => P' θ / P θ) (Set.Icc a b) :=
      hP'_c.continuousOn.div hP_c.continuousOn (fun θ hθ => (hP_pos θ hθ).ne')
    have hR_c : Continuous (fun θ => 4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
        ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2))) :=
      Continuous.div (by fun_prop) (by fun_prop)
        (fun θ => mul_ne_zero (by positivity) (denom_pos _).ne')
    exact ((((Real.continuous_sin.continuousOn.mul (hg'.continuousOn.pow 2)).add hinv_s).sub
      ((hq_c.continuousOn.mul Real.continuous_sin.continuousOn).mul (hg.continuousOn.pow 2))).sub
      (Real.continuous_sin.continuousOn.mul ((hg'.continuousOn.sub (hP_div.mul hg.continuousOn)).pow 2))).sub
      ((Real.continuous_sin.continuousOn.mul hR_c.continuousOn).mul (hg.continuousOn.pow 2))
  have hcont_main : ContinuousOn (fun θ =>
      Real.sin θ * (g' θ) ^ 2 + (g θ) ^ 2 / Real.sin θ - qz (Real.cos θ) * Real.sin θ * (g θ) ^ 2)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hq_c : Continuous (fun θ => qz (Real.cos θ)) := by
      unfold qz; exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos _).ne')
    exact ((Real.continuous_sin.continuousOn.mul (hg'.continuousOn.pow 2)).add
      ((hg.continuousOn.pow 2).div Real.continuous_sin.continuousOn (fun θ hθ => (hsin_pos θ hθ).ne'))).sub
      ((hq_c.continuousOn.mul Real.continuous_sin.continuousOn).mul (hg.continuousOn.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ => hB_deriv θ (by rwa [Set.uIcc_of_le hab] at hθ)) hcont_sub.intervalIntegrable
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hab hcont_sub.intervalIntegrable hcont_main.intervalIntegrable ?_
  intro θ hθ
  have hsin_nn : 0 ≤ Real.sin θ := (hsin_pos θ hθ).le
  have hsq1 : 0 ≤ Real.sin θ * (g' θ - P' θ / P θ * g θ) ^ 2 := mul_nonneg hsin_nn (sq_nonneg _)
  have hR_nn : 0 ≤ 4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
      ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2)) :=
    div_nonneg (mul_nonneg (by norm_num) (poly_R_nonneg _ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)))
      (mul_nonneg (by positivity) (denom_pos _).le)
  have hsq2 : 0 ≤ Real.sin θ * (4 * (2 - 3 * Real.cos θ + 5 * Real.cos θ ^ 2 - 3 * Real.cos θ ^ 3) /
      ((1 + Real.cos θ ^ 2) * (5 + 4 * Real.cos θ ^ 2))) * (g θ) ^ 2 :=
    mul_nonneg (mul_nonneg hsin_nn hR_nn) (sq_nonneg _)
  linarith

private lemma continuousOn_swap_prod {H : ℝ → ℝ → ℝ} {s t : Set ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (s ×ˢ t)) :
    ContinuousOn (fun q : ℝ × ℝ => H q.2 q.1) (t ×ˢ s) :=
  hH.comp continuous_swap.continuousOn (fun _ hq => ⟨hq.2, hq.1⟩)

private lemma continuous_slice_snd {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) (r : ℝ) :
    Continuous (fun y => f r y) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuousOn_intervalIntegral_rect {H : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (_hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun r : ℝ => ∫ y in c..d, H r y) (Set.Icc a b) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  have hlen_pos : 0 < d - c + 1 := by linarith
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (d - c + 1)) (div_pos hε hlen_pos) with
    ⟨δ, hδ, hdist⟩
  refine ⟨δ, hδ, fun r hr hrr0 => ?_⟩
  have hcr : ContinuousOn (fun y => H r y) (Set.uIcc c d) := by
    rw [Set.uIcc_of_le hcd]
    exact hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hr, hy⟩)
  have hcr0 : ContinuousOn (fun y => H r₀ y) (Set.uIcc c d) := by
    rw [Set.uIcc_of_le hcd]
    exact hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hr₀, hy⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hcr.intervalIntegrable hcr0.intervalIntegrable]
  have hbd : ∀ y ∈ Set.uIoc c d, ‖H r y - H r₀ y‖ ≤ ε / (d - c + 1) := by
    intro y hy
    rw [Set.uIoc_of_le hcd] at hy
    have hd : dist (r, y) (r₀, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr0
    exact le_of_lt (by simpa [Real.dist_eq] using hdist (r, y) ⟨hr, ⟨hy.1.le, hy.2⟩⟩ (r₀, y) ⟨hr₀, ⟨hy.1.le, hy.2⟩⟩ hd)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
  calc |∫ y in c..d, (H r y - H r₀ y)| ≤ ε / (d - c + 1) * (d - c) := hnorm
    _ < ε / (d - c + 1) * (d - c + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
    _ = ε := div_mul_cancel₀ ε hlen_pos.ne'

private lemma nonzonal_part_nonneg
    {Vt Vtθ Wφ : ℝ → ℝ → ℝ}
    (hVt_cont : Continuous (fun q : ℝ × ℝ => Vt q.1 q.2))
    (hVtθ_cont : Continuous (fun q : ℝ × ℝ => Vtθ q.1 q.2))
    (hWφ_cont : Continuous (fun q : ℝ × ℝ => Wφ q.1 q.2))
    (hderiv_θ : ∀ θ φ : ℝ, HasDerivAt (fun t => Vt t φ) (Vtθ θ φ) θ)
    (hderiv_φ : ∀ θ φ : ℝ, HasDerivAt (fun ψ => Vt θ ψ) (Real.sin θ * Wφ θ φ) φ)
    (hper : ∀ θ : ℝ, Vt θ (-Real.pi) = Vt θ Real.pi)
    (hmean : ∀ θ : ℝ, ∫ φ in (-Real.pi)..Real.pi, Vt θ φ = 0)
    (hpole0 : ∀ φ : ℝ, Vt 0 φ = 0)
    (hpolepi : ∀ φ : ℝ, Vt Real.pi φ = 0) :
    0 ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ *
      ∫ φ in (-Real.pi)..Real.pi, ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hq_cont : Continuous (fun θ => qz (Real.cos θ)) := by
    unfold qz; exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos _).ne')
  have hnz_inner_cont : Continuous (fun q : ℝ × ℝ =>
      (Vtθ q.1 q.2) ^ 2 + (Wφ q.1 q.2) ^ 2 - qz (Real.cos q.1) * (Vt q.1 q.2) ^ 2) :=
    ((hVtθ_cont.pow 2).add (hWφ_cont.pow 2)).sub ((hq_cont.comp continuous_fst).mul (hVt_cont.pow 2))
  let Fnz : ℝ → ℝ := fun θ => Real.sin θ *
    ∫ φ in (-Real.pi)..Real.pi, ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2)
  have hInz_cont : Continuous Fnz :=
    Real.continuous_sin.mul (continuous_intervalIntegral_of_continuous hpi hnz_inner_cont)
  have hwirt : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      (∫ φ in (-Real.pi)..Real.pi, (Real.sin θ * (Vtθ θ φ) ^ 2 + (Vt θ φ) ^ 2 / Real.sin θ -
        qz (Real.cos θ) * Real.sin θ * (Vt θ φ) ^ 2)) ≤ Fnz θ := by
    intro θ hθ0 hθpi
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hg_c : Continuous (fun φ => Vt θ φ) := hVt_cont.comp (continuous_const.prodMk continuous_id)
    have hg'_c : Continuous (fun φ => Real.sin θ * Wφ θ φ) :=
      continuous_const.mul (hWφ_cont.comp (continuous_const.prodMk continuous_id))
    have hw := wirtinger_interval hg_c hg'_c (hderiv_φ θ) (hper θ) (hmean θ)
    have hsq_pull : ∫ φ in (-Real.pi)..Real.pi, (Real.sin θ * Wφ θ φ) ^ 2 =
        Real.sin θ ^ 2 * ∫ φ in (-Real.pi)..Real.pi, (Wφ θ φ) ^ 2 := by
      simp_rw [mul_pow, intervalIntegral.integral_const_mul]
    rw [hsq_pull] at hw
    have hdiv_w : ∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2 / Real.sin θ ≤
        Real.sin θ * ∫ φ in (-Real.pi)..Real.pi, (Wφ θ φ) ^ 2 := by
      rw [intervalIntegral.integral_div, div_le_iff₀ hsin_pos]
      have : Real.sin θ * (∫ φ in (-Real.pi)..Real.pi, (Wφ θ φ) ^ 2) * Real.sin θ =
          Real.sin θ ^ 2 * ∫ φ in (-Real.pi)..Real.pi, (Wφ θ φ) ^ 2 := by ring
      linarith
    have hVtθ_c : Continuous (fun φ => Vtθ θ φ) := hVtθ_cont.comp (continuous_const.prodMk continuous_id)
    have hWφ_c : Continuous (fun φ => Wφ θ φ) := hWφ_cont.comp (continuous_const.prodMk continuous_id)
    have hLHS_exp : ∫ φ in (-Real.pi)..Real.pi, (Real.sin θ * (Vtθ θ φ) ^ 2 + (Vt θ φ) ^ 2 / Real.sin θ -
          qz (Real.cos θ) * Real.sin θ * (Vt θ φ) ^ 2) =
        Real.sin θ * (∫ φ in (-Real.pi)..Real.pi, (Vtθ θ φ) ^ 2) +
        (∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2 / Real.sin θ) -
        qz (Real.cos θ) * Real.sin θ * ∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2 := by
      have i1 : IntervalIntegrable (fun φ => Real.sin θ * (Vtθ θ φ) ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hVtθ_c.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun φ => (Vt θ φ) ^ 2 / Real.sin θ) volume (-Real.pi) Real.pi :=
        ((hg_c.pow 2).div_const _).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun φ => qz (Real.cos θ) * Real.sin θ * (Vt θ φ) ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hg_c.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hRHS_exp : Fnz θ = Real.sin θ * (∫ φ in (-Real.pi)..Real.pi, (Vtθ θ φ) ^ 2) +
        Real.sin θ * (∫ φ in (-Real.pi)..Real.pi, (Wφ θ φ) ^ 2) -
        qz (Real.cos θ) * Real.sin θ * ∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2 := by
      dsimp [Fnz]
      have i1 : IntervalIntegrable (fun φ => (Vtθ θ φ) ^ 2) volume (-Real.pi) Real.pi := (hVtθ_c.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun φ => (Wφ θ φ) ^ 2) volume (-Real.pi) Real.pi := (hWφ_c.pow 2).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun φ => qz (Real.cos θ) * (Vt θ φ) ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hg_c.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul]
      ring
    linarith
  let B₂ : ℝ → ℝ := fun θ =>
    ((Real.cos θ * (3 * Real.cos θ ^ 2 - 1)) / (1 + Real.cos θ ^ 2)) *
      ∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2
  have hB₂_cont : Continuous B₂ := by
    have hc1 : Continuous (fun θ => (Real.cos θ * (3 * Real.cos θ ^ 2 - 1)) / (1 + Real.cos θ ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
    exact hc1.mul (continuous_intervalIntegral_of_continuous hpi (hVt_cont.pow 2))
  have hB₂_0 : B₂ 0 = 0 := by dsimp [B₂]; simp [hpole0]
  have hB₂_pi : B₂ Real.pi = 0 := by dsimp [B₂]; simp [hpolepi]
  have hslice_lb : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
      B₂ b - B₂ a ≤ ∫ θ in a..b, Fnz θ := by
    intro a b ha hab hb
    let H : ℝ → ℝ → ℝ := fun θ φ =>
      Real.sin θ * (Vtθ θ φ) ^ 2 + (Vt θ φ) ^ 2 / Real.sin θ -
        qz (Real.cos θ) * Real.sin θ * (Vt θ φ) ^ 2
    have hH_contOn : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2)
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      have hsin_ne : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi, Real.sin q.1 ≠ 0 := fun q hq =>
        (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hq.1.1) (lt_of_le_of_lt hq.1.2 hb)).ne'
      exact (((Real.continuous_sin.comp continuous_fst).continuousOn.mul (hVtθ_cont.pow 2).continuousOn).add
        ((hVt_cont.pow 2).continuousOn.div (Real.continuous_sin.comp continuous_fst).continuousOn hsin_ne)).sub
        (((hq_cont.comp continuous_fst).continuousOn.mul (Real.continuous_sin.comp continuous_fst).continuousOn).mul
          (hVt_cont.pow 2).continuousOn)
    have hH_int_swap : (∫ θ in a..b, ∫ φ in (-Real.pi)..Real.pi, H θ φ) =
        ∫ φ in (-Real.pi)..Real.pi, ∫ θ in a..b, H θ φ := by
      simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hpi]
      have hint : Integrable (Function.uncurry H)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict]
        exact (hH_contOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint
    have hstep1 : ∫ θ in a..b, ∫ φ in (-Real.pi)..Real.pi, H θ φ ≤ ∫ θ in a..b, Fnz θ := by
      have hL_cont := continuousOn_intervalIntegral_rect hab hpi hH_contOn
      refine intervalIntegral.integral_mono_on hab
        (hL_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
        (hInz_cont.intervalIntegrable a b) ?_
      intro θ hθ
      exact hwirt θ (lt_of_lt_of_le ha hθ.1) (lt_of_le_of_lt hθ.2 hb)
    have hstep2 : B₂ b - B₂ a ≤ ∫ φ in (-Real.pi)..Real.pi, ∫ θ in a..b, H θ φ := by
      have hLHS_int : B₂ b - B₂ a = ∫ φ in (-Real.pi)..Real.pi,
          (((Real.cos b * (3 * Real.cos b ^ 2 - 1)) / (1 + Real.cos b ^ 2)) * (Vt b φ) ^ 2 -
           ((Real.cos a * (3 * Real.cos a ^ 2 - 1)) / (1 + Real.cos a ^ 2)) * (Vt a φ) ^ 2) := by
        have ib_c : Continuous (fun φ => ((Real.cos b * (3 * Real.cos b ^ 2 - 1)) / (1 + Real.cos b ^ 2)) * (Vt b φ) ^ 2) :=
          continuous_const.mul ((hVt_cont.comp (continuous_const.prodMk continuous_id)).pow 2)
        have ia_c : Continuous (fun φ => ((Real.cos a * (3 * Real.cos a ^ 2 - 1)) / (1 + Real.cos a ^ 2)) * (Vt a φ) ^ 2) :=
          continuous_const.mul ((hVt_cont.comp (continuous_const.prodMk continuous_id)).pow 2)
        rw [intervalIntegral.integral_sub (ib_c.intervalIntegrable _ _) (ia_c.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hLHS_int]
      have hH_swap_cont : ContinuousOn (fun q : ℝ × ℝ => H q.2 q.1)
          (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc a b) :=
        continuousOn_swap_prod hH_contOn
      have hRHS_cont := continuousOn_intervalIntegral_rect (H := fun φ θ => H θ φ) hpi hab hH_swap_cont
      have hLHS_cont : Continuous (fun φ =>
          ((Real.cos b * (3 * Real.cos b ^ 2 - 1)) / (1 + Real.cos b ^ 2)) * (Vt b φ) ^ 2 -
          ((Real.cos a * (3 * Real.cos a ^ 2 - 1)) / (1 + Real.cos a ^ 2)) * (Vt a φ) ^ 2) :=
        (continuous_const.mul ((continuous_slice_snd hVt_cont b).pow 2)).sub
          (continuous_const.mul ((continuous_slice_snd hVt_cont a).pow 2))
      refine intervalIntegral.integral_mono_on hpi (hLHS_cont.intervalIntegrable _ _)
        (hRHS_cont.mono (by rw [Set.uIcc_of_le hpi])).intervalIntegrable ?_
      intro φ _
      exact nonzonal_picone_1d
        (hVt_cont.comp (continuous_id.prodMk continuous_const))
        (hVtθ_cont.comp (continuous_id.prodMk continuous_const))
        (fun θ => hderiv_θ θ φ) ha hab hb
    linarith
  let ε : ℕ → ℝ := fun n => Real.pi / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => div_pos Real.pi_pos (by positivity)
  have hε_lt : ∀ n : ℕ, ε n < Real.pi / 4 := fun n => by
    dsimp [ε]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hprim_cont : Continuous (fun x : ℝ => ∫ θ in (0 : ℝ)..x, Fnz θ) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hInz_cont.intervalIntegrable 0 x)
      (hInz_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hInz_cont.continuousAt).continuousAt
  have hseq_tend : Tendsto (fun n : ℕ => ∫ θ in (ε n)..(Real.pi - ε n), Fnz θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi, Fnz θ)) := by
    have hrew : ∀ n : ℕ, (∫ θ in (ε n)..(Real.pi - ε n), Fnz θ) =
        (∫ θ in (0 : ℝ)..(Real.pi - ε n), Fnz θ) - ∫ θ in (0 : ℝ)..(ε n), Fnz θ := fun n => by
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hInz_cont.intervalIntegrable 0 (ε n)) (hInz_cont.intervalIntegrable (ε n) (Real.pi - ε n))
      linarith
    simp_rw [hrew]
    have h1 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(Real.pi - ε n), Fnz θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..Real.pi, Fnz θ)) :=
      hprim_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hε_tend)
    have h2 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(ε n), Fnz θ) atTop (𝓝 0) := by
      have := hprim_cont.continuousAt.tendsto.comp hε_tend
      simpa [Function.comp_def] using this
    simpa using h1.sub h2
  have hB_tend : Tendsto (fun n : ℕ => B₂ (Real.pi - ε n) - B₂ (ε n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => B₂ (Real.pi - ε n)) atTop (𝓝 0) := by
      rw [← hB₂_pi]; exact hB₂_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hε_tend)
    have h2 : Tendsto (fun n => B₂ (ε n)) atTop (𝓝 0) := by
      rw [← hB₂_0]; exact hB₂_cont.continuousAt.tendsto.comp hε_tend
    simpa using h1.sub h2
  exact le_of_tendsto_of_tendsto hB_tend hseq_tend (Eventually.of_forall (fun n =>
    hslice_lb (ε n) (Real.pi - ε n) (hε_pos n) (by linarith [hε_lt n, Real.pi_pos]) (by linarith [hε_pos n])))

private lemma indexForm_nonneg_of_mean_zero {v : ℝ × ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hzero : ∫ φ in (-Real.pi)..Real.pi, v (sphereParam (Real.pi / 3) φ) = 0) :
    0 ≤ indexForm q₀ v := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let V : ℝ → ℝ → ℝ := fun θ φ => v (sphereParam θ φ)
  let Vθ : ℝ → ℝ → ℝ := fun θ φ =>
    Real.cos θ * Real.cos φ * dx v (sphereParam θ φ) +
    Real.cos θ * Real.sin φ * dy v (sphereParam θ φ) -
    Real.sin θ * dz v (sphereParam θ φ)
  let Wφ : ℝ → ℝ → ℝ := fun θ φ =>
    -Real.sin φ * dx v (sphereParam θ φ) + Real.cos φ * dy v (sphereParam θ φ)
  have hdx_cont : Continuous (dx v) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by rfl)
    have h2 : dx v = fun p => fderiv ℝ v p (1, 0, 0) := funext (dx_eq_fderiv hv)
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).continuous.comp h1.continuous
  have hdy_cont : Continuous (dy v) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by rfl)
    have h2 : dy v = fun p => fderiv ℝ v p (0, 1, 0) := funext (dy_eq_fderiv hv)
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).continuous.comp h1.continuous
  have hdz_cont : Continuous (dz v) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by rfl)
    have h2 : dz v = fun p => fderiv ℝ v p (0, 0, 1) := funext (dz_eq_fderiv hv)
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).continuous.comp h1.continuous
  have hσ_cont : Continuous (fun q : ℝ × ℝ => sphereParam q.1 q.2) := by
    unfold sphereParam; fun_prop
  have hV_cont : Continuous (fun q : ℝ × ℝ => V q.1 q.2) := hv.continuous.comp hσ_cont
  have hVθ_cont : Continuous (fun q : ℝ × ℝ => Vθ q.1 q.2) := by
    dsimp [Vθ]
    exact (((((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).mul
      (hdx_cont.comp hσ_cont)).add
      (((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).mul
        (hdy_cont.comp hσ_cont))).sub
      ((Real.continuous_sin.comp continuous_fst).mul (hdz_cont.comp hσ_cont)))
  have hWφ_cont : Continuous (fun q : ℝ × ℝ => Wφ q.1 q.2) := by
    dsimp [Wφ]
    exact (((Real.continuous_sin.comp continuous_snd).neg.mul (hdx_cont.comp hσ_cont)).add
      ((Real.continuous_cos.comp continuous_snd).mul (hdy_cont.comp hσ_cont)))
  let v0 : ℝ → ℝ := fun θ => (1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, V θ φ
  let v0' : ℝ → ℝ := fun θ => (1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, Vθ θ φ
  have hv0_cont : Continuous v0 := continuous_const.mul (continuous_intervalIntegral_of_continuous hpi hV_cont)
  have hv0'_cont : Continuous v0' := continuous_const.mul (continuous_intervalIntegral_of_continuous hpi hVθ_cont)
  have hv0_deriv : ∀ θ : ℝ, HasDerivAt v0 (v0' θ) θ := by
    intro θ₀
    have hcomp : IsCompact (Set.Icc (θ₀ - 1) (θ₀ + 1) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hVθ_cont.continuousOn
    have hball : Metric.ball θ₀ 1 ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ zero_lt_one
    have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun φ => V θ φ) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
      Eventually.of_forall (fun θ => (hV_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    have hF_int : IntervalIntegrable (fun φ => V θ₀ φ) volume (-Real.pi) Real.pi :=
      (hV_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hF'_meas : AEStronglyMeasurable (fun φ => Vθ θ₀ φ) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
      (hVθ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbound : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi →
        ∀ θ ∈ Metric.ball θ₀ 1, ‖Vθ θ φ‖ ≤ C :=
      Eventually.of_forall (fun φ hφ θ hθ => by
        rw [Set.uIoc_of_le hpi] at hφ
        rw [Metric.mem_ball, Real.dist_eq] at hθ
        rcases abs_lt.mp hθ with ⟨h1, h2⟩
        exact hC (θ, φ) ⟨⟨by linarith, by linarith⟩, ⟨hφ.1.le, hφ.2⟩⟩)
    have hdiff : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi →
        ∀ θ ∈ Metric.ball θ₀ 1, HasDerivAt (fun t => V t φ) (Vθ θ φ) θ :=
      Eventually.of_forall (fun φ _ θ _ => hasDerivAt_sphereParam_θ hv θ φ)
    have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun θ φ => V θ φ) (F' := fun θ φ => Vθ θ φ)
      hball hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff
    exact hd.2.const_mul (1 / (2 * Real.pi))
  have hv0_zero : v0 (Real.pi / 3) = 0 := by dsimp [v0, V]; rw [hzero, mul_zero]
  let Vt : ℝ → ℝ → ℝ := fun θ φ => V θ φ - v0 θ
  let Vtθ : ℝ → ℝ → ℝ := fun θ φ => Vθ θ φ - v0' θ
  have hVt_cont : Continuous (fun q : ℝ × ℝ => Vt q.1 q.2) :=
    hV_cont.sub (hv0_cont.comp continuous_fst)
  have hVtθ_cont : Continuous (fun q : ℝ × ℝ => Vtθ q.1 q.2) :=
    hVθ_cont.sub (hv0'_cont.comp continuous_fst)
  have hmean_Vt : ∀ θ : ℝ, ∫ φ in (-Real.pi)..Real.pi, Vt θ φ = 0 := fun θ => by
    dsimp [Vt]
    have hV_c : Continuous (fun φ => V θ φ) := continuous_slice_snd hV_cont θ
    rw [intervalIntegral.integral_sub (hV_c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [v0]
    field_simp [Real.pi_pos.ne']; ring
  have horth : ∀ θ : ℝ,
      (∫ φ in (-Real.pi)..Real.pi, (sphereGradSq v (sphereParam θ φ) - q₀ (sphereParam θ φ) * (V θ φ) ^ 2)) =
        (2 * Real.pi) * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2) +
        (∫ φ in (-Real.pi)..Real.pi, ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2)) := by
    intro θ
    have hgrad : ∀ φ : ℝ, sphereGradSq v (sphereParam θ φ) - q₀ (sphereParam θ φ) * (V θ φ) ^ 2 =
        (Vθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (V θ φ) ^ 2 := fun φ => by
      rw [sphereGradSq_sphereParam hv θ φ]; dsimp [q₀, V, Vθ, Wφ, sphereParam]
    simp_rw [hgrad]
    have hV_c : Continuous (fun φ => V θ φ) := continuous_slice_snd hV_cont θ
    have hVθ_c : Continuous (fun φ => Vθ θ φ) := continuous_slice_snd hVθ_cont θ
    have hWφ_c : Continuous (fun φ => Wφ θ φ) := continuous_slice_snd hWφ_cont θ
    have hVt_c : Continuous (fun φ => Vt θ φ) := hV_c.sub continuous_const
    have hVtθ_c : Continuous (fun φ => Vtθ θ φ) := hVθ_c.sub continuous_const
    have hmean_Vtθ : ∫ φ in (-Real.pi)..Real.pi, Vtθ θ φ = 0 := by
      dsimp [Vtθ]
      rw [intervalIntegral.integral_sub (hVθ_c.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp [v0']
      field_simp [Real.pi_pos.ne']; ring
    have hsq_V : ∫ φ in (-Real.pi)..Real.pi, (V θ φ) ^ 2 =
        (2 * Real.pi) * (v0 θ) ^ 2 + ∫ φ in (-Real.pi)..Real.pi, (Vt θ φ) ^ 2 := by
      have hexp : ∀ φ : ℝ, (V θ φ) ^ 2 = ((v0 θ) ^ 2 + (2 * v0 θ) * Vt θ φ) + (Vt θ φ) ^ 2 := fun φ => by
        dsimp [Vt]; ring
      simp_rw [hexp]
      have i1 : IntervalIntegrable (fun _ : ℝ => (v0 θ) ^ 2) volume (-Real.pi) Real.pi := intervalIntegrable_const
      have i2 : IntervalIntegrable (fun φ => (2 * v0 θ) * Vt θ φ) volume (-Real.pi) Real.pi :=
        (continuous_const.mul hVt_c).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun φ => (Vt θ φ) ^ 2) volume (-Real.pi) Real.pi :=
        (hVt_c.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hmean_Vt θ, mul_zero,
        add_zero, smul_eq_mul]
      ring
    have hsq_Vθ : ∫ φ in (-Real.pi)..Real.pi, (Vθ θ φ) ^ 2 =
        (2 * Real.pi) * (v0' θ) ^ 2 + ∫ φ in (-Real.pi)..Real.pi, (Vtθ θ φ) ^ 2 := by
      have hexp : ∀ φ : ℝ, (Vθ θ φ) ^ 2 = ((v0' θ) ^ 2 + (2 * v0' θ) * Vtθ θ φ) + (Vtθ θ φ) ^ 2 := fun φ => by
        dsimp [Vtθ]; ring
      simp_rw [hexp]
      have i1 : IntervalIntegrable (fun _ : ℝ => (v0' θ) ^ 2) volume (-Real.pi) Real.pi := intervalIntegrable_const
      have i2 : IntervalIntegrable (fun φ => (2 * v0' θ) * Vtθ θ φ) volume (-Real.pi) Real.pi :=
        (continuous_const.mul hVtθ_c).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun φ => (Vtθ θ φ) ^ 2) volume (-Real.pi) Real.pi :=
        (hVtθ_c.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hmean_Vtθ, mul_zero,
        add_zero, smul_eq_mul]
      ring
    have ia1 : IntervalIntegrable (fun φ => (Vθ θ φ) ^ 2) volume (-Real.pi) Real.pi := (hVθ_c.pow 2).intervalIntegrable _ _
    have ia2 : IntervalIntegrable (fun φ => (Wφ θ φ) ^ 2) volume (-Real.pi) Real.pi := (hWφ_c.pow 2).intervalIntegrable _ _
    have ia3 : IntervalIntegrable (fun φ => qz (Real.cos θ) * (V θ φ) ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hV_c.pow 2)).intervalIntegrable _ _
    have ib1 : IntervalIntegrable (fun φ => (Vtθ θ φ) ^ 2) volume (-Real.pi) Real.pi := (hVtθ_c.pow 2).intervalIntegrable _ _
    have ib3 : IntervalIntegrable (fun φ => qz (Real.cos θ) * (Vt θ φ) ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hVt_c.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (ia1.add ia2) ia3, intervalIntegral.integral_add ia1 ia2,
      intervalIntegral.integral_const_mul, hsq_Vθ, hsq_V,
      intervalIntegral.integral_sub (ib1.add ia2) ib3, intervalIntegral.integral_add ib1 ia2,
      intervalIntegral.integral_const_mul]
    ring
  have hq_cont : Continuous (fun θ => qz (Real.cos θ)) := by
    unfold qz; exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => (denom_pos _).ne')
  have hI0_cont : Continuous (fun θ => Real.sin θ * ((2 * Real.pi) * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2))) :=
    Real.continuous_sin.mul (continuous_const.mul ((hv0'_cont.pow 2).sub (hq_cont.mul (hv0_cont.pow 2))))
  have hnz_inner_cont : Continuous (fun q : ℝ × ℝ =>
      (Vtθ q.1 q.2) ^ 2 + (Wφ q.1 q.2) ^ 2 - qz (Real.cos q.1) * (Vt q.1 q.2) ^ 2) :=
    ((hVtθ_cont.pow 2).add (hWφ_cont.pow 2)).sub ((hq_cont.comp continuous_fst).mul (hVt_cont.pow 2))
  have hInz_cont : Continuous (fun θ => Real.sin θ *
      ∫ φ in (-Real.pi)..Real.pi, ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2)) :=
    Real.continuous_sin.mul (continuous_intervalIntegral_of_continuous hpi hnz_inner_cont)
  unfold indexForm sphereIntegral
  have hrew : (fun θ : ℝ => Real.sin θ * ∫ φ in (-Real.pi)..Real.pi,
        (sphereGradSq v (sphereParam θ φ) - q₀ (sphereParam θ φ) * (v (sphereParam θ φ)) ^ 2)) =
      fun θ => Real.sin θ * ((2 * Real.pi) * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2)) +
        Real.sin θ * ∫ φ in (-Real.pi)..Real.pi,
          ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2) := by
    ext θ; rw [horth θ, mul_add]
  rw [hrew, intervalIntegral.integral_add (hI0_cont.intervalIntegrable 0 Real.pi) (hInz_cont.intervalIntegrable 0 Real.pi)]
  have hI0_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ * ((2 * Real.pi) * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2)) := by
    have hpull : (fun θ => Real.sin θ * ((2 * Real.pi) * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2))) =
        fun θ => (2 * Real.pi) * (Real.sin θ * ((v0' θ) ^ 2 - qz (Real.cos θ) * (v0 θ) ^ 2)) := by
      ext θ; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) (zonal_part_nonneg hv0_cont hv0'_cont hv0_deriv hv0_zero)
  have hInz_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ *
      ∫ φ in (-Real.pi)..Real.pi, ((Vtθ θ φ) ^ 2 + (Wφ θ φ) ^ 2 - qz (Real.cos θ) * (Vt θ φ) ^ 2) :=
    nonzonal_part_nonneg hVt_cont hVtθ_cont hWφ_cont
      (fun θ φ => (hasDerivAt_sphereParam_θ hv θ φ).sub (hv0_deriv θ))
      (fun θ φ => (hasDerivAt_sphereParam_φ hv θ φ).sub_const (v0 θ))
      (fun θ => by dsimp [Vt, V, sphereParam]; simp [Real.cos_neg, Real.sin_neg, Real.sin_pi])
      hmean_Vt
      (fun φ => by
        dsimp [Vt, V, v0, sphereParam]
        simp only [Real.sin_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [Real.pi_pos.ne']; ring)
      (fun φ => by
        dsimp [Vt, V, v0, sphereParam]
        simp only [Real.sin_pi, zero_mul, Real.cos_pi, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [Real.pi_pos.ne']; ring)
  linarith

private lemma index_le_one :
    ∀ v₁ v₂ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ v₁ → ContDiff ℝ ∞ v₂ →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        0 ≤ indexForm q₀ (fun p => a * v₁ p + b * v₂ p) := by
  intro v₁ v₂ hv₁ hv₂
  set c₁ : ℝ := ∫ φ in (-Real.pi)..Real.pi, v₁ (sphereParam (Real.pi / 3) φ)
  set c₂ : ℝ := ∫ φ in (-Real.pi)..Real.pi, v₂ (sphereParam (Real.pi / 3) φ)
  have hv1_c : Continuous (fun φ => v₁ (sphereParam (Real.pi / 3) φ)) :=
    hv₁.continuous.comp (by unfold sphereParam; fun_prop)
  have hv2_c : Continuous (fun φ => v₂ (sphereParam (Real.pi / 3) φ)) :=
    hv₂.continuous.comp (by unfold sphereParam; fun_prop)
  by_cases hc1 : c₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have hv_cd : ContDiff ℝ ∞ (fun p => 1 * v₁ p + 0 * v₂ p) :=
      (contDiff_const.mul hv₁).add (contDiff_const.mul hv₂)
    refine indexForm_nonneg_of_mean_zero hv_cd ?_
    simpa [c₁] using hc1
  · refine ⟨c₂, -c₁, Or.inr (neg_ne_zero.mpr hc1), ?_⟩
    have hv_cd : ContDiff ℝ ∞ (fun p => c₂ * v₁ p + (-c₁) * v₂ p) :=
      (contDiff_const.mul hv₁).add (contDiff_const.mul hv₂)
    refine indexForm_nonneg_of_mean_zero hv_cd ?_
    have i1 : IntervalIntegrable (fun φ => c₂ * v₁ (sphereParam (Real.pi / 3) φ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hv1_c).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun φ => (-c₁) * v₂ (sphereParam (Real.pi / 3) φ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hv2_c).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change c₂ * c₁ + (-c₁) * c₂ = 0
    ring

-- ============================================================================
-- Section 7: Assemble the disproof
-- ============================================================================

private lemma disproof_main :
    ¬ (∀ (q u : ℝ × ℝ × ℝ → ℝ),
        ContDiff ℝ ∞ q →
        ContDiff ℝ ∞ u →
        (∃ p ∈ S2, u p ≠ 0) →
        (∀ p ∈ S2, sphereLaplacian u p + q p * u p = 0) →
        HasMorseIndexOne q →
        IsGreatCircle {p ∈ S2 | u p = 0}) := by
  intro hmain
  have hgc := hmain q₀ u₀ contDiff_q₀ contDiff_u₀ u₀_nonzero_on_S2 pde_holds
    ⟨index_ge_one, index_le_one⟩
  exact nodal_set_not_greatCircle hgc

end OMA.P_mo_409232

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409232.main) :=
  OMA.P_mo_409232.disproof_main
