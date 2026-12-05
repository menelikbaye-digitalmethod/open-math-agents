import OMAReductions.R_mo_390388_R1

/-!
Parts adapted from Shawn Krisman, A Lean formalization of Waldschmidt's
subgroup theorem with period term for groups with elliptic factors,
https://hexagonmath.org/2611.00170v4,
https://github.com/telaviv/waldschmidt-subgroup-theorem at adcfce9.
The adapted sections are under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0 .
They were adapted to Lean v4.33.1 and combined into a standalone file.
-/

section Candidate0

-- LSG/Interface.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Stage 1 interfaces

This file only *states* the pieces of Stage 1 as `Prop`s, so that they can be proved in parallel
and assembled in `LSG/Schneider.lean`.

* `LSG.GrowthLE ρ g` : `‖g z‖ ≤ exp (C (1 + ‖z‖)^ρ)` for some `C`.
* `LSG.SchneiderLang` : the Schneider–Lang criterion in one variable (Lang, *Introduction to
  transcendental numbers*, Ch. III, Thm 1; Waldschmidt, *Nombres transcendants*, LNM 402, Ch. 3).
  Meromorphic functions of finite order are written as `gᵢ / h` with `gᵢ, h` entire of order
  `≤ ρ`; the conclusion is the finiteness of the set of points `w` with `h w ≠ 0` where all
  `fᵢ = gᵢ / h` take values in the number field `K`.
* `LSG.WeierstrassOrderTwo L` : `℘` and `℘'` are quotients of entire functions of order `≤ 2`
  by a common entire denominator vanishing exactly on the lattice.
-/

open Complex

namespace LSG

/-- `g` has growth of order at most `ρ`: `‖g z‖ ≤ exp (C (1 + ‖z‖)^ρ)` for some constant `C`. -/
def GrowthLE (ρ : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)

/-- **The Schneider–Lang criterion (one variable).** Let `K ⊂ ℂ` be a number field, and let
`fᵢ = gᵢ / h` (`i < N`) with `gᵢ, h` entire of order at most `ρ`. Assume that on `{h ≠ 0}`
* each derivative `fᵢ'` is a polynomial with coefficients in `K` in `f₀, …, f_{N-1}`, and
* two of the `fᵢ` are algebraically independent over `K`.

Then only finitely many `w` with `h w ≠ 0` have `fᵢ(w) ∈ K` for all `i`. -/
def SchneiderLang : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N : ℕ) (g : Fin N → ℂ → ℂ) (h : ℂ → ℂ)
    (ρ : ℝ),
    (∀ i, Differentiable ℂ (g i)) → Differentiable ℂ h →
    (∀ i, GrowthLE ρ (g i)) → GrowthLE ρ h →
    (∀ i, ∃ Q : MvPolynomial (Fin N) K, ∀ z, h z ≠ 0 →
      HasDerivAt (fun x => g i x / h x) (MvPolynomial.aeval (fun j => g j z / h z) Q) z) →
    (∃ i₁ i₂ : Fin N, ∀ P : MvPolynomial (Fin 2) K,
      (∀ z, h z ≠ 0 → MvPolynomial.aeval ![g i₁ z / h z, g i₂ z / h z] P = 0) → P = 0) →
    Set.Finite {w : ℂ | h w ≠ 0 ∧ ∀ i, ∃ k : K, g i w / h w = (k : ℂ)}

/-- `℘` and `℘'` are quotients `g₁ / h`, `g₂ / h` of entire functions of order at most `2`, with a
common denominator `h` vanishing exactly on the lattice. (Take `h = σ³`.) -/
def WeierstrassOrderTwo (L : PeriodPair) : Prop :=
  ∃ h gP gP' : ℂ → ℂ,
    Differentiable ℂ h ∧ Differentiable ℂ gP ∧ Differentiable ℂ gP' ∧
    GrowthLE 2 h ∧ GrowthLE 2 gP ∧ GrowthLE 2 gP' ∧
    (∀ z, h z = 0 ↔ z ∈ L.lattice) ∧
    ∀ z, z ∉ L.lattice → L.weierstrassP z = gP z / h z ∧ L.derivWeierstrassP z = gP' z / h z

end LSG

end Candidate0

section Candidate1

-- LSG/Weierstrass/Basic.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Basic facts about `℘` for a `PeriodPair`

* `LSG.Weierstrass.hasDerivAt_derivWeierstrassP` : `℘'' = 6 ℘² - g₂ / 2` off the lattice.
* Half periods: `℘'(ω/2) = 0`, `4 e³ - g₂ e - g₃ = 0` for `e = ℘(ω/2)`, algebraicity of `e`,
  translates `ω/2 + kω`.
* `LSG.Weierstrass.exists_primitive` : every nonzero period is `m • ω₀` with `ω₀/2 ∉ Λ`.
* Algebraic independence of `(z, ℘ z)` and of `(℘ z, exp (2πi z / ω))` over any field
  `K → ℂ`.
-/

open Complex Filter Topology PeriodPair Real

namespace LSG.Weierstrass

variable (L : PeriodPair)

/-! ### Generalities on the lattice -/

lemma intCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem k hω

lemma natCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℕ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa using (intCast_mul_mem L) hω k

lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0

lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1

/-- Integer coordinates with respect to `ω₁, ω₂` are unique. -/
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2

lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this

lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl

lemma add_mem_lattice_iff {z ω : ℂ} (hω : ω ∈ L.lattice) : z + ω ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left hω

/-! ### `℘` is unbounded (near `0`) -/

/-- `℘` takes arbitrarily large values off the lattice. -/
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith

lemma infinite_image_weierstrassP : (℘[L] '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) R
  exact absurd (hR _ ⟨z, hz, rfl⟩) (not_le.mpr hM)

/-! ### `℘'' = 6 ℘² - g₂/2` -/

lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)

/-- `℘'` does not vanish identically near any point off the lattice. -/
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM

/-- **`℘'' = 6 ℘² - g₂ / 2`** off the lattice. -/
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  -- the product identity `℘' (℘'' - 6℘² + g₂/2) = 0` off the lattice
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd

/-! ### Half periods -/

/-- `℘'(ω/2) = 0` for every period `ω` (if `ω/2 ∈ Λ` this is the junk value). -/
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2

/-- `e = ℘(ω/2)` is a root of `4X³ - g₂X - g₃`. -/
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this

/-- If `g₂, g₃` are algebraic, so is `℘(ω/2)`. -/
lemma isAlgebraic_weierstrassP_half (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃)
    {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) : IsAlgebraic ℚ (℘[L] (ω / 2)) := by
  set F := IntermediateField.adjoin ℚ ({L.g₂, L.g₃} : Set ℂ)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact hg₂.isIntegral
    · exact hg₃.isIntegral)
  have m₂ : L.g₂ ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have m₃ : L.g₃ ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have hF : IsAlgebraic F (℘[L] (ω / 2)) := by
    refine ⟨4 * Polynomial.X ^ 3 - Polynomial.C ⟨L.g₂, m₂⟩ * Polynomial.X
      - Polynomial.C ⟨L.g₃, m₃⟩, ?_, ?_⟩
    · intro hp
      have := congrArg (Polynomial.coeff · 3) hp
      simp at this
    · simpa [map_ofNat] using (weierstrassP_half_cubic L) hω h2
  exact hF.restrictScalars (R := ℚ)

lemma half_add_mul_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) (k : ℤ) :
    ω / 2 + k * ω ∉ L.lattice := by
  rwa [(add_mem_lattice_iff L) ((intCast_mul_mem L) hω k)]

lemma weierstrassP_half_add_mul {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) :
    ℘[L] (ω / 2 + k * ω) = ℘[L] (ω / 2) :=
  L.weierstrassP_add_coe (ω / 2) ⟨_, (intCast_mul_mem L) hω k⟩

lemma derivWeierstrassP_half_add_mul {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) :
    ℘'[L] (ω / 2 + k * ω) = 0 := by
  rw [L.derivWeierstrassP_add_coe (ω / 2) ⟨_, intCast_mul_mem L hω k⟩,
    derivWeierstrassP_half L hω]

/-! ### Primitive periods -/

/-- Every nonzero period is a positive integer multiple of a period `ω₀` with `ω₀/2 ∉ Λ`. -/
theorem exists_primitive {ω : ℂ} (hω : ω ∈ L.lattice) (h0 : ω ≠ 0) :
    ∃ (m : ℕ) (ω₀ : ℂ), 1 ≤ m ∧ ω₀ ∈ L.lattice ∧ ω = (m : ℂ) * ω₀ ∧ ω₀ / 2 ∉ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hω
  set g := Int.gcd a b with hg
  have hg0 : 0 < g := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact h0 (by simp [← hab])
  set a' := a / g
  set b' := b / g
  have ha : a = a' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left a b)).symm
  have hb : b = b' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd a' b' = 1 := Int.gcd_div_gcd_div_gcd hg0
  refine ⟨g, a' * L.ω₁ + b' * L.ω₂, hg0, ?_, ?_, ?_⟩
  · exact add_mem (intCast_mul_mem L L.ω₁_mem_lattice a') (intCast_mul_mem L L.ω₂_mem_lattice b')
  · rw [← hab, ha, hb]; push_cast; ring
  · intro hmem
    obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp hmem
    have := int_coords_eq L (show ((2 * c : ℤ) : ℂ) * L.ω₁ + ((2 * d : ℤ) : ℂ) * L.ω₂ =
      (a' : ℂ) * L.ω₁ + (b' : ℂ) * L.ω₂ by push_cast; linear_combination 2 * hcd)
    have h2 : (2 : ℤ) ∣ (Int.gcd a' b' : ℤ) :=
      Int.dvd_coe_gcd ⟨c, this.1.symm⟩ ⟨d, this.2.symm⟩
    rw [hcop] at h2
    norm_num at h2

/-! ### Algebraic independence -/

section AlgIndep

variable {K : Type*} [Field K] [Algebra K ℂ]

lemma mvPoly_one_eq_zero (c : MvPolynomial (Fin 1) ℂ) {Y : Set ℂ} (hY : Y.Infinite)
    (h : ∀ y ∈ Y, MvPolynomial.eval ![y] c = 0) : c = 0 := by
  obtain ⟨t, ht, htc⟩ := hY.exists_subset_card_eq (c.degreeOf 0 + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset c (fun _ => t) ?_ ?_
  · intro i
    fin_cases i
    simp [htc]
  · intro x hx
    have hx' : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx']
    exact h _ (ht (hx 0))

/-- A polynomial in two variables vanishing on infinitely many horizontal lines' worth of
infinitely many points is zero: if for infinitely many `y` the polynomial `P(·, y)` has infinitely
many roots, then `P = 0`. -/
theorem mvPoly_eq_zero_of_infinite_fibres (P : MvPolynomial (Fin 2) K) {Y : Set ℂ}
    (hY : Y.Infinite) (hfib : ∀ y ∈ Y, {x : ℂ | MvPolynomial.aeval ![x, y] P = 0}.Infinite) :
    P = 0 := by
  set P' := MvPolynomial.map (algebraMap K ℂ) P
  have hP' : ∀ v : Fin 2 → ℂ, MvPolynomial.aeval v P = MvPolynomial.eval v P' := by
    intro v
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  suffices hP0 : P' = 0 by
    exact MvPolynomial.map_injective _ (algebraMap K ℂ).injective (hP0.trans (map_zero _).symm)
  set Q := MvPolynomial.finSuccEquiv ℂ 1 P'
  have hQy : ∀ y ∈ Y, Polynomial.map (MvPolynomial.eval ![y]) Q = 0 := by
    intro y hy
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hfib y hy).mono ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hP'] at hx
    rw [Polynomial.IsRoot, ← MvPolynomial.eval_eq_eval_mv_eval']
    exact hx
  have hQ : Q = 0 := by
    refine Polynomial.ext fun j => ?_
    simp only [Polynomial.coeff_zero]
    refine mvPoly_one_eq_zero _ hY fun y hy => ?_
    have := congrArg (Polynomial.coeff · j) (hQy y hy)
    simpa [Polynomial.coeff_map] using this
  exact (MvPolynomial.finSuccEquiv ℂ 1).injective (hQ.trans (map_zero _).symm)

/-- Variant of `mvPoly_eq_zero_of_infinite_fibres` with the roles of the variables swapped. -/
theorem mvPoly_eq_zero_of_infinite_fibres' (P : MvPolynomial (Fin 2) K) {X : Set ℂ}
    (hX : X.Infinite) (hfib : ∀ x ∈ X, {y : ℂ | MvPolynomial.aeval ![x, y] P = 0}.Infinite) :
    P = 0 := by
  set σ := Equiv.swap (0 : Fin 2) 1
  have hsw : ∀ x y : ℂ, MvPolynomial.aeval ![y, x] (MvPolynomial.rename σ P) =
      MvPolynomial.aeval ![x, y] P := by
    intro x y
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  have : MvPolynomial.rename σ P = 0 :=
    mvPoly_eq_zero_of_infinite_fibres _ hX fun x hx => by simpa [hsw] using hfib x hx
  exact MvPolynomial.rename_injective σ σ.injective (by rw [this, map_zero])

/-- **`z` and `℘(z)` are algebraically independent** over any field `K → ℂ`. -/
theorem algIndep_id_weierstrassP (P : MvPolynomial (Fin 2) K)
    (hP : ∀ z, z ∉ L.lattice → MvPolynomial.aeval ![z, ℘[L] z] P = 0) : P = 0 := by
  refine mvPoly_eq_zero_of_infinite_fibres P (infinite_image_weierstrassP L) ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => z₀ + k * L.ω₁) ?_ ?_
  · intro k l hkl
    have := (ω₁_ne_zero L)
    simp only [add_right_inj] at hkl
    exact_mod_cast mul_right_cancel₀ this hkl
  · intro k
    have hmem := (intCast_mul_mem L) L.ω₁_mem_lattice k
    have hz : z₀ + k * L.ω₁ ∉ L.lattice := by rwa [(add_mem_lattice_iff L) hmem]
    have := hP _ hz
    rwa [L.weierstrassP_add_coe z₀ ⟨_, hmem⟩] at this

/-- For `ω ≠ 0` there is a period `ω'` with `‖exp (2πi ω'/ω)‖ ≠ 1`. -/
lemma exists_norm_exp_ne_one {ω : ℂ} (h0 : ω ≠ 0) :
    ∃ ω' ∈ L.lattice, ‖cexp (2 * π * I / ω * ω')‖ ≠ 1 := by
  by_contra! H
  have him : ∀ ω' ∈ L.lattice, (ω' / ω).im = 0 := by
    intro ω' hω'
    have := H ω' hω'
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at this
    have he : 2 * π * I / ω * ω' = 2 * π * I * (ω' / ω) := by field_simp
    rw [he] at this
    generalize ω' / ω = u at this ⊢
    have hu : (2 * (π : ℂ) * I * u).re = -(2 * π) * u.im := by simp [Complex.mul_re]
    rw [hu] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by have := Real.pi_pos; linarith)
    · exact h
  have hre : ∀ ω' ∈ L.lattice, ω' = ((ω' / ω).re : ℂ) * ω := by
    intro ω' hω'
    have : ((ω' / ω).re : ℂ) = ω' / ω := Complex.ext (by simp) (by simp [him ω' hω'])
    rw [this]; field_simp
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, L.ω₁ = s * ω := ⟨_, hre _ L.ω₁_mem_lattice⟩
  obtain ⟨t, ht2⟩ : ∃ t : ℝ, L.ω₂ = t * ω := ⟨_, hre _ L.ω₂_mem_lattice⟩
  have := LinearIndependent.pair_iff.mp L.indep t (-s)
    (by simp only [Complex.real_smul]; rw [hs1, ht2]; push_cast; ring)
  have hs : s = 0 := by simpa using this.2
  exact (ω₁_ne_zero L) (by rw [hs1, hs]; simp)

/-- **`℘(z)` and `exp (2πi z/ω)` are algebraically independent** over any field `K → ℂ`, for
a nonzero period `ω`. -/
theorem algIndep_weierstrassP_exp {ω : ℂ} (h0 : ω ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hP : ∀ z, z ∉ L.lattice → MvPolynomial.aeval ![℘[L] z, cexp (2 * π * I / ω * z)] P = 0) :
    P = 0 := by
  obtain ⟨ω', hω', hc⟩ := (exists_norm_exp_ne_one L) h0
  set c := cexp (2 * π * I / ω * ω')
  refine mvPoly_eq_zero_of_infinite_fibres' P (infinite_image_weierstrassP L) ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hexp : ∀ k : ℕ,
      cexp (2 * π * I / ω * (z₀ + k * ω')) = cexp (2 * π * I / ω * z₀) * c ^ k := by
    intro k
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => cexp (2 * π * I / ω * (z₀ + k * ω'))) ?_ ?_
  · intro k l hkl
    simp only [hexp] at hkl
    have h' := congrArg norm hkl
    simp only [norm_mul, norm_pow] at h'
    have hn : ‖cexp (2 * π * I / ω * z₀)‖ ≠ 0 := by simp [Complex.exp_ne_zero]
    have h'' := mul_left_cancel₀ hn h'
    exact pow_right_injective₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hc h''
  · intro k
    have hmem := (natCast_mul_mem L) hω' k
    have hz : z₀ + k * ω' ∉ L.lattice := by rwa [(add_mem_lattice_iff L) hmem]
    have := hP _ hz
    rwa [L.weierstrassP_add_coe z₀ ⟨_, hmem⟩] at this

end AlgIndep

end LSG.Weierstrass

end Candidate1

section Candidate2

-- LSG/Weierstrass/ZetaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `ζ` function

For a period pair `L` we define the Weierstrass zeta function as the lattice sum
`ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`.

In Lean the term for `ω = 0` is `1/(z - 0) + 1/0 + z/0² = 1/z` (junk value `1/0 = 0`), so we can
sum over the whole lattice.

## Main results
* `LSG.Weierstrass.hasSumLocallyUniformly_zeta`: the series converges locally uniformly on `ℂ`.
* `LSG.Weierstrass.differentiableOn_zeta`: `ζ` is holomorphic off the lattice.
* `LSG.Weierstrass.hasDerivAt_zeta`: `ζ' = -℘` off the lattice.
* `LSG.Weierstrass.zeta_neg`: `ζ` is odd.
-/

open Module Filter
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

/-- The summand of the Weierstrass `ζ` series: `1/(z - l) + 1/l + z/l²`. For `l = 0` it equals
`1/z`. -/
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring

/-- Bound on the summands for `‖z‖ < r ≤ ‖l‖/2`. -/
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr

/-- The Weierstrass `ζ` function `ζ(z) = 1/z + Σ'_{ω ≠ 0} (1/(z - ω) + 1/ω + z/ω²)`. -/
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z

lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h

lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum

lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable

lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl

lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have hh := h1.inv hxl
    change HasDerivAt (fun y : ℂ => (y - l)⁻¹) (-(1 : ℂ) / (x - l) ^ 2) x at hh
    simpa only [one_div] using hh
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring

lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.2)

lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt

lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv

/-- `ζ` is holomorphic off the lattice. -/
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)

lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]

/-- `ζ' = -℘` off the lattice. -/
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm

/-- `ζ' = -℘` off the lattice. -/
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this

lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring

/-- `ζ` is odd. -/
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg

end LSG.Weierstrass

end FileBody
end Candidate2

section Candidate3

-- LSG/Weierstrass/SigmaDef.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Weierstrass `σ` function

For a period pair `L` we define the Weierstrass sigma function as the Weierstrass product
`σ(z) = z ∏'_{ω ≠ 0} E(z/ω)`, `E(u) = (1 - u) exp (u + u²/2)`.

In Lean the factor for `ω = 0` is `E(z/0) = E 0 = 1`, so we take the product over the whole
lattice.

## Main results
* `LSG.Weierstrass.differentiable_sigma`: `σ` is entire.
* `LSG.Weierstrass.sigma_eq_zero_iff`: `σ z = 0 ↔ z ∈ L.lattice`.
* `LSG.Weierstrass.sigma_neg`: `σ` is odd.
* `LSG.Weierstrass.hasDerivAt_sigma_zero`: `σ'(0) = 1`.
* `LSG.Weierstrass.logDeriv_sigma`: `σ'/σ = ζ` off the lattice.
* `LSG.Weierstrass.deriv_sigma`: `σ' = ζ σ` off the lattice.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

/-! ### The elementary factor -/

/-- Weierstrass' elementary factor of genus two, `E(u) = (1 - u) exp (u + u²/2)`. -/
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)

@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]

@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]

lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]

lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop

/-- `E'(u) = -u² exp (u + u²/2)`. -/
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)

lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring

/-- The key estimate `‖E(u) - 1‖ ≤ 2‖u‖³` for `‖u‖ ≤ 1/2`. -/
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr

/-! ### Lattice bookkeeping -/

variable (L : PeriodPair)

/-- All but finitely many lattice points have norm at least `R`. -/
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le

lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)

/-- Bound on the factors of the product for `‖z‖ ≤ r` and `‖l‖ ≥ 2r`. -/
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp

lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl

/-! ### The product -/

/-- The product `∏'_{ω} E(z/ω)`, so that `σ(z) = z · sigmaProd L z`. -/
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)

/-- The Weierstrass sigma function `σ(z) = z ∏'_{ω ≠ 0} (1 - z/ω) exp (z/ω + z²/(2ω²))`. -/
def sigma (z : ℂ) : ℂ := z * sigmaProd L z

lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key

/-- The product is entire. -/
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)

/-- `σ` is entire. -/
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)

lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.2)

lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this

lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩

@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]

/-- The zeros of `σ` are exactly the lattice points. -/
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]

lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)

@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]

lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.2

lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq]
  congr 1 with l
  simp [neg_div, div_neg]

/-- `σ` is odd. -/
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]

/-- `σ'(0) = 1`. -/
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  change HasDerivAt (sigma L) (1 * sigmaProd L 0 + 0 * deriv (sigmaProd L) 0) 0 at this
  simpa using this

lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv

/-! ### Logarithmic derivative -/

lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h

lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp

lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]

lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl

lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl

/-- `σ'/σ = ζ` off the lattice. -/
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  change logDeriv (fun z => id z * sigmaProd L z) x = _
  rw [this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring

/-- `σ' = ζ σ` off the lattice. -/
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this

end LSG.Weierstrass

end FileBody
end Candidate3

section Candidate4

-- LSG/Weierstrass/SigmaQuasiPeriod.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `ζ` and `σ`

For `ω` in the period lattice, `ζ(z + ω) - ζ(z)` is a constant `η(ω)` (the quasi-period), since
its derivative `-℘(z + ω) + ℘(z)` vanishes on the connected open set `ℂ ∖ Λ`. Consequently
`σ(z + ω) = c · exp (η(ω) z) σ(z)`, and evaluating at `z = -ω/2` (using that `σ` is odd) gives
`σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` when `ω/2 ∉ Λ`.

## Main results
* `LSG.Weierstrass.eta`: the quasi-period map `η : ℂ → ℂ` (meaningful on the lattice).
* `LSG.Weierstrass.zeta_add_eta`: `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ`, `z ∉ Λ`.
* `LSG.Weierstrass.eta_add`: `η` is additive on `Λ`.
* `LSG.Weierstrass.eta_eq_two_mul_zeta_half`: `η(ω) = 2 ζ(ω/2)` if `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_of_half_notMem`: `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` if
  `ω ∈ Λ`, `ω/2 ∉ Λ`.
* `LSG.Weierstrass.sigma_add_ω₁`, `sigma_add_ω₂`: the two basis cases.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this

/-- The complement of the lattice is connected. -/
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)

lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)

lemma zero_mem_lattice : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem

lemma ne_zero_of_notMem_lattice {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 :=
  fun h ↦ hz (h ▸ zero_mem_lattice L)

/-- A function on `ℂ ∖ Λ` with vanishing derivative is constant there. -/
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw

/-! ### The quasi-periods of `ζ` -/

/-- The quasi-period `η(ω) = ζ(z + ω) - ζ(z)` (independent of `z ∉ Λ` when `ω ∈ Λ`); we use the
base point `z = ω₁/2`. -/
def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)

lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2

/-- `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ` and `z ∉ Λ`. -/
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this

@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]

/-- `η` is additive on the lattice. -/
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1

lemma eta_neg {ω : ℂ} (hω : ω ∈ L.lattice) : eta L (-ω) = -eta L ω := by
  have := eta_add L hω (neg_mem hω)
  rw [add_neg_cancel, eta_zero] at this
  linear_combination -this

lemma eta_sub {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω - ω') = eta L ω - eta L ω' := by
  rw [sub_eq_add_neg, eta_add L hω (neg_mem hω'), eta_neg L hω', sub_eq_add_neg]

lemma eta_zsmul {ω : ℂ} (hω : ω ∈ L.lattice) (n : ℤ) : eta L (n * ω) = n * eta L ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω
    push_cast at ih ⊢
    rw [add_mul, one_mul, eta_add L hn hω, ih]; ring
  | pred n ih =>
    have hn : (-(n : ℂ)) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (-(n : ℤ)) hω
    push_cast at ih ⊢
    rw [sub_mul, one_mul, eta_sub L hn hω, ih]; ring

/-- `η(ω) = 2 ζ(ω/2)` when `ω/2 ∉ Λ`. -/
lemma eta_eq_two_mul_zeta_half {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) :
    eta L ω = 2 * zeta L (ω / 2) := by
  have hm : -(ω / 2) ∉ L.lattice := fun h ↦ hω2 (by simpa using neg_mem h)
  have := zeta_add_eta L hω hm
  rw [show -(ω / 2) + ω = ω / 2 by ring, zeta_neg] at this
  linear_combination -this

/-! ### Quasi-periodicity of `σ` -/

lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt

/-- `σ(z + ω) = c · exp (η(ω) z) · σ(z)` for some constant `c`, for every `ω ∈ Λ`. -/
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring

/-- `σ(z + ω) = -exp (η(ω) (z + ω/2)) σ(z)` for `ω ∈ Λ` with `ω/2 ∉ Λ`. -/
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring

lemma sigma_add_ω₁ (z : ℂ) :
    sigma L (z + L.ω₁) = -exp (eta L L.ω₁ * (z + L.ω₁ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z

lemma sigma_add_ω₂ (z : ℂ) :
    sigma L (z + L.ω₂) = -exp (eta L L.ω₂ * (z + L.ω₂ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z

/-- The inverse form: `σ(z - ω) = -exp (-η(ω) (z - ω/2)) σ(z)` for `ω ∈ Λ`, `ω/2 ∉ Λ`. -/
lemma sigma_sub_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z - ω) = -exp (-(eta L ω * (z - ω / 2))) * sigma L z := by
  have h := sigma_add_of_half_notMem L hω hω2 (z - ω)
  rw [sub_add_cancel, show z - ω + ω / 2 = z - ω / 2 by ring] at h
  have : exp (-(eta L ω * (z - ω / 2))) * exp (eta L ω * (z - ω / 2)) = 1 := by
    rw [← exp_add]; simp
  linear_combination exp (-(eta L ω * (z - ω / 2))) * h - sigma L (z - ω) * this

end LSG.Weierstrass

end FileBody
end Candidate4

section Candidate5

-- LSG/Weierstrass/SigmaGrowthBasic.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Order-two growth: closure properties

Elementary closure properties of `LSG.GrowthLE 2` (products, sums, scalar multiples, powers) and
the Cauchy estimate: the derivative of an entire function of order `≤ 2` has order `≤ 2`
(`‖f'(z)‖ ≤ max_{|w - z| = 1} ‖f(w)‖`).
-/

open Complex

noncomputable section FileBody

namespace LSG.Weierstrass

lemma one_add_norm_rpow_two (z : ℂ) : (1 + ‖z‖) ^ (2 : ℝ) = (1 + ‖z‖) ^ 2 := by
  exact_mod_cast Real.rpow_natCast (1 + ‖z‖) 2

lemma one_le_one_add_norm_sq (z : ℂ) : 1 ≤ (1 + ‖z‖) ^ 2 := by
  have : 1 ≤ 1 + ‖z‖ := by simp
  nlinarith

/-- Order-two growth with the natural-number exponent. -/
lemma growthLE_two_of {g : ℂ → ℂ} (C : ℝ) (h : ∀ z, ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ 2)) :
    GrowthLE 2 g :=
  ⟨C, fun z ↦ by rw [one_add_norm_rpow_two]; exact h z⟩

/-- Order-two growth with a nonnegative constant and the natural-number exponent. -/
lemma growthLE_exists_nonneg {g : ℂ → ℂ} (h : GrowthLE 2 g) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ 2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun z ↦ (hC z).trans ?_⟩
  rw [one_add_norm_rpow_two]
  gcongr
  exact le_max_left _ _

lemma growthLE_mul {f g : ℂ → ℂ} (hf : GrowthLE 2 f) (hg : GrowthLE 2 g) :
    GrowthLE 2 (fun z ↦ f z * g z) := by
  obtain ⟨C₁, -, h₁⟩ := growthLE_exists_nonneg hf
  obtain ⟨C₂, -, h₂⟩ := growthLE_exists_nonneg hg
  refine growthLE_two_of (C₁ + C₂) fun z ↦ ?_
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (Real.exp_pos _).le

lemma growthLE_add {f g : ℂ → ℂ} (hf : GrowthLE 2 f) (hg : GrowthLE 2 g) :
    GrowthLE 2 (fun z ↦ f z + g z) := by
  obtain ⟨C₁, hC₁, h₁⟩ := growthLE_exists_nonneg hf
  obtain ⟨C₂, hC₂, h₂⟩ := growthLE_exists_nonneg hg
  refine growthLE_two_of (C₁ + C₂ + 1) fun z ↦ ?_
  have hX := one_le_one_add_norm_sq z
  set X := (1 + ‖z‖) ^ 2
  have e1 : Real.exp (C₁ * X) ≤ Real.exp ((C₁ + C₂) * X) := by gcongr; linarith
  have e2 : Real.exp (C₂ * X) ≤ Real.exp ((C₁ + C₂) * X) := by gcongr; linarith
  have e3 : (2 : ℝ) ≤ Real.exp X := by
    have := Real.add_one_le_exp X
    linarith
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ Real.exp ((C₁ + C₂) * X) + Real.exp ((C₁ + C₂) * X) :=
        add_le_add ((h₁ z).trans e1) ((h₂ z).trans e2)
    _ = 2 * Real.exp ((C₁ + C₂) * X) := by ring
    _ ≤ Real.exp X * Real.exp ((C₁ + C₂) * X) := by gcongr
    _ = Real.exp ((C₁ + C₂ + 1) * X) := by rw [← Real.exp_add]; ring_nf

lemma growthLE_const_mul {f : ℂ → ℂ} (c : ℂ) (hf : GrowthLE 2 f) :
    GrowthLE 2 (fun z ↦ c * f z) := by
  obtain ⟨C, hC, h⟩ := growthLE_exists_nonneg hf
  refine growthLE_two_of (C + ‖c‖) fun z ↦ ?_
  have hX := one_le_one_add_norm_sq z
  set X := (1 + ‖z‖) ^ 2
  have e1 : ‖c‖ ≤ Real.exp (‖c‖ * X) := by
    have := Real.add_one_le_exp (‖c‖ * X)
    nlinarith [norm_nonneg c]
  rw [norm_mul, add_mul, Real.exp_add, mul_comm (Real.exp _)]
  exact mul_le_mul e1 (h z) (norm_nonneg _) (Real.exp_pos _).le

lemma growthLE_neg {f : ℂ → ℂ} (hf : GrowthLE 2 f) : GrowthLE 2 (fun z ↦ -f z) := by
  simpa using growthLE_const_mul (-1) hf

lemma growthLE_sub {f g : ℂ → ℂ} (hf : GrowthLE 2 f) (hg : GrowthLE 2 g) :
    GrowthLE 2 (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using growthLE_add hf (growthLE_neg hg)

lemma growthLE_pow {f : ℂ → ℂ} (hf : GrowthLE 2 f) (n : ℕ) : GrowthLE 2 (fun z ↦ f z ^ n) := by
  induction n with
  | zero => exact growthLE_two_of 0 fun z ↦ by simp
  | succ n ih => simpa [pow_succ] using growthLE_mul ih hf

lemma growthLE_congr {f g : ℂ → ℂ} (hf : GrowthLE 2 f) (h : ∀ z, f z = g z) : GrowthLE 2 g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun z ↦ h z ▸ hC z⟩

/-- **Cauchy estimate.** The derivative of an entire function of order `≤ 2` has order `≤ 2`. -/
lemma growthLE_deriv {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hf : GrowthLE 2 f) :
    GrowthLE 2 (deriv f) := by
  obtain ⟨C, hC, h⟩ := growthLE_exists_nonneg hf
  refine growthLE_two_of (4 * C) fun z ↦ ?_
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
    (C := Real.exp (C * (2 + ‖z‖) ^ 2)) one_pos hd.diffContOnCl ?_
  · rw [div_one] at this
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ ‖z‖ := norm_nonneg z
    have : (2 + ‖z‖) ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by nlinarith
    nlinarith
  · intro w hw
    rw [mem_sphere_iff_norm] at hw
    refine (h w).trans ?_
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w z  -- ‖w‖ ≤ ‖z‖ + ‖w - z‖
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC)

/-- Iterated Cauchy estimates for the first three derivatives. -/
lemma growthLE_deriv_deriv {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hf : GrowthLE 2 f) :
    GrowthLE 2 (deriv (deriv f)) :=
  growthLE_deriv hd.deriv (growthLE_deriv hd hf)

lemma growthLE_deriv_deriv_deriv {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hf : GrowthLE 2 f) :
    GrowthLE 2 (deriv (deriv (deriv f))) :=
  growthLE_deriv hd.deriv.deriv (growthLE_deriv_deriv hd hf)

end LSG.Weierstrass

end FileBody
end Candidate5

section Candidate6

-- LSG/Weierstrass/SigmaGrowth.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# `σ` has order two

Write `z = x + m ω₁ + n ω₂` with `x` in the closed fundamental parallelogram and iterate the
quasi-periodicity `σ(z ± ωᵢ) = -exp (± ηᵢ (z ± ωᵢ/2)) σ(z)`: each step costs a factor
`exp (A (1 + ‖z‖))`, and `|m|, |n| = O(1 + ‖z‖)`, so `‖σ(z)‖ ≤ exp (C (1 + ‖z‖)²)`.
The Cauchy estimates then give the same for `σ'`, `σ''`, `σ'''`.

## Main results
* `LSG.Weierstrass.growthLE_sigma`: `GrowthLE 2 (sigma L)`.
* `LSG.Weierstrass.growthLE_deriv_sigma` (and `_deriv_deriv_`, `_deriv_deriv_deriv_`).
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

/-! ### Iterating a one-step bound -/

/-- If `‖f (z + ω)‖ ≤ exp (A (1 + ‖z‖)) ‖f z‖` for all `z`, then
`‖f (z + k ω)‖ ≤ exp (A k (1 + ‖z‖ + k ‖ω‖)) ‖f z‖`. -/
lemma norm_add_nat_mul_le {f : ℂ → ℂ} {ω : ℂ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z, ‖f (z + ω)‖ ≤ Real.exp (A * (1 + ‖z‖)) * ‖f z‖) (k : ℕ) (z : ℂ) :
    ‖f (z + k * ω)‖ ≤ Real.exp (A * k * (1 + ‖z‖ + k * ‖ω‖)) * ‖f z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z + ((k + 1 : ℕ) : ℂ) * ω = (z + k * ω) + ω := by push_cast; ring
    have hn : ‖z + k * ω‖ ≤ ‖z‖ + k * ‖ω‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast]
    rw [e]
    refine (h _).trans ?_
    calc Real.exp (A * (1 + ‖z + k * ω‖)) * ‖f (z + k * ω)‖
        ≤ Real.exp (A * (1 + (‖z‖ + k * ‖ω‖))) *
            (Real.exp (A * k * (1 + ‖z‖ + k * ‖ω‖)) * ‖f z‖) := by
          gcongr
      _ = Real.exp (A * (k + 1) * (1 + ‖z‖ + k * ‖ω‖)) * ‖f z‖ := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (A * ((k + 1 : ℕ) : ℝ) * (1 + ‖z‖ + ((k + 1 : ℕ) : ℝ) * ‖ω‖)) * ‖f z‖ := by
          push_cast
          gcongr
          linarith

/-- Integer version of `norm_add_nat_mul_le`, given one-step bounds in both directions. -/
lemma norm_add_int_mul_le {f : ℂ → ℂ} {ω : ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hplus : ∀ z, ‖f (z + ω)‖ ≤ Real.exp (A * (1 + ‖z‖)) * ‖f z‖)
    (hminus : ∀ z, ‖f (z - ω)‖ ≤ Real.exp (A * (1 + ‖z‖)) * ‖f z‖) (m : ℤ) (z : ℂ) :
    ‖f (z + m * ω)‖ ≤ Real.exp (A * m.natAbs * (1 + ‖z‖ + m.natAbs * ‖ω‖)) * ‖f z‖ := by
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm]
    simpa using norm_add_nat_mul_le hA hplus m.natAbs z
  · have hminus' : ∀ z, ‖f (z + -ω)‖ ≤ Real.exp (A * (1 + ‖z‖)) * ‖f z‖ := by
      simpa [← sub_eq_add_neg] using hminus
    have := norm_add_nat_mul_le hA hminus' m.natAbs z
    rw [norm_neg] at this
    have hc : (m : ℂ) = -(m.natAbs : ℂ) := by
      rw [show (m : ℂ) = ((-(m.natAbs : ℤ) : ℤ) : ℂ) from congrArg _ hm, Int.cast_neg,
        Int.cast_natCast]
    have e : z + (m : ℂ) * ω = z + (m.natAbs : ℂ) * -ω := by rw [hc]; ring
    rw [e]
    exact this

/-! ### Decomposition of a point modulo the lattice -/

variable (L : PeriodPair)

/-- Every `z` is `x + m ω₁ + n ω₂` with `‖x‖ ≤ ‖ω₁‖ + ‖ω₂‖` and `|m|, |n| ≤ B (1 + ‖z‖)`. -/
lemma exists_decomp : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ∃ m n : ℤ,
    ‖z - m * L.ω₁ - n * L.ω₂‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ ∧
    (m.natAbs : ℝ) ≤ B * (1 + ‖z‖) ∧ (n.natAbs : ℝ) ≤ B * (1 + ‖z‖) := by
  let c : Fin 2 → (ℂ →L[ℝ] ℝ) := fun i ↦ LinearMap.toContinuousLinearMap (L.basis.coord i)
  refine ⟨‖c 0‖ + ‖c 1‖ + 1, by positivity, fun z ↦ ?_⟩
  set a := L.basis.repr z 0
  set b := L.basis.repr z 1
  have hz : z = (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ := by
    conv_lhs => rw [← L.basis.sum_repr z]
    simp [Fin.sum_univ_two, a, b, Complex.real_smul]
  have ha : |a| ≤ ‖c 0‖ * ‖z‖ := by
    have := (c 0).le_opNorm z
    simpa [c, a, Real.norm_eq_abs] using this
  have hb : |b| ≤ ‖c 1‖ * ‖z‖ := by
    have := (c 1).le_opNorm z
    simpa [c, b, Real.norm_eq_abs] using this
  have hfl : ∀ t : ℝ, ((⌊t⌋).natAbs : ℝ) ≤ |t| + 1 := by
    intro t
    rw [Nat.cast_natAbs, Int.cast_abs]
    have h1 := Int.floor_le t
    have h2 := Int.sub_one_lt_floor t
    rw [abs_le]
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  refine ⟨⌊a⌋, ⌊b⌋, ?_, ?_, ?_⟩
  · have hx : z - (⌊a⌋ : ℤ) * L.ω₁ - (⌊b⌋ : ℤ) * L.ω₂ =
        ((Int.fract a : ℝ) : ℂ) * L.ω₁ + ((Int.fract b : ℝ) : ℂ) * L.ω₂ := by
      rw [hz]; simp only [Int.fract]; push_cast; ring
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg a), abs_of_nonneg (Int.fract_nonneg b)]
    have := Int.fract_lt_one a
    have := Int.fract_lt_one b
    have := Int.fract_nonneg a
    have := Int.fract_nonneg b
    nlinarith [norm_nonneg L.ω₁, norm_nonneg L.ω₂]
  · refine (hfl a).trans ?_
    have : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [norm_nonneg (c 0), norm_nonneg (c 1)]
  · refine (hfl b).trans ?_
    have : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [norm_nonneg (c 0), norm_nonneg (c 1)]

/-! ### One-step bounds for `σ` -/

lemma norm_exp_le (w : ℂ) : ‖exp w‖ ≤ Real.exp ‖w‖ := Complex.norm_exp_le_exp_norm w

/-- The one-step constant for `ω` with `ω/2 ∉ Λ`. -/
lemma norm_sigma_add_le {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    ‖sigma L (z + ω)‖ ≤ Real.exp (‖eta L ω‖ * (1 + ‖ω‖) * (1 + ‖z‖)) * ‖sigma L z‖ := by
  rw [sigma_add_of_half_notMem L hω hω2, norm_mul, norm_neg]
  gcongr
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul]
  have h1 : ‖z + ω / 2‖ ≤ ‖z‖ + ‖ω‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg ω]
  have h2 : ‖z‖ + ‖ω‖ ≤ (1 + ‖ω‖) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg z, norm_nonneg ω]
  calc ‖eta L ω‖ * ‖z + ω / 2‖ ≤ ‖eta L ω‖ * ((1 + ‖ω‖) * (1 + ‖z‖)) := by
        gcongr; exact h1.trans h2
    _ = _ := by ring

lemma norm_sigma_sub_le {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    ‖sigma L (z - ω)‖ ≤ Real.exp (‖eta L ω‖ * (1 + ‖ω‖) * (1 + ‖z‖)) * ‖sigma L z‖ := by
  rw [sigma_sub_of_half_notMem L hω hω2, norm_mul, norm_neg]
  gcongr
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_neg, norm_mul]
  have h1 : ‖z - ω / 2‖ ≤ ‖z‖ + ‖ω‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg ω]
  have h2 : ‖z‖ + ‖ω‖ ≤ (1 + ‖ω‖) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg z, norm_nonneg ω]
  calc ‖eta L ω‖ * ‖z - ω / 2‖ ≤ ‖eta L ω‖ * ((1 + ‖ω‖) * (1 + ‖z‖)) := by
        gcongr; exact h1.trans h2
    _ = _ := by ring

/-! ### The growth bound -/

/-- **`σ` has order at most two**: `‖σ(z)‖ ≤ exp (C (1 + ‖z‖)²)`. -/
theorem growthLE_sigma : GrowthLE 2 (sigma L) := by
  obtain ⟨B, hB, hdec⟩ := exists_decomp L
  set R := ‖L.ω₁‖ + ‖L.ω₂‖
  set P := ‖L.ω₁‖ + ‖L.ω₂‖
  set A := ‖eta L L.ω₁‖ * (1 + ‖L.ω₁‖) + ‖eta L L.ω₂‖ * (1 + ‖L.ω₂‖)
  have hA : 0 ≤ A := by positivity
  have hP : 0 ≤ P := by positivity
  -- one-step bounds with the common constant `A`
  have step : ∀ (ω : ℂ), ω ∈ L.lattice → ω / 2 ∉ L.lattice → ‖eta L ω‖ * (1 + ‖ω‖) ≤ A →
      ∀ m : ℤ, ∀ z, ‖sigma L (z + m * ω)‖ ≤
        Real.exp (A * m.natAbs * (1 + ‖z‖ + m.natAbs * ‖ω‖)) * ‖sigma L z‖ := by
    intro ω hω hω2 hle
    refine norm_add_int_mul_le hA (fun z ↦ (norm_sigma_add_le L hω hω2 z).trans ?_)
      (fun z ↦ (norm_sigma_sub_le L hω hω2 z).trans ?_)
    all_goals gcongr
  have step₁ := step L.ω₁ L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
    (le_add_of_nonneg_right (by positivity))
  have step₂ := step L.ω₂ L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice
    (le_add_of_nonneg_left (by positivity))
  -- bound on the fundamental region
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (differentiable_sigma L).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by positivity)))
  refine growthLE_two_of (A * B * (1 + R + 2 * B * P) + A * B * (1 + R + B * P) + M) fun z ↦ ?_
  obtain ⟨m, n, hx, hm, hn⟩ := hdec z
  set x := z - m * L.ω₁ - n * L.ω₂
  set T := 1 + ‖z‖
  have hT : 1 ≤ T := by simp [T]
  have hxM : ‖sigma L x‖ ≤ M := hM x (by simpa using hx)
  have hz : z = (x + m * L.ω₁) + n * L.ω₂ := by simp only [x]; ring
  have hxm : ‖x + m * L.ω₁‖ ≤ R + B * T * P := by
    refine (norm_add_le _ _).trans ?_
    have hcast : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [norm_mul, Complex.norm_intCast, hcast]
    have : ‖L.ω₁‖ ≤ P := le_add_of_nonneg_right (norm_nonneg _)
    have := mul_le_mul hm this (norm_nonneg _) (by positivity)
    linarith
  have hω₂ : ‖L.ω₂‖ ≤ P := le_add_of_nonneg_left (norm_nonneg _)
  have hω₁ : ‖L.ω₁‖ ≤ P := le_add_of_nonneg_right (norm_nonneg _)
  -- exponents
  have E2 : A * n.natAbs * (1 + ‖x + m * L.ω₁‖ + n.natAbs * ‖L.ω₂‖) ≤
      A * B * (1 + R + 2 * B * P) * T ^ 2 := by
    have h1 : (1 + ‖x + m * L.ω₁‖ + n.natAbs * ‖L.ω₂‖) ≤ (1 + R + 2 * B * P) * T := by
      have := mul_le_mul hn hω₂ (norm_nonneg _) (by positivity)
      have hRP : 0 ≤ 1 + R := by positivity
      nlinarith
    calc A * n.natAbs * (1 + ‖x + m * L.ω₁‖ + n.natAbs * ‖L.ω₂‖)
        ≤ A * (B * T) * ((1 + R + 2 * B * P) * T) := by
          gcongr
      _ = A * B * (1 + R + 2 * B * P) * T ^ 2 := by ring
  have E1 : A * m.natAbs * (1 + ‖x‖ + m.natAbs * ‖L.ω₁‖) ≤
      A * B * (1 + R + B * P) * T ^ 2 := by
    have h1 : (1 + ‖x‖ + m.natAbs * ‖L.ω₁‖) ≤ (1 + R + B * P) * T := by
      have := mul_le_mul hm hω₁ (norm_nonneg _) (by positivity)
      have hRP : 0 ≤ 1 + R := by positivity
      nlinarith
    calc A * m.natAbs * (1 + ‖x‖ + m.natAbs * ‖L.ω₁‖)
        ≤ A * (B * T) * ((1 + R + B * P) * T) := by
          gcongr
      _ = A * B * (1 + R + B * P) * T ^ 2 := by ring
  have E0 : M ≤ Real.exp (M * T ^ 2) := by
    have := Real.add_one_le_exp (M * T ^ 2)
    have : M ≤ M * T ^ 2 := le_mul_of_one_le_right hM0 (one_le_pow₀ hT)
    linarith
  rw [hz]
  calc ‖sigma L (x + m * L.ω₁ + n * L.ω₂)‖
      ≤ Real.exp (A * n.natAbs * (1 + ‖x + m * L.ω₁‖ + n.natAbs * ‖L.ω₂‖)) *
          ‖sigma L (x + m * L.ω₁)‖ := step₂ n _
    _ ≤ Real.exp (A * n.natAbs * (1 + ‖x + m * L.ω₁‖ + n.natAbs * ‖L.ω₂‖)) *
          (Real.exp (A * m.natAbs * (1 + ‖x‖ + m.natAbs * ‖L.ω₁‖)) * ‖sigma L x‖) := by
        gcongr; exact step₁ m x
    _ ≤ Real.exp (A * B * (1 + R + 2 * B * P) * T ^ 2) *
          (Real.exp (A * B * (1 + R + B * P) * T ^ 2) * Real.exp (M * T ^ 2)) := by
        gcongr
        exact hxM.trans E0
    _ = Real.exp ((A * B * (1 + R + 2 * B * P) + A * B * (1 + R + B * P) + M) * T ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem growthLE_deriv_sigma : GrowthLE 2 (deriv (sigma L)) :=
  growthLE_deriv (differentiable_sigma L) (growthLE_sigma L)

theorem growthLE_deriv_deriv_sigma : GrowthLE 2 (deriv (deriv (sigma L))) :=
  growthLE_deriv_deriv (differentiable_sigma L) (growthLE_sigma L)

theorem growthLE_deriv_deriv_deriv_sigma : GrowthLE 2 (deriv (deriv (deriv (sigma L)))) :=
  growthLE_deriv_deriv_deriv (differentiable_sigma L) (growthLE_sigma L)

end LSG.Weierstrass

end FileBody
end Candidate6

section Candidate7

-- LSG/Weierstrass/OrderTwo.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# `℘` and `℘'` as quotients of entire functions of order two

From `ζ = σ'/σ` and `ζ' = -℘` off the lattice:
* `℘ = (σ'² - σσ'')/σ² = σ(σ'² - σσ'')/σ³`,
* `℘' = -(2σ'³ - 3σσ'σ'' + σ²σ''')/σ³`.

Together with the order-two growth of `σ, σ', σ'', σ'''` this proves
`LSG.WeierstrassOrderTwo L` with `h = σ³`.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

lemma differentiable_deriv_sigma : Differentiable ℂ (deriv (sigma L)) :=
  (differentiable_sigma L).deriv

lemma differentiable_deriv_deriv_sigma : Differentiable ℂ (deriv (deriv (sigma L))) :=
  (differentiable_sigma L).deriv.deriv

lemma differentiable_deriv_deriv_deriv_sigma :
    Differentiable ℂ (deriv (deriv (deriv (sigma L)))) :=
  (differentiable_sigma L).deriv.deriv.deriv

/-- `ζ = σ'/σ` in a neighbourhood of any non-lattice point. -/
lemma zeta_eventuallyEq {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L =ᶠ[𝓝 z] fun w ↦ deriv (sigma L) w / sigma L w :=
  Filter.eventually_of_mem ((isOpen_compl_coe_lattice L).mem_nhds hz) fun w hw ↦ by
    change zeta L w = deriv (sigma L) w / sigma L w
    rw [deriv_sigma L hw, mul_div_cancel_right₀ _ (sigma_ne_zero L hw)]

/-- `℘ = (σ'² - σσ'')/σ²` off the lattice. -/
lemma weierstrassP_eq_sigma {z : ℂ} (hz : z ∉ L.lattice) :
    ℘[L] z = (deriv (sigma L) z * deriv (sigma L) z - sigma L z * deriv (deriv (sigma L)) z) /
      (sigma L z * sigma L z) := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := (differentiable_deriv_sigma L z).hasDerivAt
  have hq := (h1.div h0 hs).congr_of_eventuallyEq (zeta_eventuallyEq L hz)
  have := (hasDerivAt_zeta L hz).unique hq
  rw [neg_eq_iff_eq_neg] at this
  rw [this]
  field_simp
  ring

/-- `℘ = σ(σ'² - σσ'')/σ³` off the lattice. -/
lemma weierstrassP_eq_sigma_cube {z : ℂ} (hz : z ∉ L.lattice) :
    ℘[L] z = sigma L z * (deriv (sigma L) z ^ 2 - sigma L z * deriv (deriv (sigma L)) z) /
      sigma L z ^ 3 := by
  have hs := sigma_ne_zero L hz
  rw [weierstrassP_eq_sigma L hz]
  field_simp

/-- `℘' = -(2σ'³ - 3σσ'σ'' + σ²σ''')/σ³` off the lattice. -/
lemma derivWeierstrassP_eq_sigma_cube {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = -(2 * deriv (sigma L) z ^ 3 -
        3 * sigma L z * deriv (sigma L) z * deriv (deriv (sigma L)) z +
        sigma L z ^ 2 * deriv (deriv (deriv (sigma L))) z) / sigma L z ^ 3 := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := (differentiable_deriv_sigma L z).hasDerivAt
  have h2 := (differentiable_deriv_deriv_sigma L z).hasDerivAt
  have hq := ((h1.mul h1).sub (h0.mul h2)).div (h0.mul h0) (mul_ne_zero hs hs)
  have heq : ℘[L] =ᶠ[𝓝 z] fun w ↦ (deriv (sigma L) w * deriv (sigma L) w -
      sigma L w * deriv (deriv (sigma L)) w) / (sigma L w * sigma L w) :=
    Filter.eventually_of_mem ((isOpen_compl_coe_lattice L).mem_nhds hz) fun w hw ↦
      weierstrassP_eq_sigma L hw
  have hP := hq.congr_of_eventuallyEq heq
  rw [← L.deriv_weierstrassP, hP.deriv]
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- **`℘` and `℘'` are quotients of entire functions of order `≤ 2`** with the common
denominator `σ³`, which vanishes exactly on the lattice. -/
theorem weierstrassOrderTwo : LSG.WeierstrassOrderTwo L := by
  set s0 := sigma L
  set s1 := deriv (sigma L)
  set s2 := deriv (deriv (sigma L))
  set s3 := deriv (deriv (deriv (sigma L)))
  have d0 : Differentiable ℂ s0 := differentiable_sigma L
  have d1 : Differentiable ℂ s1 := differentiable_deriv_sigma L
  have d2 : Differentiable ℂ s2 := differentiable_deriv_deriv_sigma L
  have d3 : Differentiable ℂ s3 := differentiable_deriv_deriv_deriv_sigma L
  have g0 : GrowthLE 2 s0 := growthLE_sigma L
  have g1 : GrowthLE 2 s1 := growthLE_deriv_sigma L
  have g2 : GrowthLE 2 s2 := growthLE_deriv_deriv_sigma L
  have g3 : GrowthLE 2 s3 := growthLE_deriv_deriv_deriv_sigma L
  refine ⟨fun z ↦ s0 z ^ 3, fun z ↦ s0 z * (s1 z ^ 2 - s0 z * s2 z),
    fun z ↦ -(2 * s1 z ^ 3 - 3 * s0 z * s1 z * s2 z + s0 z ^ 2 * s3 z),
    d0.pow 3, d0.mul ((d1.pow 2).sub (d0.mul d2)),
    ((((d1.pow 3).const_mul 2).sub (((d0.const_mul 3).mul d1).mul d2)).add
      ((d0.pow 2).mul d3)).neg, growthLE_pow g0 3, ?_, ?_, ?_, ?_⟩
  · exact growthLE_mul g0 (growthLE_sub (growthLE_pow g1 2) (growthLE_mul g0 g2))
  · refine growthLE_neg (growthLE_add (growthLE_sub (growthLE_const_mul 2 (growthLE_pow g1 3)) ?_)
      (growthLE_mul (growthLE_pow g0 2) g3))
    exact growthLE_congr (growthLE_const_mul 3 (growthLE_mul (growthLE_mul g0 g1) g2))
      fun z ↦ by ring
  · intro z
    rw [pow_eq_zero_iff (by norm_num)]
    exact sigma_eq_zero_iff L
  · intro z hz
    exact ⟨weierstrassP_eq_sigma_cube L hz, by rw [derivWeierstrassP_eq_sigma_cube L hz, neg_div]⟩

end LSG.Weierstrass

end FileBody
end Candidate7

section Candidate8

-- LSG/Weierstrass/ZetaQuasiPeriod.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `ζ` at every point

`zeta_add_eta` proves `ζ(z + ω) = ζ(z) + η(ω)` off the lattice. Here we extend it to all `z`,
including the lattice points, where Lean's junk value of the series is the regular part
`lim_{w → l} (ζ(w) - 1/(w - l))`. The tool is `zetaExcept l₀`, the `ζ`-series with the
`l₀`-term removed, which is holomorphic at `l₀`.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

/-- The `ζ`-series with the `l₀`-term removed. -/
def zetaExcept (l₀ : L.lattice) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l = l₀ then 0 else zetaSummand l z

lemma hasSumLocallyUniformly_zetaExcept (l₀ : L.lattice) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ if l = l₀ then 0 else zetaSummand l z)
      (zetaExcept L l₀) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    _ (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zetaSummand_bound r hr s hs l h

lemma zeta_eq_zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zeta L z = zetaExcept L l₀ z + zetaSummand l₀ z := by
  have h := ((hasSumLocallyUniformly_zetaExcept L l₀).hasSum (x := z)).add
    (hasSum_ite_eq l₀ (zetaSummand l₀ z))
  refine (hasSum_zeta L z).unique ?_
  convert h using 1
  funext l
  by_cases hl : l = l₀
  · simp [hl]
  · simp [hl]

lemma continuousAt_zetaExcept (l₀ : L.lattice) : ContinuousAt (zetaExcept L l₀) l₀ := by
  have hU : IsOpen (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
  have hd : DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
    refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) hU
    intro x hx
    split_ifs with hl
    · exact differentiableWithinAt_const _
    · have hxl : x - l ≠ 0 := by
        intro e
        have hxe : x = l := sub_eq_zero.mp e
        apply hx
        refine ⟨hxe ▸ l.2, ?_⟩
        rw [Set.mem_singleton_iff, hxe]
        exact fun h' ↦ hl (Subtype.ext h')
      exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
  exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt

/-- **Quasi-periodicity of `ζ`** at every point (including lattice points, with Lean's junk
values): `ζ(z + ω) = ζ(z) + η(ω)` for `ω ∈ Λ`. -/
theorem zeta_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  by_cases hz : z ∉ L.lattice
  · exact zeta_add_eta L hω hz
  replace hz := not_not.mp hz
  set l₀ : L.lattice := ⟨z, hz⟩
  set l₁ : L.lattice := ⟨z + ω, add_mem hz hω⟩
  let G : ℂ → ℂ := fun w ↦ zetaExcept L l₁ (w + ω) - zetaExcept L l₀ w +
    (1 / (z + ω) + (w + ω) / (z + ω) ^ 2 - 1 / z - w / z ^ 2) - eta L ω
  have hG : ∀ w, zeta L (w + ω) - zeta L w - eta L ω = G w := by
    intro w
    rw [zeta_eq_zetaExcept_add L l₁ (w + ω), zeta_eq_zetaExcept_add L l₀ w]
    simp only [G, zetaSummand, l₀, l₁]
    rw [show w + ω - (z + ω) = w - z by ring]
    ring
  have hc : ContinuousAt G z := by
    have h1 : ContinuousAt (fun w ↦ zetaExcept L l₁ (w + ω)) z :=
      (continuousAt_zetaExcept L l₁).comp (f := fun w ↦ w + ω) (continuousAt_id.add_const ω)
    have h2 : ContinuousAt (zetaExcept L l₀) z := continuousAt_zetaExcept L l₀
    exact ((h1.sub h2).add (by fun_prop)).sub continuousAt_const
  have hev : G =ᶠ[𝓝[≠] z] fun _ ↦ 0 := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds z
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz
    have hw' : w ∉ L.lattice := fun h ↦ hw ⟨h, hwz⟩
    rw [← hG, zeta_add_eta L hω hw']
    ring
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 (G z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : G z = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have := hG z
  rw [h0] at this
  linear_combination this

end LSG.Weierstrass

end FileBody
end Candidate8

section Candidate9

-- LSG/Weierstrass/RectInv.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The boundary integral of `1/z` over a rectangle centred at `0`

`LSG.Weierstrass.rectIntegral F z w` is the (counterclockwise) boundary integral of `F` over the
rectangle with opposite corners `z, w`, in the form used by Mathlib's Cauchy–Goursat theorem
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.

* `LSG.Weierstrass.rectIntegral_inv`: for `a, b > 0`, the boundary integral of `z⁻¹` over
  `[-a, a] × [-b, b]` is `2πi`. Proof: explicit antiderivatives (branches of `log`) on the four
  sides, then `arg`-bookkeeping.
-/

open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval

noncomputable section FileBody

namespace LSG.Weierstrass

/-- The counterclockwise boundary integral of `F` over the rectangle with corners `z`, `w`
(Mathlib's normalisation). -/
def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))

/-- Cauchy–Goursat on a rectangle, in terms of `rectIntegral`. -/
lemma rectIntegral_eq_zero {F : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H

lemma intervalIntegrable_comp {F : ℂ → ℂ} {s t : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ x ∈ [[s, t]], ContinuousAt F (g x)) :
    IntervalIntegrable (fun x => F (g x)) volume s t :=
  ContinuousOn.intervalIntegrable fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt

/-- Additivity of `rectIntegral`, given continuity on the four sides. -/
lemma rectIntegral_add {F₁ F₂ : ℂ → ℂ} {z w : ℂ}
    (h₁ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₁ p)
    (h₂ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₂ p) :
    rectIntegral (fun p => F₁ p + F₂ p) z w = rectIntegral F₁ z w + rectIntegral F₂ z w := by
  have hz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hz' : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hor : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume z.re w.re := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) ?_
    intro x hx
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hx, hz]) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hx, hw]) (by simp)
  have ver : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume z.im w.im := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop) ?_
    intro y hy
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hy, hz']) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hy, hw']) (by simp)
  unfold rectIntegral
  rw [integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
  simp only [smul_add]
  ring

/-! ### Antiderivatives -/

lemma hasDerivAt_log_line {c d : ℂ} {x : ℝ} (h : c + x * d ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => log (c + t * d)) ((c + x * d)⁻¹ * d) x := by
  have h1 : HasDerivAt (fun w : ℂ => log (c + w * d)) ((c + x * d)⁻¹ * d) (x : ℂ) := by
    have := (hasDerivAt_log h).comp (x : ℂ) (((hasDerivAt_id (x : ℂ)).mul_const d).const_add c)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

lemma integral_inv_line {c d : ℂ} {s t : ℝ} (hd : d ≠ 0)
    (h : ∀ x ∈ [[s, t]], c + x * d ∈ slitPlane) :
    ∫ x : ℝ in s..t, (c + x * d)⁻¹ = d⁻¹ * (log (c + t * d) - log (c + s * d)) := by
  have hcont : ∀ x ∈ [[s, t]], c + x * d ≠ 0 := fun x hx => slitPlane_ne_zero (h x hx)
  have := integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_log_line (h x hx))
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => (c + x * d)⁻¹ * d) (by
      refine ContinuousOn.mul ?_ continuousOn_const
      exact ContinuousOn.inv₀ (by fun_prop) hcont))
  rw [intervalIntegral.integral_mul_const] at this
  rw [← this, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The boundary integral of `z⁻¹` over `[-a, a] × [-b, b]` is `2πi`. -/
theorem rectIntegral_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectIntegral (fun z => z⁻¹) ⟨-a, -b⟩ ⟨a, b⟩ = 2 * π * I := by
  unfold rectIntegral
  simp only
  -- bottom and top: `c + x * 1` with `c = ± b i`
  have hB : ∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      log (((-b : ℝ) : ℂ) * I + a) - log (((-b : ℝ) : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := ((-b : ℝ) : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hT : ∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      log ((b : ℂ) * I + a) - log ((b : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := (b : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hR : ∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + b * I) - log ((a : ℂ) + (-b : ℝ) * I)) :=
    integral_inv_line I_ne_zero (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
  have hL : ∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + (-b : ℝ) * I) - log ((a : ℂ) + b * I)) := by
    have := integral_inv_line (c := (a : ℂ)) (d := -I) (s := -b) (t := b) (neg_ne_zero.mpr I_ne_zero)
      (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
    have e : ∀ y : ℝ, (((-a : ℝ) : ℂ) + y * I)⁻¹ = -((a : ℂ) + y * -I)⁻¹ := by
      intro y; rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [e, intervalIntegral.integral_neg, this]
    push_cast
    rw [inv_neg]
    ring_nf
  rw [hB, hT, hR, hL]
  -- now the `arg` bookkeeping, with `p = a + b i`
  set p : ℂ := (a : ℂ) + b * I with hp
  have hpre : p.re = a := by simp [hp]
  have hpim : p.im = b := by simp [hp]
  have e1 : ((-b : ℝ) : ℂ) * I + a = conj p := by
    apply Complex.ext <;> simp [hp]
  have e2 : ((-b : ℝ) : ℂ) * I + (-a : ℝ) = -p := by
    apply Complex.ext <;> simp [hp]
  have e3 : (b : ℂ) * I + a = p := by rw [hp]; ring
  have e4 : (b : ℂ) * I + (-a : ℝ) = -conj p := by
    apply Complex.ext <;> simp [hp]
  have e5 : (a : ℂ) + (-b : ℝ) * I = conj p := by
    apply Complex.ext <;> simp [hp]
  rw [e1, e2, e3, e4, e5]
  have hargp : arg p ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2, hpim]
  have harg1 : arg (conj p) = -arg p := by rw [arg_conj, ite_eq_right_iff.mpr (fun h => absurd h hargp)]
  have harg2 : arg (-p) = arg p - π := arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
  have harg3 : arg (-conj p) = -arg p + π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim, hb]), harg1]
  have hn1 : ‖conj p‖ = ‖p‖ := Complex.norm_conj p
  have hn2 : ‖-p‖ = ‖p‖ := norm_neg p
  have hn3 : ‖-conj p‖ = ‖p‖ := by rw [norm_neg, hn1]
  have key : log (-conj p) - log (-p) + log p - log (conj p) = 2 * π * I := by
    apply Complex.ext
    · simp only [sub_re, add_re, log_re, hn1, hn2, hn3]
      simp
    · simp only [sub_im, add_im, log_im, harg1, harg2, harg3]
      simp
      ring
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  linear_combination key

end LSG.Weierstrass

end FileBody
end Candidate9

section Candidate10

-- LSG/Weierstrass/Legendre.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Legendre's relation

For a period pair `L` with quasi-periods `η₁ = η(ω₁)`, `η₂ = η(ω₂)`:

  `η₁ ω₂ - η₂ ω₁ = 2πi`   if `Im (ω₂/ω₁) > 0`,   and `= -2πi` if `Im (ω₂/ω₁) < 0`.

(Mathlib's `PeriodPair` carries no orientation assumption.)

## Proof
Let `(α, β)` be a basis of `Λ` with `τ = β/α` in the upper half-plane. The function
`f(z) = α ζ(αz) - α η(α) z` is `1`-periodic, satisfies `f(z + τ) = f(z) + c` with
`c = α η(β) - η(α) β`, and `f(z) = G(z) + 1/z` with `G` holomorphic near the closed rectangle
`R = [-1/2, 1/2] × [-Im τ/2, Im τ/2]` (`G` is built from the `ζ`-series with the `0`-term removed).
On `∂R`: the vertical sides cancel by periodicity, and the top side is the bottom side shifted by
`τ` (up to a horizontal translation, harmless by periodicity), so `∮_{∂R} f = -c`. On the other hand
`∮ G = 0` (Cauchy–Goursat on a rectangle) and `∮ 1/z = 2πi` (`rectIntegral_inv`). Only rectangle
integrals appear; no residue theorem or parallelogram contour is needed.
-/

open Module Filter Complex MeasureTheory intervalIntegral Set
open scoped Topology Real Interval

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

lemma differentiableOn_zetaExcept (l₀ : L.lattice) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  intro x hx
  split_ifs with hl
  · exact differentiableWithinAt_const _
  · have hxl : x - l ≠ 0 := by
      intro e
      have hxe : x = l := sub_eq_zero.mp e
      apply hx
      refine ⟨hxe ▸ l.2, ?_⟩
      rw [Set.mem_singleton_iff, hxe]
      exact fun h' ↦ hl (Subtype.ext h')
    exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt

lemma differentiableAt_zetaExcept_zero {w : ℂ} (hw : w ∉ L.lattice ∨ w = 0) :
    DifferentiableAt ℂ (zetaExcept L 0) w := by
  refine (differentiableOn_zetaExcept L 0 w ?_).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds ?_) <;>
  · rintro ⟨h1, h2⟩
    rcases hw with hw | hw
    · exact hw h1
    · exact h2 (by simp [hw])

/-- `ζ(w) = ζ₀(w) + 1/w` for every `w`, where `ζ₀` is the series without the `0`-term. -/
lemma zeta_eq_zetaExcept_zero_add (w : ℂ) : zeta L w = zetaExcept L 0 w + w⁻¹ := by
  rw [zeta_eq_zetaExcept_add L 0 w]
  simp [zetaSummand]

/-- **Legendre's relation** for a basis `(α, β)` of the lattice with `Im (β/α) > 0`. -/
theorem legendre_of_basis {α β : ℂ} (hα : α ∈ L.lattice) (hβ : β ∈ L.lattice)
    (hspan : ∀ l ∈ L.lattice, ∃ m n : ℤ, l = m * α + n * β) (him : 0 < (β / α).im) :
    eta L α * β - eta L β * α = 2 * π * I := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at him
  set τ := β / α with hτ
  set b := τ.im / 2 with hb_def
  have hb : 0 < b := by positivity
  have hατ : α * τ = β := by rw [hτ]; field_simp
  set c := α * eta L β - eta L α * β with hc
  set f : ℂ → ℂ := fun z => α * zeta L (α * z) - α * eta L α * z with hf
  set G : ℂ → ℂ := fun z => α * zetaExcept L 0 (α * z) - α * eta L α * z with hG
  have hfG : f = fun z => G z + z⁻¹ := by
    funext z
    simp only [hf, hG]
    rw [zeta_eq_zetaExcept_zero_add, mul_inv, mul_add, mul_inv_cancel_left₀ hα0]
    ring
  have hf1 : ∀ z, f (z + 1) = f z := by
    intro z
    simp only [hf]
    rw [mul_add, mul_one, zeta_add L hα]
    ring
  have hfτ : ∀ z, f (z + τ) = f z + c := by
    intro z
    simp only [hf, hc]
    rw [mul_add, hατ, zeta_add L hβ, mul_add (α * eta L α), ← hατ]
    ring
  -- the lattice points `α z` with `z` in the closed rectangle
  have hmem : ∀ z : ℂ, α * z ∈ L.lattice → ∃ m n : ℤ, z = m + n * τ := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := hspan _ hz
    refine ⟨m, n, ?_⟩
    rw [hτ]
    field_simp
    linear_combination hmn
  have hpole : ∀ z : ℂ, z.re ∈ Icc (-1/2 : ℝ) (1/2) → z.im ∈ Icc (-b) b →
      α * z ∈ L.lattice → z = 0 := by
    intro z hre him' hz
    obtain ⟨m, n, rfl⟩ := hmem z hz
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at him'
    have hn : n = 0 := by
      have h1 : (n : ℝ) * (2 * b) ≤ b := him'.2
      have h2 : -b ≤ (n : ℝ) * (2 * b) := him'.1
      have h3 : (n : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    have hr : ((m : ℂ) + ((0 : ℤ) : ℂ) * τ).re = m := by simp
    rw [hr] at hre
    have hm : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hre.2]
      have h4 : (-1 : ℝ) < m := by linarith [hre.1]
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    subst hm
    simp
  -- the horizontal lines `Im z = ± b` avoid the poles
  have hline : ∀ z : ℂ, (z.im = -b ∨ z.im = b) → α * z ∉ L.lattice := by
    intro z hz hzm
    obtain ⟨m, n, rfl⟩ := hmem z hzm
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at hz
    rcases hz with hz | hz
    · have : (n : ℝ) * 2 = -1 := by nlinarith
      have : n * 2 = -1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) * 2 = 1 := by nlinarith
      have : n * 2 = 1 := by exact_mod_cast this
      omega
  have hfcont : ∀ z : ℂ, α * z ∉ L.lattice → ContinuousAt f z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (zeta L) (α * z) :=
      (differentiableOn_zeta L _ hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
    have : DifferentiableAt ℂ f z := by
      simp only [hf]
      fun_prop
    exact this.continuousAt
  -- `G` is holomorphic on the closed rectangle
  set z₀ : ℂ := ⟨-1/2, -b⟩
  set w₀ : ℂ := ⟨1/2, b⟩
  have hrect : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      p.re ∈ Icc (-1/2 : ℝ) (1/2) ∧ p.im ∈ Icc (-b) b := by
    intro p hp
    rw [mem_reProdIm] at hp
    simp only [z₀, w₀] at hp
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hp
    exact hp
  have hGd : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]], DifferentiableAt ℂ G p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hrect p hp
    have hz : α * p ∉ L.lattice ∨ α * p = 0 := by
      by_cases h : α * p ∈ L.lattice
      · right; rw [hpole p h1 h2 h, mul_zero]
      · left; exact h
    have := differentiableAt_zetaExcept_zero L hz
    simp only [hG]
    fun_prop
  have hGzero : rectIntegral G z₀ w₀ = 0 :=
    rectIntegral_eq_zero fun p hp => (hGd p hp).differentiableWithinAt
  -- `1/z` on the boundary
  have hinv : rectIntegral (fun z => z⁻¹) z₀ w₀ = 2 * π * I := by
    have := rectIntegral_inv (a := 1/2) (b := b) (by norm_num) hb
    convert this using 2
    simp [z₀]
    norm_num
  have hbd_ne : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      (p.re = z₀.re ∨ p.re = w₀.re ∨ p.im = z₀.im ∨ p.im = w₀.im) → p ≠ 0 := by
    rintro p - h rfl
    simp only [zero_re, zero_im, z₀, w₀] at h
    rcases h with h | h | h | h <;> linarith
  have hsplit : rectIntegral f z₀ w₀ = 2 * π * I := by
    rw [hfG, rectIntegral_add (fun p hp _ => (hGd p hp).continuousAt)
      (fun p hp hb' => continuousAt_inv₀ (hbd_ne p hp hb')), hGzero, hinv, zero_add]
  -- periodicity computation of the boundary integral of `f`
  have hver : (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * I)) =
      ∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * I) := by
    refine integral_congr fun y _ => ?_
    rw [← hf1 ((z₀.re : ℂ) + y * I)]
    congr 1
    simp only [z₀, w₀]
    push_cast
    ring
  set g : ℝ → ℂ := fun x => f (x + z₀.im * I) with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg]
    rw [← hf1 ((x : ℂ) + z₀.im * I)]
    congr 1
    push_cast
    ring
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have : ContinuousAt f ((x : ℂ) + z₀.im * I) :=
      hfcont _ (hline _ (Or.inl (by simp [z₀])))
    exact this.comp (g := f) (f := fun x : ℝ => (x : ℂ) + z₀.im * I) (by fun_prop)
  have htop : (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * I)) =
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * I)) + c := by
    have e : ∀ x : ℝ, f (x + w₀.im * I) = g (x - τ.re) + c := by
      intro x
      simp only [hg]
      rw [← hfτ]
      congr 1
      apply Complex.ext
      · simp [z₀, w₀, hb_def]
      · simp [z₀, w₀, hb_def]
        ring
    simp_rw [e]
    have hint : IntervalIntegrable (fun x => g (x - τ.re)) volume z₀.re w₀.re :=
      (hgcont.comp (continuous_sub_right τ.re)).intervalIntegrable _ _
    rw [integral_add hint _root_.intervalIntegrable_const, integral_comp_sub_right, intervalIntegral.integral_const]
    have hw : w₀.re - τ.re = (z₀.re - τ.re) + 1 := by simp [z₀, w₀]; ring
    have hw' : w₀.re = z₀.re + 1 := by simp [z₀, w₀]; norm_num
    rw [hw, hgper.intervalIntegral_add_eq (z₀.re - τ.re) z₀.re, ← hw']
    have h1 : w₀.re - z₀.re = 1 := by simp [z₀, w₀]; norm_num
    rw [h1, one_smul]
  have hper : rectIntegral f z₀ w₀ = -c := by
    unfold rectIntegral
    rw [hver, htop]
    ring
  rw [hper] at hsplit
  rw [hc] at hsplit
  linear_combination hsplit

lemma im_div_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have h1 := ω₁_ne_zero L
  set t := (L.ω₂ / L.ω₁).re
  have ht : L.ω₂ / L.ω₁ = (t : ℂ) := Complex.ext (by simp [t]) (by simp [h])
  have hω : L.ω₂ = t * L.ω₁ := by rw [← ht]; field_simp
  have := LinearIndependent.pair_iff.mp L.indep t (-1) (by
    simp only [Complex.real_smul, hω]; push_cast; ring)
  norm_num at this

/-- **Legendre's relation**, positively oriented case. -/
theorem legendre_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = 2 * π * I :=
  legendre_of_basis L L.ω₁_mem_lattice L.ω₂_mem_lattice
    (fun l hl => by obtain ⟨m, n, h⟩ := mem_lattice.mp hl; exact ⟨m, n, h.symm⟩) h

/-- **Legendre's relation**, negatively oriented case. -/
theorem legendre_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    have : L.ω₁ / L.ω₂ = (L.ω₂ / L.ω₁)⁻¹ := by rw [inv_div]
    rw [this, inv_im, neg_div]
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos h
    rw [normSq_pos]
    intro h0
    rw [h0] at h
    simp at h
  have := legendre_of_basis L L.ω₂_mem_lattice L.ω₁_mem_lattice
    (fun l hl => by
      obtain ⟨m, n, h⟩ := mem_lattice.mp hl
      exact ⟨n, m, by rw [← h]; ring⟩) h'
  linear_combination -this

/-- **Legendre's relation**: `η₁ ω₂ - η₂ ω₁ = ±2πi`, with sign `+` iff `Im (ω₂/ω₁) > 0`. -/
theorem legendre :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ =
      2 * π * I * (if 0 < (L.ω₂ / L.ω₁).im then 1 else -1) := by
  split_ifs with h
  · rw [mul_one]; exact legendre_of_im_pos L h
  · rw [legendre_of_im_neg L (lt_of_le_of_ne (not_lt.mp h) (im_div_ne_zero L))]
    ring

lemma legendre_ne_zero : eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> simp [hπ, I_ne_zero]

end LSG.Weierstrass

end FileBody
end Candidate10

section Candidate11

-- LSG/Weierstrass/Residue.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Elliptic functions with at most one simple pole are constant

This file provides the Liouville + removable singularities toolkit for elliptic functions,
without any residue theorem.

* `LSG.Weierstrass.LocBdd f s`: `f` is bounded on a punctured neighbourhood of `s`.
* `LSG.Weierstrass.Discr S`: every point has a punctured neighbourhood disjoint from `S`.
* `exists_differentiable_extension`: a function holomorphic off a discrete set `S` and bounded
  near each point of `S` agrees off `S` with an entire function (Riemann's removable singularity
  theorem, applied at every point of `S`).
* `eq_linear_of_add_sub_const`: an entire function whose `Λ`-differences are constant is linear
  (its derivative is entire and periodic, hence constant by Liouville).
* `eq_const_of_simple_pole` (**sum of residues**): an elliptic function whose only possible poles
  are simple poles at `a + Λ` is constant. Proof (the `ζ`-subtraction trick): with `r` the residue
  at `a`, `g = f - r ζ(· - a)` extends to an entire function with constant `Λ`-differences
  `-r η(ω)`, hence `g = αz + β`; so `α ω = -r η(ω)` on `Λ`, and Legendre's relation
  (`η₁ω₂ - η₂ω₁ ≠ 0`) forces `r = 0`, then `α = 0`.
-/

open Module Filter Complex Set
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

/-- `f` is bounded on a punctured neighbourhood of `s`. -/
def LocBdd (f : ℂ → ℂ) (s : ℂ) : Prop := ∃ M : ℝ, ∀ᶠ u in 𝓝[≠] s, ‖f u‖ ≤ M

/-- Every point has a punctured neighbourhood disjoint from `S`. -/
def Discr (S : Set ℂ) : Prop := ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S

/-! ### Local boundedness -/

section LocBdd

variable {f g : ℂ → ℂ} {s : ℂ}

lemma LocBdd.of_continuousAt (h : ContinuousAt f s) : LocBdd f s := by
  refine ⟨‖f s‖ + 1, nhdsWithin_le_nhds ?_⟩
  exact (h.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun u hu => le_of_lt hu

lemma LocBdd.congr (h : LocBdd f s) (hfg : ∀ᶠ u in 𝓝[≠] s, f u = g u) : LocBdd g s := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, (hM.and hfg).mono fun u hu => hu.2 ▸ hu.1⟩

lemma LocBdd.add (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u + g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_add_le _ _).trans (add_le_add hu.1 hu.2)⟩

lemma LocBdd.sub (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u - g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_sub_le _ _).trans (add_le_add hu.1 hu.2)⟩

lemma LocBdd.mul (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u * g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M 0 * max N 0, (hM.and hN).mono fun u hu => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hu.1.trans (le_max_left _ _)) (hu.2.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

lemma tendsto_sub_nhdsNE (s ω : ℂ) : Tendsto (fun u => u - ω) (𝓝[≠] (s + ω)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (continuous_sub_right ω).tendsto (s + ω)
    simp only [add_sub_cancel_right] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)

lemma tendsto_neg_nhdsNE (s : ℂ) : Tendsto (fun u => -u) (𝓝[≠] (-s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := continuous_neg.tendsto (-s)
    simp only [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)

lemma LocBdd.of_periodic {ω : ℂ} (hper : ∀ u, f (u + ω) = f u) (h : LocBdd f s) :
    LocBdd f (s + ω) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_sub_nhdsNE s ω).eventually hM).mono fun u hu => ?_⟩
  have := hper (u - ω)
  rw [sub_add_cancel] at this
  rw [this]; exact hu

lemma LocBdd.of_even (heven : ∀ u, f (-u) = f u) (h : LocBdd f s) : LocBdd f (-s) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_neg_nhdsNE s).eventually hM).mono fun u hu => ?_⟩
  have := heven u
  rwa [this] at hu

end LocBdd

/-- Two functions continuous at `u` that agree on a punctured neighbourhood agree at `u`. -/
lemma eq_of_eventuallyEq_nhdsNE {F₁ F₂ : ℂ → ℂ} {u : ℂ} (h₁ : ContinuousAt F₁ u)
    (h₂ : ContinuousAt F₂ u) (h : ∀ᶠ v in 𝓝[≠] u, F₁ v = F₂ v) : F₁ u = F₂ u :=
  tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)

/-! ### Discrete sets -/

section Discr

variable (L : PeriodPair)

lemma Discr.union {S T : Set ℂ} (hS : Discr S) (hT : Discr T) : Discr (S ∪ T) := fun x =>
  ((hS x).and (hT x)).mono fun _ hy h => h.elim hy.1 hy.2

lemma Discr.eventually_nhds {S : Set ℂ} (hS : Discr S) {x : ℂ} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S := by
  have := hS x
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with y hy
  by_cases h : y = x
  · rw [h]; exact hx
  · exact hy h

lemma Discr.exists_notMem {S : Set ℂ} (hS : Discr S) : ∃ u, u ∉ S := (hS 0).exists

/-- `{u | c u + d ∈ Λ}` is discrete for `c ≠ 0`. -/
lemma discr_affine {c : ℂ} (hc : c ≠ 0) (d : ℂ) : Discr {u | c * u + d ∈ L.lattice} := by
  intro x
  have h1 := L.compl_lattice_sdiff_singleton_mem_nhds (c * x + d)
  have h2 : Tendsto (fun u => c * u + d) (𝓝 x) (𝓝 (c * x + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto x
  filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), self_mem_nhdsWithin] with u hu hux
  intro hmem
  apply hu
  refine ⟨hmem, fun h => hux ?_⟩
  simp only [mem_singleton_iff, add_left_inj] at h ⊢
  exact mul_left_cancel₀ hc h

lemma discr_sub (a : ℂ) : Discr {u | u - a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero (-a)
  simpa [sub_eq_add_neg] using this

lemma discr_add (a : ℂ) : Discr {u | u + a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero a
  simpa using this

end Discr

/-! ### Removable singularities and Liouville -/

/-- A function holomorphic off a discrete set `S` and bounded near every point of `S` agrees
off `S` with an entire function. -/
theorem exists_differentiable_extension {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x ∉ S, F x = f x := by
  classical
  set F : ℂ → ℂ := fun x => if x ∈ S then limUnder (𝓝[≠] x) f else f x with hF
  refine ⟨F, fun x => ?_, fun x hx => by simp [hF, hx]⟩
  by_cases hx : x ∈ S
  · obtain ⟨M, hM⟩ := hb x hx
    have h := (hS x).and hM
    rw [eventually_nhdsWithin_iff] at h
    set U := {y | y ≠ x → y ∉ S ∧ ‖f y‖ ≤ M}
    have hU : U ∈ 𝓝 x := h
    have hdU : DifferentiableOn ℂ f (U \ {x}) := fun y hy =>
      (hd y (hy.1 hy.2).1).differentiableWithinAt
    have hbU : BddAbove (norm ∘ f '' (U \ {x})) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
    have hD := (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [hF, hx]
    · simp [hF, (hy hyx).1, Function.update_of_ne hyx]
  · refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [hS.eventually_nhds hx] with y hy
    simp [hF, hy]

variable (L : PeriodPair)

/-- An entire function with constant `Λ`-differences is linear. -/
theorem eq_linear_of_add_sub_const {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ ω ∈ L.lattice, ∃ c, ∀ u, F (u + ω) = F u + c) :
    ∃ α β : ℂ, ∀ u, F u = α * u + β := by
  have hd : Differentiable ℂ (deriv F) := hF.deriv
  have hper : ∀ u ω, ω ∈ L.lattice → deriv F (u + ω) = deriv F u := by
    intro u ω hω
    obtain ⟨c, hc⟩ := h ω hω
    have e : (fun v => F (v + ω)) = fun v => F v + c := funext hc
    have h1 : deriv (fun v => F (v + ω)) u = deriv F (u + ω) := deriv_comp_add_const F ω u
    rw [← h1, e, deriv_add_const]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun z w hw => hper z w hw)
  set α := deriv F 0
  have hconst : ∀ u, deriv F u = α := fun u => hd.apply_eq_apply_of_bounded hc.isBounded u 0
  refine ⟨α, F 0, fun u => ?_⟩
  have hG : Differentiable ℂ (fun v => F v - α * v) := hF.sub (differentiable_id.const_mul α)
  have hG' : ∀ v, deriv (fun v => F v - α * v) v = 0 := by
    intro v
    have : HasDerivAt (fun v => F v - α * v) (deriv F v - α * 1) v :=
      (hF v).hasDerivAt.sub ((hasDerivAt_id' v).const_mul α)
    rw [this.deriv, hconst v]
    ring
  have := is_const_of_deriv_eq_zero hG hG' u 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this

/-- **Sum of residues, one simple pole.** An elliptic function whose only possible poles are
simple poles along `a + Λ` is constant (off its singular set). -/
theorem eq_const_of_simple_pole {f : ℂ → ℂ} {S : Set ℂ} (a : ℂ) (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x)
    (hb : ∀ s ∈ S, s - a ∉ L.lattice → LocBdd f s)
    (ha : LocBdd (fun u => (u - a) * f u) a) :
    ∃ C, ∀ u ∉ S, f u = C := by
  set A : Set ℂ := {u | u - a ∈ L.lattice} with hA_def
  set S' := S ∪ A with hS'_def
  have hS' : Discr S' := hS.union (discr_sub L a)
  have hS'inv : ∀ u ∉ S', ∀ ω ∈ L.lattice, u + ω ∉ S' := by
    intro u hu ω hω h
    apply hu
    rcases h with h | h
    · left
      have := hSinv _ h (-ω) (neg_mem hω)
      rwa [add_neg_cancel_right] at this
    · right
      change u + ω - a ∈ L.lattice at h
      change u - a ∈ L.lattice
      have := sub_mem h hω
      rwa [show u + ω - a - ω = u - a by ring] at this
  -- the residue at `a`
  set h : ℂ → ℂ := fun u => (u - a) * f u with hh_def
  obtain ⟨M, hM⟩ := ha
  have hh := (hS a).and hM
  rw [eventually_nhdsWithin_iff] at hh
  set U := {y | y ≠ a → y ∉ S ∧ ‖h y‖ ≤ M}
  have hU : U ∈ 𝓝 a := hh
  have hdU : DifferentiableOn ℂ h (U \ {a}) := fun y hy =>
    ((differentiableAt_id.sub_const a).mul (hd y (hy.1 hy.2).1)).differentiableWithinAt
  have hbU : BddAbove (norm ∘ h '' (U \ {a})) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
  set r := limUnder (𝓝[≠] a) h
  set H := Function.update h a r with hH_def
  have hH : DifferentiableAt ℂ H a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
  have hdsl : ContinuousAt (dslope H a) a := continuousAt_dslope_same.mpr hH
  have hloc : ∀ u, u ≠ a → f u - r * (u - a)⁻¹ = dslope H a u := by
    intro u hu
    have hu' : u - a ≠ 0 := sub_ne_zero.mpr hu
    rw [dslope_of_ne _ hu, slope_def_field]
    simp only [hH_def, Function.update_of_ne hu, Function.update_self, hh_def]
    field_simp
  -- subtract `r ζ(· - a)`
  set g : ℂ → ℂ := fun u => f u - r * zeta L (u - a) with hg_def
  have hzc : ∀ x, x - a ∉ L.lattice → DifferentiableAt ℂ (fun u => zeta L (u - a)) x := by
    intro x hx
    have := (differentiableOn_zeta L _ hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx)
    exact this.comp x (differentiableAt_id.sub_const a)
  have hgd : ∀ x ∉ S', DifferentiableAt ℂ g x := by
    intro x hx
    have h1 : x ∉ S := fun h => hx (Or.inl h)
    have h2 : x - a ∉ L.lattice := fun h => hx (Or.inr h)
    exact (hd x h1).sub ((hzc x h2).const_mul r)
  have hgper : ∀ u ∉ S', ∀ ω ∈ L.lattice, g (u + ω) = g u + -(r * eta L ω) := by
    intro u hu ω hω
    have h1 : u ∉ S := fun h => hu (Or.inl h)
    simp only [hg_def]
    rw [hper u h1 ω hω, show u + ω - a = (u - a) + ω by ring, zeta_add L hω]
    ring
  have hga : LocBdd g a := by
    have hc : ContinuousAt (fun u => dslope H a u - r * zetaExcept L 0 (u - a)) a := by
      have h1 : ContinuousAt (fun u => zetaExcept L 0 (u - a)) a := by
        have := (differentiableAt_zetaExcept_zero L (w := a - a) (Or.inr (sub_self a))).continuousAt
        exact this.comp (f := fun u => u - a) (continuousAt_id.sub continuousAt_const)
      exact hdsl.sub (continuousAt_const.mul h1)
    refine (LocBdd.of_continuousAt hc).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hloc u hu]
    simp only [hg_def]
    rw [zeta_eq_zetaExcept_zero_add]
    ring
  have hgb : ∀ s ∈ S', LocBdd g s := by
    intro s hs
    by_cases hsa : s - a ∈ L.lattice
    · obtain ⟨M', hM'⟩ := hga
      refine ⟨M' + ‖r * eta L (s - a)‖, ?_⟩
      have h1 := (tendsto_sub_nhdsNE a (s - a)).eventually (hM'.and (hS' a))
      rw [show a + (s - a) = s by ring] at h1
      filter_upwards [h1] with u hu
      have := hgper (u - (s - a)) hu.2 (s - a) hsa
      rw [sub_add_cancel] at this
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hu.1])
    · have hsS : s ∈ S := hs.resolve_right hsa
      exact (hb s hsS hsa).sub
        (LocBdd.of_continuousAt (continuousAt_const.mul (hzc s hsa).continuousAt))
  obtain ⟨G, hGd, hGg⟩ := exists_differentiable_extension hS' hgd hgb
  have hGper : ∀ ω ∈ L.lattice, ∃ c, ∀ u, G (u + ω) = G u + c := by
    intro ω hω
    refine ⟨-(r * eta L ω), fun u => ?_⟩
    refine eq_of_eventuallyEq_nhdsNE (F₁ := fun u => G (u + ω)) (F₂ := fun u => G u + -(r * eta L ω))
      ((hGd _).continuousAt.comp (continuousAt_id.add continuousAt_const))
      ((hGd u).continuousAt.add continuousAt_const) ?_
    filter_upwards [hS' u] with v hv
    rw [hGg _ (hS'inv v hv ω hω), hGg v hv, hgper v hv ω hω]
  obtain ⟨α, β, hαβ⟩ := eq_linear_of_add_sub_const L hGd hGper
  obtain ⟨u₀, hu₀⟩ := hS'.exists_notMem
  have hαω : ∀ ω ∈ L.lattice, α * ω = -(r * eta L ω) := by
    intro ω hω
    have h1 := hgper u₀ hu₀ ω hω
    rw [← hGg _ (hS'inv u₀ hu₀ ω hω), ← hGg u₀ hu₀, hαβ, hαβ] at h1
    linear_combination h1
  have hr : r = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    have h2 := hαω _ L.ω₂_mem_lattice
    have hl := legendre_ne_zero L
    have : r * (eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁) = 0 := by
      linear_combination L.ω₂ * h1 - L.ω₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hl
  have hα : α = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    rw [hr, zero_mul, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ω₁_ne_zero L)
  have hfG : ∀ v ∉ S', f v = β := by
    intro v hv
    have := hGg v hv
    rw [hαβ, hα, zero_mul, zero_add] at this
    simp only [hg_def, hr, zero_mul, sub_zero] at this
    exact this.symm
  refine ⟨β, fun u hu => ?_⟩
  by_cases hua : u - a ∈ L.lattice
  · refine eq_of_eventuallyEq_nhdsNE (F₂ := fun _ => β) (hd u hu).continuousAt continuousAt_const ?_
    filter_upwards [hS' u] with v hv
    exact hfG v hv
  · exact hfG u (fun h => h.elim hu hua)

/-- An elliptic function bounded near each point of its (discrete) singular set is constant. -/
theorem eq_const_of_locBdd {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ C, ∀ u ∉ S, f u = C := by
  by_cases h0 : (0 : ℂ) ∈ S
  · exact eq_const_of_simple_pole L 0 hS hSinv hper hd (fun s hs _ => hb s hs)
      ((LocBdd.of_continuousAt (f := fun u => u - 0) (by fun_prop)).mul (hb 0 h0))
  · exact eq_const_of_simple_pole L 0 hS hSinv hper hd (fun s hs _ => hb s hs)
      (LocBdd.of_continuousAt (((continuous_id.sub continuous_const).continuousAt).mul
        (hd 0 h0).continuousAt))

end LSG.Weierstrass

end FileBody
end Candidate11

section Candidate12

-- LSG/Weierstrass/SigmaSign.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Quasi-periodicity of `σ` for every period

For every `ω ∈ Λ`,
`σ(z + ω) = ε(ω) · exp (η(ω) (z + ω/2)) · σ(z)`, with `ε(ω) = 1` if `ω/2 ∈ Λ` and `ε(ω) = -1`
otherwise.

The case `ω/2 ∉ Λ` is `sigma_add_of_half_notMem`. If `ω/2 ∈ Λ`, apply the formula for `ω/2`
twice (the signs cancel); the recursion terminates by strong induction on `|m| + |n|`,
`ω = m ω₁ + n ω₂`. No use of Legendre's relation is needed.

As a consequence the zeros of `σ` are simple: `σ'(ω) = ε(ω) exp (η(ω) ω/2) ≠ 0` for `ω ∈ Λ`.
-/

open Module Filter Complex
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

open scoped Classical in
/-- The sign `ε(ω)` in the quasi-periodicity of `σ`: `1` if `ω/2 ∈ Λ`, `-1` otherwise. -/
def sigmaSign (ω : ℂ) : ℂ := if ω / 2 ∈ L.lattice then 1 else -1

lemma sigmaSign_sq (ω : ℂ) : sigmaSign L ω ^ 2 = 1 := by
  unfold sigmaSign; split_ifs <;> norm_num

lemma sigmaSign_ne_zero (ω : ℂ) : sigmaSign L ω ≠ 0 := by
  unfold sigmaSign; split_ifs <;> norm_num

lemma sigmaSign_of_half_notMem {ω : ℂ} (h : ω / 2 ∉ L.lattice) : sigmaSign L ω = -1 := by
  simp [sigmaSign, h]

lemma sigmaSign_of_half_mem {ω : ℂ} (h : ω / 2 ∈ L.lattice) : sigmaSign L ω = 1 := by
  simp [sigmaSign, h]

/-- The doubling step: the formula for `ω'` implies the formula for `2ω'`. -/
lemma sigma_add_two_mul {ω' : ℂ} (hω' : ω' ∈ L.lattice)
    (ih : ∀ z, sigma L (z + ω') = sigmaSign L ω' * exp (eta L ω' * (z + ω' / 2)) * sigma L z)
    (z : ℂ) :
    sigma L (z + 2 * ω') = sigmaSign L (2 * ω') * exp (eta L (2 * ω') * (z + 2 * ω' / 2)) *
      sigma L z := by
  have h2 : (2 * ω') / 2 ∈ L.lattice := by simpa using hω'
  rw [sigmaSign_of_half_mem L h2, two_mul ω', eta_add L hω' hω',
    show z + (ω' + ω') = (z + ω') + ω' by ring, ih, ih]
  have hs := sigmaSign_sq L ω'
  have e : exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) =
      exp ((eta L ω' + eta L ω') * (z + (ω' + ω') / 2)) := by
    rw [← exp_add]; ring_nf
  linear_combination (exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) *
    sigma L z) * hs + sigma L z * e

/-- **Quasi-periodicity of `σ`.** For every `ω ∈ Λ`,
`σ(z + ω) = ε(ω) · exp (η(ω) (z + ω/2)) · σ(z)`. -/
theorem sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    sigma L (z + ω) = sigmaSign L ω * exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hω
  revert z
  induction h : m.natAbs + n.natAbs using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  intro z
  by_cases h2 : ((m : ℂ) * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice
  · obtain ⟨m', n', hmn⟩ := mem_lattice.mp h2
    -- coordinates of `ω/2` are half those of `ω`
    have hind := LinearIndependent.pair_iff.mp L.indep ((2 * m' - m : ℤ) : ℝ)
      ((2 * n' - n : ℤ) : ℝ) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination 2 * hmn)
    have hm : 2 * m' = m := by have := Int.cast_eq_zero.mp hind.1; omega
    have hn : 2 * n' = n := by have := Int.cast_eq_zero.mp hind.2; omega
    by_cases h0 : N = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp [sigmaSign]
    · have hlt : m'.natAbs + n'.natAbs < N := by omega
      have ih' := ih _ hlt m' n' (by rw [hmn]; exact h2) rfl
      have e : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * ((m' : ℂ) * L.ω₁ + n' * L.ω₂) := by
        rw [← hm, ← hn]; push_cast; ring
      rw [e]
      exact sigma_add_two_mul L (by rw [hmn]; exact h2) ih' z
  · rw [sigmaSign_of_half_notMem L h2, sigma_add_of_half_notMem L hω h2 z]
    ring

/-- `σ'(ω) = ε(ω) exp (η(ω) ω/2)` for `ω ∈ Λ`. -/
lemma deriv_sigma_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) :
    deriv (sigma L) ω = sigmaSign L ω * exp (eta L ω * (ω / 2)) := by
  have h1 : HasDerivAt (fun z ↦ sigma L (z + ω)) (deriv (sigma L) (0 + ω)) 0 :=
    (differentiable_sigma L (0 + ω)).hasDerivAt.comp_add_const 0 ω
  have hE : HasDerivAt (fun z ↦ exp (eta L ω * (z + ω / 2)))
      (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).add_const (ω / 2)).const_mul (eta L ω)).cexp
  have h2 := ((hasDerivAt_const (0 : ℂ) (sigmaSign L ω)).mul hE).mul (hasDerivAt_sigma_zero L)
  have h3 : HasDerivAt (fun z ↦ sigma L (z + ω)) (((0 * exp (eta L ω * (0 + ω / 2)) +
      sigmaSign L ω * (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1))) * sigma L 0 +
      sigmaSign L ω * exp (eta L ω * (0 + ω / 2)) * 1)) 0 := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact sigma_add L hω z
  have := h1.unique h3
  rw [zero_add] at this
  rw [this, sigma_zero, zero_add]
  ring

/-- The zeros of `σ` are simple. -/
lemma deriv_sigma_ne_zero_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) : deriv (sigma L) ω ≠ 0 := by
  rw [deriv_sigma_of_mem L hω]
  exact mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero _)

end LSG.Weierstrass

end FileBody
end Candidate12

section Candidate13

-- LSG/Weierstrass/Degree.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# `℘` has degree two

For `z ∉ Λ` the elliptic function
`F(u) = (℘(u) - ℘(z)) σ(u)² / (σ(u - z) σ(u + z))`
has no poles except possibly a simple pole along `z + Λ` (when `2z ∈ Λ`, where `σ(u-z)σ(u+z)` has
a double zero but `℘ - ℘(z)` only a known simple one). By `eq_const_of_simple_pole` it is a
constant `C`, and `C ≠ 0` since `℘` is not constant. Hence

* `sigma_identity`: `(℘(u) - ℘(z)) σ(u)² = C σ(u - z) σ(u + z)` for `u ∉ Λ`, with `C ≠ 0`;
* `weierstrassP_eq_iff`: **`℘(w) = ℘(z) ↔ w ≡ ±z (mod Λ)`** for `z, w ∉ Λ`;
* `derivWeierstrassP_eq_zero_iff`: `℘'(z) = 0 ↔ 2z ∈ Λ` for `z ∉ Λ` (differentiate the identity
  at `u = z`: `℘'(z) σ(z)² = C σ(2z)`).
-/

open Module Filter Complex Set
open scoped Topology

noncomputable section FileBody

namespace LSG.Weierstrass

open PeriodPair

variable (L : PeriodPair)

/-! ### Small facts -/

lemma sigma_eq_mul_sigmaProd (u : ℂ) : sigma L u = u * sigmaProd L u := rfl

lemma continuous_sigma : Continuous (sigma L) := (differentiable_sigma L).continuous

lemma continuous_sigmaProd : Continuous (sigmaProd L) := (differentiable_sigmaProd L).continuous

lemma differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘[L] z :=
  L.differentiableOn_weierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)

lemma continuousAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
  (differentiableAt_weierstrassP L hz).continuousAt

lemma continuousAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘'[L] z :=
  (differentiableAt_derivWeierstrassP L hz).continuousAt

lemma weierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : ℘[L] (u + ω) = ℘[L] u :=
  L.weierstrassP_add_coe u ⟨ω, hω⟩

lemma derivWeierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    ℘'[L] (u + ω) = ℘'[L] u :=
  L.derivWeierstrassP_add_coe u ⟨ω, hω⟩

/-- `℘(u) = ℘₀(u) + 1/u²`, `℘₀` the series without the `0`-term. -/
lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]

/-- `℘'(u) = ℘'₀(u) - 2/u³`. -/
lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = L.derivWeierstrassPExcept 0 u - 2 / u ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero] at this
  rw [this]
  ring

lemma continuousAt_weierstrassPExcept_zero : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  (L.analyticAt_weierstrassPExcept 0).continuousAt

lemma continuousAt_derivWeierstrassPExcept_zero : ContinuousAt (L.derivWeierstrassPExcept 0) 0 :=
  (L.analyticAt_derivWeierstrassPExcept 0).continuousAt

/-- `σ(u + ω) / σ(u)` is a nonvanishing multiplier. -/
lemma sigma_add' {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    sigma L (u + ω) = (sigmaSign L ω * exp (eta L ω * (u + ω / 2))) * sigma L u :=
  sigma_add L hω u

lemma sigmaSign_mul_exp_ne_zero (ω v : ℂ) : sigmaSign L ω * exp v ≠ 0 :=
  mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero v)

lemma exp_mul_exp_eq {e a b c : ℂ} (h : a + b = 2 * c) :
    exp (e * a) * exp (e * b) = exp (e * c) * exp (e * c) := by
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination e * h

/-- `dslope` form of a difference quotient. -/
lemma dslope_eq_div {f : ℂ → ℂ} {a u : ℂ} (hu : u ≠ a) :
    dslope f a u = (f u - f a) / (u - a) := by
  rw [dslope_of_ne _ hu, slope_def_field]

/-! ### The function `F` -/

/-- `F(u) = (℘(u) - ℘(z)) σ(u)² / (σ(u - z) σ(u + z))`. -/
def degF (z u : ℂ) : ℂ :=
  (℘[L] u - ℘[L] z) * sigma L u ^ 2 / (sigma L (u - z) * sigma L (u + z))

lemma degF_add (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    degF L z (u + ω) = degF L z u := by
  unfold degF
  rw [weierstrassP_add_mem L u hω, sigma_add' L hω u, show u + ω - z = (u - z) + ω by ring,
    sigma_add' L hω (u - z), show u + ω + z = (u + z) + ω by ring, sigma_add' L hω (u + z)]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE := exp_mul_exp_eq (e := e) (a := u - z + ω / 2) (b := u + z + ω / 2) (c := u + ω / 2)
    (by ring)
  have hK : s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  rw [show s * exp (e * (u - z + ω / 2)) * sigma L (u - z) *
      (s * exp (e * (u + z + ω / 2)) * sigma L (u + z)) =
      sigma L (u - z) * sigma L (u + z) *
        (s * s * (exp (e * (u - z + ω / 2)) * exp (e * (u + z + ω / 2)))) by ring, hE,
    show (℘[L] u - ℘[L] z) * (s * exp (e * (u + ω / 2)) * sigma L u) ^ 2 =
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 *
        (s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]

lemma degF_neg (z u : ℂ) : degF L z (-u) = degF L z u := by
  unfold degF
  rw [weierstrassP_neg, sigma_neg, show -u - z = -(u + z) by ring, sigma_neg,
    show -u + z = -(u - z) by ring, sigma_neg]
  ring

/-- The singular set `Λ ∪ (z + Λ) ∪ (-z + Λ)`. -/
def degS (z : ℂ) : Set ℂ := {u | u ∈ L.lattice ∨ u - z ∈ L.lattice ∨ u + z ∈ L.lattice}

lemma discr_degS (z : ℂ) : Discr (degS L z) := by
  have h := ((discr_add L 0).union (discr_sub L z)).union (discr_add L z)
  convert h using 1
  ext u
  simp [degS, or_assoc]

lemma degS_add {z u ω : ℂ} (hu : u ∈ degS L z) (hω : ω ∈ L.lattice) : u + ω ∈ degS L z := by
  rcases hu with h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left
    rw [show u + ω - z = (u - z) + ω by ring]; exact add_mem h hω
  · right; right
    rw [show u + ω + z = (u + z) + ω by ring]; exact add_mem h hω

lemma differentiableAt_degF {z x : ℂ} (hx : x ∉ degS L z) : DifferentiableAt ℂ (degF L z) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x + z ∉ L.lattice := fun h => hx (Or.inr (Or.inr h))
  have hP := differentiableAt_weierstrassP L h0
  have hs := differentiable_sigma L
  unfold degF
  refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
  · exact (hP.sub_const _).mul ((hs x).pow 2)
  · exact ((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.add_const z))

/-- Near `0`: `F` is bounded. -/
lemma locBdd_degF_zero {z : ℂ} (hz : z ∉ L.lattice) : LocBdd (degF L z) 0 := by
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun u => (1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd L u ^ 2 /
    (sigma L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (continuousAt_weierstrassPExcept_zero L))).sub ((continuousAt_id.pow 2).mul
        continuousAt_const)).mul ((continuous_sigmaProd L).continuousAt.pow 2)
    · exact ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hz)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [g, degF, sigma_eq_mul_sigmaProd L u, weierstrassP_eq_except_zero L u]
  congr 1
  field_simp
  ring

/-- Near `z`, if `2z ∉ Λ`: `F` is bounded. -/
lemma locBdd_degF_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    LocBdd (degF L z) z := by
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      exact sigma_ne_zero L (by rwa [← two_mul])
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  simp only [g, degF, dslope_eq_div hu, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp

/-- Near `z`, if `2z ∈ Λ`: `(u - z) F(u)` is bounded. -/
lemma locBdd_mul_degF_self_of_two_mul_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    LocBdd (fun u => (u - z) * degF L z u) z := by
  set s := sigmaSign L (2 * z)
  set e := eta L (2 * z)
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) ^ 2 * (s * exp (e * u)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).pow 2).mul (by fun_prop)
    · simp only [sub_self, sigmaProd_zero, one_pow, one_mul]
      exact sigmaSign_mul_exp_ne_zero L _ _
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hσ : sigma L (u + z) = s * exp (e * u) * sigma L (u - z) := by
    have := sigma_add L h2 (u - z)
    rw [show u - z + 2 * z = u + z by ring, show u - z + 2 * z / 2 = u by ring] at this
    exact this
  have hne := sigmaSign_mul_exp_ne_zero L (2 * z) (e * u)
  simp only [g, degF, dslope_eq_div hu, hσ, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp

/-- **The `σ`-identity.** For `z ∉ Λ` there is `C ≠ 0` with
`(℘(u) - ℘(z)) σ(u)² = C σ(u - z) σ(u + z)` for all `u ∉ Λ`. -/
theorem sigma_identity {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
  have hb : ∀ s ∈ degS L z, s - z ∉ L.lattice → LocBdd (degF L z) s := by
    intro s hs hsz
    rcases hs with h | h | h
    · have := (locBdd_degF_zero L hz).of_periodic (ω := s) (fun u => degF_add L z h u)
      rwa [zero_add] at this
    · exact absurd h hsz
    · have h2 : 2 * z ∉ L.lattice := by
        intro h2
        apply hsz
        have := sub_mem h h2
        rwa [show s + z - 2 * z = s - z by ring] at this
      have h1 := ((locBdd_degF_self L hz h2).of_even (degF_neg L z)).of_periodic (ω := s + z)
        (fun u => degF_add L z h u)
      rwa [show -z + (s + z) = s by ring] at h1
  have ha : LocBdd (fun u => (u - z) * degF L z u) z := by
    by_cases h2 : 2 * z ∈ L.lattice
    · exact locBdd_mul_degF_self_of_two_mul_mem L hz h2
    · exact (LocBdd.of_continuousAt (f := fun u => u - z) (by fun_prop)).mul
        (locBdd_degF_self L hz h2)
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L z (discr_degS L z)
    (fun u hu ω hω => degS_add L hu hω) (fun u _ ω hω => degF_add L z hω u)
    (fun x hx => differentiableAt_degF L hx) hb ha
  have key : ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
    intro u hu
    by_cases hS : u ∈ degS L z
    · rcases hS with h | h | h
      · exact absurd h hu
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L z h
          rwa [show z + (u - z) = u by ring] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L (-z) h
          rwa [show -z + (u + z) = u by ring, weierstrassP_neg] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
    · have h1 : u - z ∉ L.lattice := fun h => hS (Or.inr (Or.inl h))
      have h2 : u + z ∉ L.lattice := fun h => hS (Or.inr (Or.inr h))
      have := hC u hS
      unfold degF at this
      rw [div_eq_iff (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))] at this
      exact this
  refine ⟨C, fun hC0 => ?_, key⟩
  obtain ⟨u, hu, hM⟩ := exists_norm_weierstrassP_gt L ‖℘[L] z‖
  have := key u hu
  rw [hC0, zero_mul, mul_eq_zero] at this
  rcases this with h | h
  · rw [sub_eq_zero.mp h] at hM
    exact lt_irrefl _ hM
  · exact sigma_ne_zero L hu (pow_eq_zero_iff (by norm_num) |>.mp h)

/-- **Degree two.** For `z, w ∉ Λ`: `℘(w) = ℘(z) ↔ w ≡ z ∨ w ≡ -z (mod Λ)`. -/
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] w = ℘[L] z ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have := key w hw
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0 | h0
    · exact absurd h0 hC
    · exact Or.inl ((sigma_eq_zero_iff L).mp h0)
    · exact Or.inr ((sigma_eq_zero_iff L).mp h0)
  · rintro (h | h)
    · have := weierstrassP_add_mem L z h
      rwa [show z + (w - z) = w by ring] at this
    · have := weierstrassP_add_mem L (-z) h
      rwa [show -z + (w + z) = w by ring, weierstrassP_neg] at this

/-- The zeros of `℘'` off the lattice are exactly the half periods. -/
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have hs := differentiable_sigma L
    have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
        z := by
      have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
      change HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z)) z at this
      exact this
    have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
        (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
          sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
      have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
        (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
      have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
        (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
      exact (h1.mul h2).const_mul C
    have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
        fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      exact key u hu
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [h, sub_self, sub_self, deriv_sigma_zero, sigma_zero] at this
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    have h0 : sigma L (z + z) = 0 := by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hC
      · exact h'
    rw [← two_mul] at h0
    exact (sigma_eq_zero_iff L).mp h0
  · intro h
    have := derivWeierstrassP_half L h
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this

end LSG.Weierstrass

end FileBody
end Candidate13

section Candidate14

-- LSG/SchneiderLang/Hsum.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The house-length of a polynomial over a ring of integers

For a polynomial `P` with coefficients in the ring of integers `𝓞 K` of a number field `K` we set

  `hsum P = ∑_α house (coeff α P)`.

It is subadditive and submultiplicative, `hsum (∂ᵢ P) ≤ deg P · hsum P`, and it bounds values:
`house (P(y)) ≤ hsum P · Y ^ deg P` when `house yᵢ ≤ Y`, `1 ≤ Y`.
-/

open NumberField Finset MvPolynomial

namespace LSG.SL

variable {K : Type*} [Field K] [NumberField K] {σ : Type*}

theorem house_zero' : house (0 : K) = 0 := by
  simpa using house_intCast (K := K) 0

theorem house_one' : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

theorem house_natCast' (n : ℕ) : house (n : K) = n := by
  simpa using house_intCast (K := K) n

theorem house_sum_le' {ι : Type*} (s : Finset ι) (g : ι → K) :
    house (∑ i ∈ s, g i) ≤ ∑ i ∈ s, house (g i) := house_sum_le_sum_house s g

theorem house_prod_le' {ι : Type*} (s : Finset ι) (g : ι → K) :
    house (∏ i ∈ s, g i) ≤ ∏ i ∈ s, house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_one']
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-- The house-length of a polynomial with algebraic integer coefficients. -/
noncomputable def hsum (P : MvPolynomial σ (𝓞 K)) : ℝ :=
  ∑ α ∈ P.support, house ((P.coeff α : 𝓞 K) : K)

theorem hsum_nonneg (P : MvPolynomial σ (𝓞 K)) : 0 ≤ hsum P :=
  sum_nonneg fun _ _ => house_nonneg _

theorem hsum_eq_of_subset (P : MvPolynomial σ (𝓞 K)) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) : hsum P = ∑ α ∈ s, house ((P.coeff α : 𝓞 K) : K) := by
  unfold hsum
  refine sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα]
  simpa using (house_zero' (K := K))

theorem hsum_zero : hsum (0 : MvPolynomial σ (𝓞 K)) = 0 := by
  simp [hsum]

theorem hsum_add_le (P Q : MvPolynomial σ (𝓞 K)) : hsum (P + Q) ≤ hsum P + hsum Q := by
  classical
  have h1 : hsum (P + Q) ≤ ∑ α ∈ P.support ∪ Q.support,
      house (((P + Q).coeff α : 𝓞 K) : K) := by
    unfold hsum
    exact sum_le_sum_of_subset_of_nonneg support_add fun _ _ _ => house_nonneg _
  rw [hsum_eq_of_subset P subset_union_left, hsum_eq_of_subset Q subset_union_right,
    ← sum_add_distrib]
  refine h1.trans (sum_le_sum fun α _ => ?_)
  rw [show (P + Q).coeff α = P.coeff α + Q.coeff α from by simp]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_add]
  exact house_add_le _ _

theorem hsum_sum_le {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ (𝓞 K)) :
    hsum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, hsum (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsum_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hsum_add_le _ _).trans (by linarith)

theorem hsum_monomial_le (α : σ →₀ ℕ) (c : 𝓞 K) :
    hsum (monomial α c) ≤ house (c : K) := by
  classical
  rw [hsum_eq_of_subset _ (support_monomial_subset (a := c) (s := α)), sum_singleton,
    coeff_monomial]
  simp

theorem hsum_mul_le (P Q : MvPolynomial σ (𝓞 K)) : hsum (P * Q) ≤ hsum P * hsum Q := by
  classical
  have hPQ : P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      monomial (α + β) (P.coeff α * Q.coeff β) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [sum_mul_sum]
    simp only [monomial_mul]
  rw [hPQ]
  refine (hsum_sum_le _ _).trans ?_
  unfold hsum
  rw [sum_mul_sum]
  refine sum_le_sum fun α _ => (hsum_sum_le _ _).trans (sum_le_sum fun β _ => ?_)
  refine (hsum_monomial_le _ _).trans ?_
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
  exact house_mul_le _ _

theorem hsum_pderiv_le [DecidableEq σ] (i : σ) (P : MvPolynomial σ (𝓞 K)) :
    hsum (pderiv i P) ≤ P.totalDegree * hsum P := by
  have hP : pderiv i P = ∑ α ∈ P.support, monomial (α - Finsupp.single i 1)
      (P.coeff α * (α i : 𝓞 K)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [hP]
  refine (hsum_sum_le _ _).trans ?_
  unfold hsum
  rw [mul_sum]
  refine sum_le_sum fun α hα => (hsum_monomial_le _ _).trans ?_
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
  refine (house_mul_le _ _).trans ?_
  rw [house_natCast', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
  have h1 : α i ≤ α.degree := by
    rw [Finsupp.degree]
    by_cases hi : i ∈ α.support
    · exact single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  have h2 : α.degree ≤ P.totalDegree := le_totalDegree hα
  exact_mod_cast h1.trans h2

theorem hsum_X_pow_le (i : σ) (a : ℕ) : hsum (X i ^ a : MvPolynomial σ (𝓞 K)) ≤ 1 := by
  rw [X_pow_eq_monomial]
  refine (hsum_monomial_le _ _).trans ?_
  simp only [map_one, house_one', le_refl]

/-- Values of polynomials. -/
theorem house_eval_le [Fintype σ] (P : MvPolynomial σ (𝓞 K)) (y : σ → 𝓞 K) {Y : ℝ}
    (hY1 : 1 ≤ Y) (hY : ∀ i, house ((y i : 𝓞 K) : K) ≤ Y) {D : ℕ} (hD : P.totalDegree ≤ D) :
    house ((eval y P : 𝓞 K) : K) ≤ hsum P * Y ^ D := by
  rw [eval_eq']
  simp only [map_sum, map_mul, map_prod, map_pow]
  refine (house_sum_le' _ _).trans ?_
  unfold hsum
  rw [sum_mul]
  refine sum_le_sum fun α hα => ?_
  refine (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (house_prod_le' _ _).trans ?_
  have h1 : ∏ i, house ((algebraMap (𝓞 K) K (y i)) ^ α i) ≤ ∏ i, Y ^ α i := by
    refine prod_le_prod (fun _ _ => house_nonneg _) fun i _ => ?_
    exact (house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) (hY i) _)
  refine h1.trans ?_
  rw [prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ hY1 ?_
  have h2 : ∑ i, α i = α.degree := by
    rw [Finsupp.degree]
    exact (sum_subset (subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm
  rw [h2]
  exact (le_totalDegree hα).trans hD

end LSG.SL

end Candidate14

section Candidate15

-- LSG/SchneiderLang/Deriv.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Derivatives of polynomial expressions

Let `u : ℂ → ℂ^N` with `u_i' = c · Q̂_i(u)` on an open set `U`, where `Q̂_i` are polynomials over a
ring `R` (mapped to `ℂ` by `φ`). With the derivation `Dop Q̂ = ∑ᵢ Q̂ᵢ ∂ᵢ` on `R[X₁, …, X_N]`,

  `(d/dz)^k P(u(z)) = c^k · (Dop^k P)(u(z))`   on `U`.

Over `R = 𝓞 K` we bound the degree and the house-length of `Dop^k P`.

We also rescale a system with coefficients in a number field `K` to one with algebraic integer
coefficients (`exists_scaled`) and produce common denominators (`exists_common_denom`).
-/

open MvPolynomial Finset NumberField Filter Topology

namespace LSG.SL

section Generic

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Chain rule for polynomial expressions in differentiable functions. -/
theorem hasDerivAt_eval₂ (φ : R →+* ℂ) (P : MvPolynomial (Fin N) R) {u : ℂ → Fin N → ℂ}
    {u' : Fin N → ℂ} {z : ℂ} (hu : ∀ i, HasDerivAt (fun x => u x i) (u' i) z) :
    HasDerivAt (fun x => eval₂ φ (u x) P) (∑ i, eval₂ φ (u z) (pderiv i P) * u' i) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const z (φ a)
  | add p q hp hq =>
    have h := hp.add hq
    change HasDerivAt (fun x => eval₂ φ (u x) p + eval₂ φ (u x) q) _ z at h
    simpa only [eval₂_add, map_add, add_mul, sum_add_distrib] using h
  | mul_X p j hp =>
    have h := hp.mul (hu j)
    change HasDerivAt (fun x => eval₂ φ (u x) p * u x j) _ z at h
    have h2 : ∀ i, eval₂ φ (u z) (pderiv i (p * X j)) * u' i =
        eval₂ φ (u z) (pderiv i p) * u' i * u z j +
          (if j = i then eval₂ φ (u z) p * u' j else 0) := by
      intro i
      rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      by_cases hij : j = i
      · subst hij; simp; ring
      · rw [pderiv_X_of_ne hij]; simp [hij]; ring
    simpa only [eval₂_mul, eval₂_X, h2, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_mul]
      using h

/-- The derivation `∑ᵢ Q̂ᵢ ∂ᵢ`. -/
noncomputable def Dop (Qh : Fin N → MvPolynomial (Fin N) R) : Module.End R (MvPolynomial (Fin N) R) :=
  ∑ i, LinearMap.mulRight R (Qh i) ∘ₗ (pderiv i).toLinearMap

theorem Dop_apply (Qh : Fin N → MvPolynomial (Fin N) R) (P : MvPolynomial (Fin N) R) :
    Dop Qh P = ∑ i, pderiv i P * Qh i := by
  simp [Dop]

theorem hasDerivAt_Dop (φ : R →+* ℂ) (Qh : Fin N → MvPolynomial (Fin N) R) {u : ℂ → Fin N → ℂ}
    {z c : ℂ} (hu : ∀ i, HasDerivAt (fun x => u x i) (c * eval₂ φ (u z) (Qh i)) z)
    (P : MvPolynomial (Fin N) R) :
    HasDerivAt (fun x => eval₂ φ (u x) P) (c * eval₂ φ (u z) (Dop Qh P)) z := by
  convert hasDerivAt_eval₂ φ P hu using 1
  rw [Dop_apply, eval₂_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval₂_mul]
  ring

/-- Iterated derivatives of polynomial expressions. -/
theorem iteratedDeriv_eval₂_Dop (φ : R →+* ℂ) (Qh : Fin N → MvPolynomial (Fin N) R)
    {u : ℂ → Fin N → ℂ} {U : Set ℂ} (hU : IsOpen U) (c : ℂ)
    (hu : ∀ z ∈ U, ∀ i, HasDerivAt (fun x => u x i) (c * eval₂ φ (u z) (Qh i)) z)
    (P : MvPolynomial (Fin N) R) (k : ℕ) :
    ∀ z ∈ U, iteratedDeriv k (fun x => eval₂ φ (u x) P) z =
      c ^ k * eval₂ φ (u z) ((Dop Qh ^ k) P) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun x => eval₂ φ (u x) P) =ᶠ[𝓝 z]
        fun x => c ^ k * eval₂ φ (u x) ((Dop Qh ^ k) P) := by
      filter_upwards [hU.mem_nhds hz] with x hx using ih x hx
    rw [heq.deriv_eq]
    rw [((hasDerivAt_Dop φ Qh (hu z hz) ((Dop Qh ^ k) P)).const_mul (c ^ k)).deriv,
      pow_succ' (Dop Qh) k, Module.End.mul_apply]
    ring

theorem pderiv_eq_sum (i : Fin N) (P : MvPolynomial (Fin N) R) :
    pderiv i P = ∑ α ∈ P.support, monomial (α - Finsupp.single i 1) (P.coeff α * (α i : R)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [pderiv_monomial]

theorem totalDegree_pderiv_le (i : Fin N) (P : MvPolynomial (Fin N) R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  rw [pderiv_eq_sum]
  refine totalDegree_finsetSum_le fun α hα => (totalDegree_monomial_le _ _).trans ?_
  exact (Finsupp.degree_mono tsub_le_self).trans (le_totalDegree hα)

theorem totalDegree_Dop_le (Qh : Fin N → MvPolynomial (Fin N) R) {δ : ℕ}
    (hδ : ∀ i, (Qh i).totalDegree ≤ δ) (P : MvPolynomial (Fin N) R) :
    (Dop Qh P).totalDegree ≤ P.totalDegree + δ := by
  rw [Dop_apply]
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  exact add_le_add (totalDegree_pderiv_le i P) (hδ i)

theorem totalDegree_Dop_pow_le (Qh : Fin N → MvPolynomial (Fin N) R) {δ : ℕ}
    (hδ : ∀ i, (Qh i).totalDegree ≤ δ) (P : MvPolynomial (Fin N) R) (k : ℕ) :
    ((Dop Qh ^ k) P).totalDegree ≤ P.totalDegree + k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (totalDegree_Dop_le Qh hδ _).trans ?_
    rw [add_mul, one_mul, ← add_assoc]
    exact add_le_add_left ih δ

end Generic

section Integral

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}

theorem hsum_Dop_le (Qh : Fin N → MvPolynomial (Fin N) (𝓞 K)) {B : ℝ}
    (hB : ∀ i, hsum (Qh i) ≤ B) (P : MvPolynomial (Fin N) (𝓞 K)) :
    hsum (Dop Qh P) ≤ N * P.totalDegree * hsum P * B := by
  rw [Dop_apply]
  refine (hsum_sum_le _ _).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin N)), hsum (pderiv i P * Qh i) ≤ P.totalDegree * hsum P * B := by
    intro i _
    refine (hsum_mul_le _ _).trans ?_
    exact mul_le_mul (hsum_pderiv_le i P) (hB i) (hsum_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hsum_nonneg _))
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

theorem hsum_Dop_pow_le (Qh : Fin N → MvPolynomial (Fin N) (𝓞 K)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, hsum (Qh i) ≤ B) {δ : ℕ} (hδ : ∀ i, (Qh i).totalDegree ≤ δ)
    (P : MvPolynomial (Fin N) (𝓞 K)) {D : ℕ} (hD : P.totalDegree ≤ D) (k : ℕ) :
    hsum ((Dop Qh ^ k) P) ≤ (N * B * (D + k * δ)) ^ k * hsum P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (hsum_Dop_le Qh hB _).trans ?_
    have hdeg : (((Dop Qh ^ k) P).totalDegree : ℝ) ≤ D + (k + 1) * δ := by
      have := totalDegree_Dop_pow_le Qh hδ P k
      have h2 : ((Dop Qh ^ k) P).totalDegree ≤ D + (k + 1) * δ := by nlinarith
      exact_mod_cast h2
    have hmono : (N * B * (D + k * δ) : ℝ) ≤ N * B * (D + (k + 1) * δ) := by
      have : (D + k * δ : ℝ) ≤ D + (k + 1) * δ := by nlinarith [(Nat.cast_nonneg δ : (0:ℝ) ≤ δ)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hX0 : (0 : ℝ) ≤ N * B * (D + k * δ) := by positivity
    calc (N : ℝ) * ((Dop Qh ^ k) P).totalDegree * hsum ((Dop Qh ^ k) P) * B
        = (N * B * ((Dop Qh ^ k) P).totalDegree) * hsum ((Dop Qh ^ k) P) := by ring
      _ ≤ (N * B * (D + (k + 1) * δ)) * ((N * B * (D + k * δ)) ^ k * hsum P) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdeg (by positivity)) ih
            (hsum_nonneg _) (by positivity)
      _ ≤ (N * B * (D + (k + 1) * δ)) * ((N * B * (D + (k + 1) * δ)) ^ k * hsum P) := by
          have := hsum_nonneg P
          gcongr
      _ = (N * B * (D + ((k + 1 : ℕ) : ℝ) * δ)) ^ (k + 1) * hsum P := by
          push_cast; ring

/-- House of the values of `Dop^k P`. -/
theorem house_eval_Dop_pow_le (Qh : Fin N → MvPolynomial (Fin N) (𝓞 K)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, hsum (Qh i) ≤ B) {δ : ℕ} (hδ : ∀ i, (Qh i).totalDegree ≤ δ)
    (P : MvPolynomial (Fin N) (𝓞 K)) {D : ℕ} (hD : P.totalDegree ≤ D) (k : ℕ)
    (y : Fin N → 𝓞 K) {Y : ℝ} (hY1 : 1 ≤ Y) (hY : ∀ i, house ((y i : 𝓞 K) : K) ≤ Y) :
    house ((eval y ((Dop Qh ^ k) P) : 𝓞 K) : K) ≤
      (N * B * (D + k * δ)) ^ k * hsum P * Y ^ (D + k * δ) := by
  refine (house_eval_le _ y hY1 hY ((totalDegree_Dop_pow_le Qh hδ P k).trans
    (add_le_add_left hD _))).trans ?_
  -- note: the degree bound is `P.totalDegree + k δ ≤ D + k δ`
  exact mul_le_mul_of_nonneg_right (hsum_Dop_pow_le Qh hB0 hB hδ P hD k) (by positivity)

omit [NumberField K] in
/-- Rescaling to algebraic integer coefficients: `Q̂(d₀ x) = d₀^{δ+1} Q(x)`. -/
theorem exists_scaled (σ : K →+* ℂ) (Q : MvPolynomial (Fin N) K) (d₀ : ℕ)
    (hd : ∀ α, IsIntegral ℤ ((d₀ : K) * Q.coeff α)) {δ : ℕ} (hδ : Q.totalDegree ≤ δ) :
    ∃ Qh : MvPolynomial (Fin N) (𝓞 K), Qh.totalDegree ≤ δ ∧ ∀ x : Fin N → ℂ,
      eval₂ (σ.comp (algebraMap (𝓞 K) K)) (fun i => (d₀ : ℂ) * x i) Qh =
        (d₀ : ℂ) ^ (δ + 1) * eval₂ σ x Q := by
  classical
  have hint : ∀ α, IsIntegral ℤ ((d₀ : K) ^ (δ - α.degree) * ((d₀ : K) * Q.coeff α)) :=
    fun α => ((show IsIntegral ℤ (d₀ : K) from by
      simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (d₀ : ℤ))).pow _).mul (hd α)
  let lift : (Fin N →₀ ℕ) → 𝓞 K := fun α => ⟨_, hint α⟩
  refine ⟨∑ α ∈ Q.support, monomial α (lift α), ?_, fun x => ?_⟩
  · refine totalDegree_finsetSum_le fun α hα => (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree hα).trans hδ
  · conv_rhs => rw [Q.as_sum]
    rw [eval₂_sum, eval₂_sum, mul_sum]
    refine sum_congr rfl fun α hα => ?_
    rw [eval₂_monomial, eval₂_monomial]
    have hdeg : α.degree ≤ δ := (le_totalDegree hα).trans hδ
    have hlift : (σ.comp (algebraMap (𝓞 K) K)) (lift α) =
        (d₀ : ℂ) ^ (δ - α.degree) * ((d₀ : ℂ) * σ (Q.coeff α)) := by
      change σ ((d₀ : K) ^ (δ - α.degree) * ((d₀ : K) * Q.coeff α)) = _
      simp only [map_mul, map_pow, map_natCast]
    have hprod : (α.prod fun n e => ((d₀ : ℂ) * x n) ^ e) =
        (d₀ : ℂ) ^ α.degree * α.prod fun n e => x n ^ e := by
      simp only [Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
      rfl
    rw [hlift, hprod]
    have : (d₀ : ℂ) ^ (δ + 1) = (d₀ : ℂ) ^ (δ - α.degree) * (d₀ : ℂ) * (d₀ : ℂ) ^ α.degree := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [this]
    ring

/-- A common denominator for a finite set of elements of a number field. -/
theorem exists_common_denom (s : Finset K) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ x ∈ s, IsIntegral ℤ ((d₀ : K) * x) := by
  obtain ⟨m, hm0, hm⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨m.natAbs, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm0), fun x hx => ?_⟩
  have hmem := hm x hx
  rw [zsmul_eq_mul] at hmem
  rcases Int.natAbs_eq m with h | h
  · have : ((m.natAbs : ℕ) : K) = (m : K) := by rw [← Int.cast_natCast, ← h]
    rw [this]; exact hmem
  · have : ((m.natAbs : ℕ) : K) = -(m : K) := by
      rw [← Int.cast_natCast]
      have h' : (m.natAbs : ℤ) = -m := by omega
      rw [h']; push_cast; ring
    rw [this, neg_mul]; exact hmem.neg

end Integral

end LSG.SL

end Candidate15

section Candidate16

-- LSG/SchneiderLang/Params.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Schneider–Lang: the parameter inequality

With `M = m n²` equations, `L = 2 m n` (so `L² ≥ 2 m M` unknowns), any order `s ≥ M` and the
radius `R = s^{1/(2ρ)}`, the product of the analytic upper bound and the `(d-1)`-st power of the
house bound is `< 1` once `n` is large, provided `m > 4 d ρ`. All logarithmic terms are
`s log s` with total coefficient `2d - m/(2ρ) ≤ -1/(2ρ)`; everything else is `O(s)`.
-/

open Real

namespace LSG.SL

theorem pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = exp (k * log x) := by
  rw [← exp_log (pow_pos hx k), log_pow]

theorem le_exp_self (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ exp (2 * x) := by
  calc x ^ 2 ≤ exp x ^ 2 := pow_le_pow_left₀ hx (le_exp_self x) 2
    _ = exp (2 * x) := by rw [← exp_nat_mul]; norm_num

theorem factorial_le_exp {s : ℕ} (hs : 1 ≤ s) : (s.factorial : ℝ) ≤ exp (s * log s) := by
  have h1 : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast Nat.factorial_le_pow s
  have h2 : (0 : ℝ) < s := by exact_mod_cast hs
  rwa [pow_eq_exp_mul_log h2] at h1

/-- The radius `R = s^{1/(2ρ)}`. -/
noncomputable def Rad (ρ s : ℕ) : ℝ := exp (log s / (2 * ρ))

/-- The bound `(β (2L + kδ))^k Y^{2L + kδ}` for the values of `Dop^k (X^a Y^b)`. -/
noncomputable def Abd (β Y : ℝ) (δ L k : ℕ) : ℝ :=
  (β * (2 * (L : ℝ) + k * δ)) ^ k * Y ^ (2 * L + k * δ)

/-- Siegel's bound with `L²` unknowns. -/
noncomputable def Hbd (c : ℝ) (L : ℕ) (A : ℝ) : ℝ := c * (1 + c * ((L * L : ℕ) : ℝ) * A)

theorem one_le_Abd {β Y : ℝ} (hβ : 1 ≤ β) (hY : 1 ≤ Y) (δ L k : ℕ) (hL : 1 ≤ L) :
    1 ≤ Abd β Y δ L k := by
  unfold Abd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : 1 ≤ β * (2 * (L : ℝ) + k * δ) := by
    have : (1 : ℝ) ≤ 2 * (L : ℝ) + k * δ := by
      have : (0 : ℝ) ≤ k * δ := by positivity
      linarith
    nlinarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ hY)

theorem Abd_le {β Y : ℝ} (hβ : 1 ≤ β) (hY : 1 ≤ Y) {δ L k s : ℕ} (hL : L ≤ s) (hk : k ≤ s)
    (hs : 1 ≤ s) :
    Abd β Y δ L k ≤ exp (s * log s + s * (log (β * (2 + δ)) + (2 + δ) * log Y)) := by
  unfold Abd
  have hS : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL' : (L : ℝ) ≤ s := by exact_mod_cast hL
  have hk' : (k : ℝ) ≤ s := by exact_mod_cast hk
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hb1 : 1 ≤ β * (2 + δ) := by nlinarith
  set X : ℝ := β * (2 + δ) * s with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hb1 hS
  have h1 : β * (2 * (L : ℝ) + k * δ) ≤ X := by
    have : (2 * (L : ℝ) + k * δ) ≤ (2 + δ) * s := by nlinarith
    calc β * (2 * (L : ℝ) + k * δ) ≤ β * ((2 + δ) * s) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = X := by rw [hX]; ring
  have h2 : (β * (2 * (L : ℝ) + k * δ)) ^ k ≤ X ^ s :=
    (pow_le_pow_left₀ (by positivity) h1 k).trans (pow_le_pow_right₀ hX1 hk)
  have h3 : Y ^ (2 * L + k * δ) ≤ Y ^ ((2 + δ) * s) := by
    refine pow_le_pow_right₀ hY ?_
    have : k * δ ≤ s * δ := Nat.mul_le_mul_right δ hk
    nlinarith
  have h4 : X ^ s = exp (s * (log (β * (2 + δ)) + log s)) := by
    rw [pow_eq_exp_mul_log (by linarith), hX, log_mul (by positivity) (by positivity)]
  have h5 : Y ^ ((2 + δ) * s) = exp ((2 + δ) * s * log Y) := by
    rw [pow_eq_exp_mul_log (by linarith)]
    push_cast; ring_nf
  calc (β * (2 * (L : ℝ) + k * δ)) ^ k * Y ^ (2 * L + k * δ) ≤ X ^ s * Y ^ ((2 + δ) * s) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [h4, h5, ← exp_add]; congr 1; ring

theorem Hbd_le {c : ℝ} (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ L) {A : ℝ} (hA : 1 ≤ A) :
    Hbd c L A ≤ (1 + c) ^ 2 * ((L : ℝ) ^ 2 * A) := by
  unfold Hbd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hX : 1 ≤ (L : ℝ) ^ 2 * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL') hA
  push_cast
  have : 1 + c * ((L : ℝ) * L) * A ≤ (1 + c) * ((L : ℝ) ^ 2 * A) := by nlinarith
  calc c * (1 + c * ((L : ℝ) * L) * A) ≤ (1 + c) * ((1 + c) * ((L : ℝ) ^ 2 * A)) :=
        mul_le_mul (by linarith) this (by positivity) (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **The parameter inequality.** -/
theorem final_ineq {d m ρ δ d₀ : ℕ} {β Y c C r h₀ : ℝ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    (hm : 4 * d * ρ < m) (hd₀ : 1 ≤ d₀) (hβ : 1 ≤ β) (hY : 1 ≤ Y) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hr : 1 ≤ r) (hh₀ : 0 < h₀) (hh₀1 : h₀ ≤ 1) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ L M : ℕ, L = 2 * m * n → M = m * n ^ 2 →
      ∀ s : ℕ, M ≤ s →
        2 * r ≤ Rad ρ s ∧
        (d₀ : ℝ) ^ (δ * s) * s.factorial *
            (((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * (d₀ : ℝ) ^ (2 * L) *
              exp (C * (1 + Rad ρ s) ^ ρ) ^ (2 * L) *
              (2 * r / (Rad ρ s - r)) ^ (s * m)) / h₀ ^ (2 * L) *
          (((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * Abd β Y δ L s) ^ (d - 1) < 1 := by
  -- constants
  set KA : ℝ := log (β * (2 + δ)) + (2 + δ) * log Y with hKA
  set a : ℝ := log (1 + c) with ha
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hKA0 : 0 ≤ KA := by
    have : 0 ≤ log (β * (2 + δ)) := log_nonneg (one_le_mul_of_one_le_of_one_le hβ (by linarith only [hδ0]))
    have : 0 ≤ log Y := log_nonneg hY
    positivity
  have ha0 : 0 ≤ a := log_nonneg (by linarith)
  have hd₀r : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hld₀ : 0 ≤ log (d₀ : ℝ) := log_nonneg hd₀r
  have hlr : 0 ≤ log (4 * r) := log_nonneg (by linarith)
  have hlh : 0 ≤ log (1 / h₀) := log_nonneg (by rw [le_div_iff₀ hh₀]; linarith)
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set K : ℝ := δ * log d₀ + 4 + KA + 2 * log d₀ + 2 ^ (ρ + 2) * C * m + m * log (4 * r) +
    2 * log (1 / h₀) + 2 * a + ((d : ℝ) - 1) * (4 + 2 * a + 2 * KA) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ((d : ℝ) - 1) * (4 + 2 * a + 2 * KA) := mul_nonneg (by linarith) (by positivity)
    positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 + exp (2 * ρ * K) + exp (2 * ρ * log (2 * r)))
  refine ⟨n₀, ?_, ?_⟩
  · have : (2 : ℝ) < n₀ := by linarith [exp_pos (2 * ρ * K), exp_pos (2 * ρ * log (2 * r))]
    exact_mod_cast this.le
  intro n hn L M hL hM s hs
  -- basic facts
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by
    have : 0 < 4 * d * ρ := by positivity
    omega
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith [exp_pos (2 * ρ * K), exp_pos (2 * ρ * log (2 * r))]
    exact_mod_cast this.le
  have hns : n ≤ s := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have : n ^ 2 ≤ m * n ^ 2 := Nat.le_mul_of_pos_left _ hm1
    omega
  have hMs : M ≤ s := hs
  have hLs : L ≤ s := by
    have hnn : 2 * n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn2
    have hLM : L ≤ M := by
      rw [hL, hM]
      simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left m hnn
    exact hLM.trans hs
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.succ_le_of_lt (mul_pos (mul_pos (by decide) hm1) (by omega))
  have hs1 : 1 ≤ s := le_trans (by omega) hns
  set S : ℝ := (s : ℝ) with hSdef
  have hS1 : (1 : ℝ) ≤ S := by rw [hSdef]; exact_mod_cast hs1
  have hS0 : (0 : ℝ) < S := by linarith
  set ℓ : ℝ := log S with hℓ
  have hℓ0 : 0 ≤ ℓ := log_nonneg hS1
  have hLS : (L : ℝ) ≤ S := by rw [hSdef]; exact_mod_cast hLs
  have hnS : (n₀ : ℝ) ≤ S := hn'.trans (by rw [hSdef]; exact_mod_cast hns)
  have hℓK : 2 * ρ * K < ℓ := by
    have h1 : exp (2 * ρ * K) < S := by
      linarith [exp_pos (2 * ρ * log (2 * r))]
    have := log_lt_log (exp_pos _) h1
    rwa [log_exp] at this
  have hℓr : 2 * ρ * log (2 * r) ≤ ℓ := by
    have h1 : exp (2 * ρ * log (2 * r)) ≤ S := by
      linarith [exp_pos (2 * ρ * K)]
    have := log_le_log (exp_pos _) h1
    rwa [log_exp] at this
  -- the radius
  set R : ℝ := Rad ρ s with hRdef
  have hR : R = exp (ℓ / (2 * ρ)) := rfl
  have hlogR : log R = ℓ / (2 * ρ) := by rw [hR, log_exp]
  have h2r : 2 * r ≤ R := by
    have : log (2 * r) ≤ ℓ / (2 * ρ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc 2 * r = exp (log (2 * r)) := (exp_log (by linarith)).symm
      _ ≤ R := by rw [hR]; exact exp_le_exp.mpr this
  refine ⟨h2r, ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hRpow : R ^ ρ = exp (ℓ / 2) := by
    rw [hR, ← exp_nat_mul]; congr 1; field_simp
  have hsq : exp (ℓ / 2) ^ 2 = S := by
    rw [← exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (ℓ / 2) = ℓ by ring, hℓ, exp_log hS0]
  have hnE : (n : ℝ) ≤ exp (ℓ / 2) := by
    have h1 : (n : ℝ) ^ 2 ≤ exp (ℓ / 2) ^ 2 := by
      rw [hsq, hSdef]
      have : n ^ 2 ≤ s := le_trans (Nat.le_mul_of_pos_left _ hm1) (hM ▸ hMs)
      exact_mod_cast this
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (exp_pos _).le two_ne_zero).mp h1
  -- B1 .. B10
  have B1 : (d₀ : ℝ) ^ (δ * s) = exp (δ * S * log d₀) := by
    rw [pow_eq_exp_mul_log (by linarith), hSdef]; push_cast; ring_nf
  have B2 : (s.factorial : ℝ) ≤ exp (S * ℓ) := factorial_le_exp hs1
  have B3 : ((L * L : ℕ) : ℝ) ≤ exp (2 * S) := by
    push_cast
    calc (L : ℝ) * L = (L : ℝ) ^ 2 := by ring
      _ ≤ exp (2 * L) := sq_le_exp (Nat.cast_nonneg _)
      _ ≤ exp (2 * S) := exp_le_exp.mpr (by linarith)
  have hA1 : 1 ≤ Abd β Y δ L M := one_le_Abd hβ hY δ L M hL1
  have B4 : Abd β Y δ L M ≤ exp (S * ℓ + S * KA) := Abd_le hβ hY hLs hMs hs1
  have B10 : Abd β Y δ L s ≤ exp (S * ℓ + S * KA) := Abd_le hβ hY hLs le_rfl hs1
  have hH0 : 0 ≤ Hbd c L (Abd β Y δ L M) := by unfold Hbd; positivity
  have B5 : Hbd c L (Abd β Y δ L M) ≤ exp (2 * a + 2 * S + (S * ℓ + S * KA)) := by
    refine (Hbd_le hc hL1 hA1).trans ?_
    have e1 : (1 + c) ^ 2 = exp (2 * a) := by
      rw [pow_eq_exp_mul_log (by linarith)]; push_cast; rfl
    have e2 : (L : ℝ) ^ 2 ≤ exp (2 * S) :=
      (sq_le_exp (Nat.cast_nonneg _)).trans (exp_le_exp.mpr (by linarith))
    rw [e1, exp_add, exp_add, mul_assoc (exp (2 * a))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul e2 B4 (by linarith) (exp_pos _).le)
      (exp_pos _).le
  have B6 : (d₀ : ℝ) ^ (2 * L) ≤ exp (2 * S * log d₀) := by
    rw [pow_eq_exp_mul_log (by linarith)]
    refine exp_le_exp.mpr ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hLS hld₀]
  have B7 : exp (C * (1 + R) ^ ρ) ^ (2 * L) ≤ exp (2 ^ (ρ + 2) * C * m * S) := by
    rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    have h1 : (1 + R) ^ ρ ≤ 2 ^ ρ * exp (ℓ / 2) := by
      rw [← hRpow, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) ρ
    have h2 : (2 * L : ℝ) * exp (ℓ / 2) ≤ 4 * m * S := by
      rw [hL, ← hsq]; push_cast
      have hh : (0 : ℝ) ≤ m * exp (ℓ / 2) := by positivity
      linarith only [mul_le_mul_of_nonneg_right hnE hh]
    have h3 : (0 : ℝ) ≤ 2 * L := by positivity
    calc ((2 * L : ℕ) : ℝ) * (C * (1 + R) ^ ρ) ≤ (2 * L : ℝ) * (C * (2 ^ ρ * exp (ℓ / 2))) := by
          push_cast
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC) h3
      _ = C * 2 ^ ρ * ((2 * L : ℝ) * exp (ℓ / 2)) := by ring
      _ ≤ C * 2 ^ ρ * (4 * m * S) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ (ρ + 2) * C * m * S := by rw [pow_add]; ring
  have B8 : (2 * r / (R - r)) ^ (s * m) ≤ exp (S * m * (log (4 * r) - ℓ / (2 * ρ))) := by
    have hRr : 0 < R - r := by linarith
    have h1 : 2 * r / (R - r) ≤ 4 * r / R := by
      rw [div_le_div_iff₀ hRr (by linarith)]
      linarith only [mul_le_mul_of_nonneg_left h2r (show (0 : ℝ) ≤ 2 * r by linarith only [hr])]
    have h2 : 0 < 4 * r / R := by positivity
    calc (2 * r / (R - r)) ^ (s * m) ≤ (4 * r / R) ^ (s * m) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = exp (S * m * (log (4 * r) - ℓ / (2 * ρ))) := by
          rw [pow_eq_exp_mul_log h2, log_div (by linarith) (by linarith), hlogR, hSdef]
          push_cast; ring_nf
  have B9 : 1 / h₀ ^ (2 * L) ≤ exp (2 * S * log (1 / h₀)) := by
    rw [← one_div_pow, pow_eq_exp_mul_log (by positivity)]
    refine exp_le_exp.mpr ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hLS hlh]
  -- assemble
  set EH : ℝ := 2 * a + 2 * S + (S * ℓ + S * KA) with hEH
  set EU : ℝ := δ * S * log d₀ + S * ℓ + (2 * S + EH + 2 * S * log d₀ + 2 ^ (ρ + 2) * C * m * S +
    S * m * (log (4 * r) - ℓ / (2 * ρ))) + 2 * S * log (1 / h₀) with hEU
  set EV : ℝ := 2 * S + EH + (S * ℓ + S * KA) with hEV
  have hAs0 : 0 ≤ Abd β Y δ L s := by unfold Abd; positivity
  have hP8 : 0 ≤ (2 * r / (R - r)) ^ (s * m) :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have i1 := mul_le_mul B3 B5 hH0 (exp_pos _).le
  have i2 := mul_le_mul i1 B6 (by positivity) (by positivity)
  have i3 := mul_le_mul i2 B7 (by positivity) (by positivity)
  have i4 := mul_le_mul i3 B8 hP8 (by positivity)
  have hX0 : 0 ≤ ((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * (d₀ : ℝ) ^ (2 * L) *
      exp (C * (1 + R) ^ ρ) ^ (2 * L) * (2 * r / (R - r)) ^ (s * m) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hH0) (by positivity))
      (by positivity)) hP8
  have i5 := mul_le_mul (mul_le_mul (le_of_eq B1) B2 (by positivity) (by positivity)) i4 hX0
    (by positivity)
  have i6 := mul_le_mul i5 B9 (by positivity) (by positivity)
  have hU : (d₀ : ℝ) ^ (δ * s) * s.factorial *
      (((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * (d₀ : ℝ) ^ (2 * L) *
        exp (C * (1 + R) ^ ρ) ^ (2 * L) * (2 * r / (R - r)) ^ (s * m)) / h₀ ^ (2 * L) ≤
      exp EU := by
    rw [div_eq_mul_one_div]
    refine i6.trans (le_of_eq ?_)
    simp only [← exp_add]
    exact congrArg exp (by rw [hEU, hEH])
  have hV : ((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * Abd β Y δ L s ≤ exp EV := by
    refine (mul_le_mul i1 B10 hAs0 (by positivity)).trans (le_of_eq ?_)
    simp only [← exp_add]
    exact congrArg exp (by rw [hEV, hEH])
  have hV0 : 0 ≤ ((L * L : ℕ) : ℝ) * Hbd c L (Abd β Y δ L M) * Abd β Y δ L s :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hH0) hAs0
  have hUV := mul_le_mul hU (pow_le_pow_left₀ hV0 hV (d - 1)) (by positivity) (exp_pos _).le
  refine lt_of_le_of_lt hUV ?_
  rw [← exp_nat_mul, ← exp_add, exp_lt_one_iff]
  -- the exponent is negative
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
  rw [hd1]
  have hmρ : 2 * d + 1 / (2 * ρ) ≤ (m : ℝ) / (2 * ρ) := by
    have : (4 * d * ρ + 1 : ℝ) ≤ m := by exact_mod_cast (show 4 * d * ρ + 1 ≤ m by omega)
    rw [le_div_iff₀ (by positivity)]
    have e : (2 * d + 1 / (2 * ρ)) * (2 * ρ) = (4 * d * ρ + 1 : ℝ) := by field_simp; ring
    rw [e]; exact this
  set P : ℝ := S * ℓ with hP
  have hP0 : 0 ≤ P := by positivity
  have hmP : (2 * d + 1 / (2 * ρ)) * P ≤ (m : ℝ) / (2 * ρ) * P :=
    mul_le_mul_of_nonneg_right hmρ hP0
  have hPK : S * K < P * (1 / (2 * ρ)) := by
    have : K < ℓ * (1 / (2 * ρ)) := by
      rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith
    calc S * K < S * (ℓ * (1 / (2 * ρ))) := mul_lt_mul_of_pos_left this hS0
      _ = P * (1 / (2 * ρ)) := by rw [hP]; ring
  have haS : a ≤ a * S := le_mul_of_one_le_right ha0 hS1
  have hdS : 0 ≤ ((d : ℝ) - 1) := by linarith
  have e1 : S * m * (log (4 * r) - ℓ / (2 * ρ)) = S * m * log (4 * r) - (m : ℝ) / (2 * ρ) * P := by
    rw [hP]; ring
  have hKS : S * K = δ * S * log d₀ + 4 * S + S * KA + 2 * S * log d₀ + 2 ^ (ρ + 2) * C * m * S +
      S * m * log (4 * r) + 2 * S * log (1 / h₀) + 2 * a * S +
      ((d : ℝ) - 1) * (4 * S + 2 * a * S + 2 * S * KA) := by rw [hK]; ring
  have hdaS : ((d : ℝ) - 1) * (2 * a) ≤ ((d : ℝ) - 1) * (2 * a * S) := by
    apply mul_le_mul_of_nonneg_left _ hdS; linarith
  have hexp : EU + ((d : ℝ) - 1) * EV =
      (2 * d) * P - (m : ℝ) / (2 * ρ) * P + (δ * S * log d₀ + 4 * S + S * KA + 2 * S * log d₀ +
        2 ^ (ρ + 2) * C * m * S + S * m * log (4 * r) + 2 * S * log (1 / h₀) + 2 * a) +
        ((d : ℝ) - 1) * (4 * S + 2 * a + 2 * S * KA) := by
    rw [hEU, hEV, hEH, e1, hP]; ring
  rw [hexp]
  linarith only [hmP, hPK, haS, hdaS, hKS]

end LSG.SL

end Candidate16

section Candidate17

-- LSG/SchneiderLang/Setup.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Schneider–Lang: auxiliary objects

* `mon i₁ i₂ a b = X_{i₁}^a X_{i₂}^b` and the house bound `house_entry_le` for the values of
  `Dop^k (mon …)` (the entries of the Siegel system and the terms of `γ`).
* `expo a b`, the exponent of `X₀^a X₁^b` in two variables, and `poly2_ne_zero`: a polynomial
  `∑ c_{ab} X₀^a X₁^b` with some `c_{ab} ≠ 0` is nonzero.
* `norm_G_le`: the growth bound for `G = ∑ c_{ab} (d₀ g₁)^a (d₀ g₂)^b h^{2L-a-b}`.
-/

open MvPolynomial Finset NumberField

namespace LSG.SL

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}

/-- `X_{i₁}^a X_{i₂}^b`. -/
noncomputable def mon (i₁ i₂ : Fin N) (a b : ℕ) : MvPolynomial (Fin N) (𝓞 K) :=
  X i₁ ^ a * X i₂ ^ b

omit [NumberField K] in
theorem totalDegree_mon_le (i₁ i₂ : Fin N) (a b : ℕ) :
    (mon (K := K) i₁ i₂ a b).totalDegree ≤ a + b := by
  unfold mon
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X_pow, totalDegree_X_pow]

theorem hsum_mon_le (i₁ i₂ : Fin N) (a b : ℕ) : hsum (mon (K := K) i₁ i₂ a b) ≤ 1 := by
  unfold mon
  refine (hsum_mul_le _ _).trans ?_
  have h1 := hsum_X_pow_le (K := K) i₁ a
  have h2 := hsum_X_pow_le (K := K) i₂ b
  have h3 := hsum_nonneg (X i₂ ^ b : MvPolynomial (Fin N) (𝓞 K))
  nlinarith

theorem Abd_mono {β Y : ℝ} (hβ : 1 ≤ β) (hY : 1 ≤ Y) (δ L : ℕ) (hL : 1 ≤ L) {k k' : ℕ}
    (hk : k ≤ k') : Abd β Y δ L k ≤ Abd β Y δ L k' := by
  unfold Abd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hkk : (k : ℝ) ≤ k' := by exact_mod_cast hk
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have h1 : 1 ≤ β * (2 * (L : ℝ) + k * δ) := by
    have : (0 : ℝ) ≤ k * δ := by positivity
    nlinarith
  have h2 : β * (2 * (L : ℝ) + k * δ) ≤ β * (2 * L + k' * δ) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  calc (β * (2 * (L : ℝ) + k * δ)) ^ k * Y ^ (2 * L + k * δ)
      ≤ (β * (2 * (L : ℝ) + k' * δ)) ^ k * Y ^ (2 * L + k' * δ) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) h2 k)
          (pow_le_pow_right₀ hY (by have := Nat.mul_le_mul_right δ hk; omega))
          (by positivity) (pow_nonneg (by linarith [h1.trans h2]) k)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h1.trans h2) hk) (by positivity)

/-- House of the values of `Dop^k (X_{i₁}^a X_{i₂}^b)`. -/
theorem house_entry_le (Qh : Fin N → MvPolynomial (Fin N) (𝓞 K)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, hsum (Qh i) ≤ B) {δ : ℕ} (hδ : ∀ i, (Qh i).totalDegree ≤ δ) (i₁ i₂ : Fin N)
    {L a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (k : ℕ) (y : Fin N → 𝓞 K) {Y : ℝ} (hY1 : 1 ≤ Y)
    (hY : ∀ i, house ((y i : 𝓞 K) : K) ≤ Y) :
    house ((eval y ((Dop Qh ^ k) (mon i₁ i₂ a b)) : 𝓞 K) : K) ≤ Abd (N * B) Y δ L k := by
  have hD : (mon (K := K) i₁ i₂ a b).totalDegree ≤ 2 * L :=
    (totalDegree_mon_le i₁ i₂ a b).trans (by omega)
  refine (house_eval_Dop_pow_le Qh hB0 hB hδ _ hD k y hY1 hY).trans ?_
  unfold Abd
  have h1 := hsum_mon_le (K := K) i₁ i₂ a b
  have h0 : (0 : ℝ) ≤ (N * B * (((2 * L : ℕ) : ℝ) + k * δ)) ^ k := by positivity
  calc (N * B * (((2 * L : ℕ) : ℝ) + k * δ)) ^ k * hsum (mon (K := K) i₁ i₂ a b) *
        Y ^ (2 * L + k * δ)
      ≤ (N * B * (((2 * L : ℕ) : ℝ) + k * δ)) ^ k * 1 * Y ^ (2 * L + k * δ) := by gcongr
    _ = _ := by push_cast; ring

/-- The exponent of `X₀^a X₁^b`. -/
noncomputable def expo (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

theorem expo_inj {a b a' b' : ℕ} (h : expo a b = expo a' b') : a = a' ∧ b = b' := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [expo] at h0 h1
  exact ⟨h0, h1⟩

omit [NumberField K] in
theorem eval₂_monomial_expo (σ : K →+* ℂ) (v : Fin 2 → ℂ) (c : K) (a b : ℕ) :
    eval₂ σ v (monomial (expo a b) c) = σ c * v 0 ^ a * v 1 ^ b := by
  rw [eval₂_monomial, expo, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]
  ring

omit [NumberField K] in
theorem poly2_ne_zero {L : ℕ} (coef : Fin L × Fin L → K) (hcoef : coef ≠ 0) :
    (∑ ab : Fin L × Fin L, monomial (expo ab.1 ab.2) (coef ab)) ≠ 0 := by
  classical
  obtain ⟨ab₀, hab₀⟩ := Function.ne_iff.mp hcoef
  intro h
  have h2 := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (expo ab₀.1 ab₀.2)) h
  simp only [coeff_sum] at h2
  rw [show (0 : MvPolynomial (Fin 2) K).coeff (expo ab₀.1 ab₀.2) = 0 from by simp] at h2
  simp only [coeff_monomial] at h2
  rw [Finset.sum_eq_single ab₀] at h2
  · simp at h2; exact hab₀ h2
  · intro ab _ hne
    refine ite_eq_right_iff.mpr fun he => ?_
    obtain ⟨h1, h2⟩ := expo_inj he
    exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hne
  · intro h; exact absurd (mem_univ _) h

/-- Growth of `G`. -/
theorem norm_G_le {L : ℕ} (c : Fin L × Fin L → ℂ) {H : ℝ} (hc : ∀ ab, ‖c ab‖ ≤ H)
    (u v t : ℂ) {E : ℝ} (hE : 1 ≤ E) (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hu : ‖u‖ ≤ E) (hv : ‖v‖ ≤ E)
    (ht : ‖t‖ ≤ E) :
    ‖∑ ab : Fin L × Fin L, c ab * (((d₀ : ℂ) * u) ^ (ab.1 : ℕ) * ((d₀ : ℂ) * v) ^ (ab.2 : ℕ) *
        t ^ (2 * L - ab.1 - ab.2))‖ ≤ ((L * L : ℕ) : ℝ) * H * (d₀ : ℝ) ^ (2 * L) * E ^ (2 * L) := by
  have hd : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  have hH : 0 ≤ H := (norm_nonneg _).trans (hc (⟨0, hL⟩, ⟨0, hL⟩))
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ab : Fin L × Fin L, ‖c ab * (((d₀ : ℂ) * u) ^ (ab.1 : ℕ) *
      ((d₀ : ℂ) * v) ^ (ab.2 : ℕ) * t ^ (2 * L - ab.1 - ab.2))‖ ≤
        H * ((d₀ : ℝ) ^ (2 * L) * E ^ (2 * L)) := by
    intro ab
    have hab : (ab.1 : ℕ) + ab.2 ≤ 2 * L := by have := ab.1.isLt; have := ab.2.isLt; omega
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, norm_mul,
      Complex.norm_natCast]
    refine mul_le_mul (hc ab) ?_ (by positivity) hH
    calc ((d₀ : ℝ) * ‖u‖) ^ (ab.1 : ℕ) * ((d₀ : ℝ) * ‖v‖) ^ (ab.2 : ℕ) *
          ‖t‖ ^ (2 * L - ab.1 - ab.2)
        ≤ ((d₀ : ℝ) * E) ^ (ab.1 : ℕ) * ((d₀ : ℝ) * E) ^ (ab.2 : ℕ) *
          E ^ (2 * L - ab.1 - ab.2) := by gcongr
      _ = (d₀ : ℝ) ^ ((ab.1 : ℕ) + ab.2) * E ^ ((ab.1 : ℕ) + ab.2 + (2 * L - ab.1 - ab.2)) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
      _ ≤ (d₀ : ℝ) ^ (2 * L) * E ^ (2 * L) := by
          rw [show (ab.1 : ℕ) + ab.2 + (2 * L - ab.1 - ab.2) = 2 * L by omega]
          gcongr
  refine (sum_le_sum fun ab _ => hterm ab).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  ring

end LSG.SL

end Candidate17

section Candidate18

-- LSG/SchneiderLang/Analytic.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Analytic tools: zeros with multiplicity, Schwarz lemma, Cauchy estimate

* `exists_entire_factor_finset`: an entire function vanishing to order `≥ s` at every point of a
  finite set `Z` is `∏_{w ∈ Z} (z - w)^s` times an entire function.
* `norm_le_of_zeros_pow`: the Schwarz lemma with multiplicities
  `‖G z‖ ≤ B (2r/(R - r))^{s |Z|}` for `‖z‖ ≤ r`, if `‖G‖ ≤ B` on `‖z‖ = R`.
* `norm_iteratedDeriv_le_of_zeros`: combined with Cauchy's estimate on a unit circle.
* `iteratedDeriv_mul_eq_of_vanish`: Leibniz at a zero of order `≥ s`.

Adapted from `StrongSix/Analytic/Schwarz.lean` (same authors, Apache 2.0).
-/

open Complex Metric Set Finset

namespace LSG.SL

theorem dslope_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    Differentiable ℂ (dslope g a) := by
  have := (differentiableOn_dslope (s := univ) (f := g) (c := a) Filter.univ_mem).mpr
    hg.differentiableOn
  exact fun w => (this w trivial).differentiableAt Filter.univ_mem

/-- Factor out a zero of order `≥ s`. -/
theorem exists_entire_factor_pow {G : ℂ → ℂ} (hG : Differentiable ℂ G) (a : ℂ) (s : ℕ)
    (hs : (s : ℕ∞) ≤ analyticOrderAt G a) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, G z = (z - a) ^ s * H z := by
  induction s generalizing G with
  | zero => exact ⟨G, hG, fun z => by simp⟩
  | succ s ih =>
    have hGa : G a = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero (by
      intro h
      rw [h] at hs
      simp at hs)
    have hG₁ := dslope_differentiable hG a
    have hfac : ∀ z, G z = (z - a) * dslope G a z := by
      intro z
      have := sub_smul_dslope G a z
      rw [hGa, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hord : analyticOrderAt G a = 1 + analyticOrderAt (dslope G a) a := by
      have : analyticOrderAt G a = analyticOrderAt ((fun z => z - a) * dslope G a) a :=
        congrArg (analyticOrderAt · a) (funext hfac)
      rw [this, analyticOrderAt_mul (by fun_prop) (hG₁.analyticAt a),
        analyticOrderAt_id_sub_const_self]
    have hs' : (s : ℕ∞) ≤ analyticOrderAt (dslope G a) a := by
      rw [hord, Nat.cast_succ, add_comm (s : ℕ∞) 1] at hs
      exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hs
    obtain ⟨H, hH, hGH⟩ := ih hG₁ hs'
    exact ⟨H, hH, fun z => by rw [hfac, hGH, pow_succ]; ring⟩

/-- Factor out zeros of order `≥ s` at the points of a finite set. -/
theorem exists_entire_factor_finset {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (s : ℕ)
    (hs : ∀ w ∈ Z, (s : ℕ∞) ≤ analyticOrderAt G w) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, G z = (∏ w ∈ Z, (z - w) ^ s) * H z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨G, hG, by simp⟩
  | insert a Z ha ih =>
    obtain ⟨H₁, hH₁, hGH₁⟩ := ih (fun w hw => hs w (mem_insert_of_mem hw))
    have hP : AnalyticAt ℂ (fun z => ∏ w ∈ Z, (z - w) ^ s) a :=
      Finset.analyticAt_fun_prod _ fun w _ => by fun_prop
    have hPa : (∏ w ∈ Z, (a - w) ^ s) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w hw =>
        pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; exact ha hw))
    have hord : analyticOrderAt G a = analyticOrderAt H₁ a := by
      have : analyticOrderAt G a = analyticOrderAt ((fun z => ∏ w ∈ Z, (z - w) ^ s) * H₁) a :=
        congrArg (analyticOrderAt · a) (funext hGH₁)
      rw [this, analyticOrderAt_mul hP (hH₁.analyticAt a),
        (analyticOrderAt_eq_zero (f := fun z => ∏ w ∈ Z, (z - w) ^ s) (z₀ := a)).mpr
          (Or.inr hPa), zero_add]
    obtain ⟨H, hH, hH₁H⟩ := exists_entire_factor_pow hH₁ a s (hord ▸ hs a (mem_insert_self a Z))
    exact ⟨H, hH, fun z => by rw [hGH₁, hH₁H, prod_insert ha]; ring⟩

/-- **Schwarz lemma with multiplicities.** -/
theorem norm_le_of_zeros_pow {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ) (s : ℕ)
    (hs : ∀ w ∈ Z, (s : ℕ∞) ≤ analyticOrderAt G w) {r R B : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hZr : ∀ w ∈ Z, ‖w‖ ≤ r) (hB : ∀ w : ℂ, ‖w‖ = R → ‖G w‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖G z‖ ≤ B * (2 * r / (R - r)) ^ (s * Z.card) := by
  obtain ⟨H, hH, hGH⟩ := exists_entire_factor_finset hG Z s hs
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hHR : ∀ w : ℂ, ‖w‖ = R → ‖H w‖ ≤ B / (R - r) ^ (s * Z.card) := by
    intro w hw
    have hlow : (R - r) ^ (s * Z.card) ≤ ‖∏ z ∈ Z, (w - z) ^ s‖ := by
      rw [norm_prod, pow_mul, ← Finset.prod_const (s := Z)]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro z hz
      rw [norm_pow]
      refine pow_le_pow_left₀ hRr.le ?_ _
      have := norm_sub_norm_le w z
      linarith [hZr z hz]
    have hpos : 0 < ‖∏ z ∈ Z, (w - z) ^ s‖ := lt_of_lt_of_le (pow_pos hRr _) hlow
    rw [le_div_iff₀ (pow_pos hRr _)]
    calc ‖H w‖ * (R - r) ^ (s * Z.card) ≤ ‖H w‖ * ‖∏ z ∈ Z, (w - z) ^ s‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖G w‖ := by rw [hGH w, norm_mul, mul_comm]
      _ ≤ B := hB w hw
  have hHz : ‖H z‖ ≤ B / (R - r) ^ (s * Z.card) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
      isBounded_ball hH.diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) hR.ne'] at hw
      exact hHR w (by simpa using hw)
    · rw [closure_ball (0 : ℂ) hR.ne']
      simpa using hz.trans hrR.le
  have hup : ‖∏ z' ∈ Z, (z - z') ^ s‖ ≤ (2 * r) ^ (s * Z.card) := by
    rw [norm_prod, pow_mul, ← Finset.prod_const (s := Z)]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro z' hz'
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have := norm_sub_le z z'
    linarith [hZr z' hz']
  have hB0 : 0 ≤ B / (R - r) ^ (s * Z.card) := (norm_nonneg _).trans hHz
  calc ‖G z‖ = ‖∏ z' ∈ Z, (z - z') ^ s‖ * ‖H z‖ := by rw [hGH z, norm_mul]
    _ ≤ (2 * r) ^ (s * Z.card) * (B / (R - r) ^ (s * Z.card)) :=
        mul_le_mul hup hHz (norm_nonneg _) (by positivity)
    _ = B * (2 * r / (R - r)) ^ (s * Z.card) := by rw [div_pow]; ring

/-- Cauchy's estimate on the unit circle around `w`, combined with the Schwarz lemma. -/
theorem norm_iteratedDeriv_le_of_zeros {G : ℂ → ℂ} (hG : Differentiable ℂ G) (Z : Finset ℂ)
    (s : ℕ) (hs : ∀ w ∈ Z, (s : ℕ∞) ≤ analyticOrderAt G w) {r R B : ℝ} (hrR : r < R)
    (hZr : ∀ w ∈ Z, ‖w‖ ≤ r) (hB : ∀ w : ℂ, ‖w‖ = R → ‖G w‖ ≤ B) {c : ℂ} (hc : ‖c‖ + 1 ≤ r) :
    ‖iteratedDeriv s G c‖ ≤ s.factorial * (B * (2 * r / (R - r)) ^ (s * Z.card)) := by
  have hr : 0 ≤ r := le_trans (by positivity) hc
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s one_pos
    (c := c) (C := B * (2 * r / (R - r)) ^ (s * Z.card)) hG.diffContOnCl (fun z hz => by
      refine norm_le_of_zeros_pow hG Z s hs hr hrR hZr hB ?_
      have hz1 : ‖z - c‖ = 1 := by simpa [dist_eq_norm] using hz
      have := norm_le_norm_add_norm_sub' z c
      linarith)
  simpa using h

/-- Leibniz rule at a zero of order `≥ s`. -/
theorem iteratedDeriv_mul_eq_of_vanish {φ F : ℂ → ℂ} {w : ℂ} {s : ℕ}
    (hφ : ContDiffAt ℂ s φ w) (hF : ContDiffAt ℂ s F w)
    (hv : ∀ k < s, iteratedDeriv k F w = 0) :
    iteratedDeriv s (φ * F) w = φ w * iteratedDeriv s F w := by
  rw [iteratedDeriv_mul hφ hF, Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    rw [hv (s - i) (by have := Finset.mem_range.mp hi; omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h

end LSG.SL

end Candidate18

section Candidate19

-- LSG/SchneiderLang/Arith.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Arithmetic tools: Siegel's lemma and Liouville's inequality

* `siegel`: Mathlib's Siegel lemma over `𝓞 K` (`house.exists_ne_zero_int_vec_house_le`) in the
  simplified form `house ξ ≤ c (1 + c q A)` when there are at least twice as many unknowns as
  equations.
* `one_le_norm_mul_house_pow`: Liouville's inequality `1 ≤ |σ β| house(β)^{d-1}` for a nonzero
  algebraic integer `β` (copied from `StrongSix/Arith/Liouville.lean`, Apache 2.0).
-/

open NumberField Finset
open private c₁ c₂ c₂_nonneg from Mathlib.NumberTheory.NumberField.House

namespace LSG.SL

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_norm_algebraNorm_of_integral {β : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ β‖ := by
  let b : 𝓞 K := ⟨β, hβ⟩
  have hb0 : b ≠ 0 := fun h => hβ0 (congrArg Subtype.val h)
  have hn : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb0
  have hcast : ((Algebra.norm ℤ b : ℤ) : ℚ) = Algebra.norm ℚ β := Algebra.coe_norm_int b
  rw [← hcast, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

/-- **Liouville's inequality.** -/
theorem one_le_norm_mul_house_pow (β : 𝓞 K) (hβ0 : β ≠ 0) (σ : K →+* ℂ) :
    1 ≤ ‖σ (β : K)‖ * house (β : K) ^ (Module.finrank ℚ K - 1) := by
  have h0 : (β : K) ≠ 0 := fun h => hβ0 (RingOfIntegers.ext (by simpa using h))
  exact (one_le_norm_algebraNorm_of_integral β.2 h0).trans (norm_norm_le_norm_mul_house_pow _ σ)

/-- Real-power bound used to simplify Siegel's estimate. -/
theorem rpow_le_one_add {b t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : b ^ t ≤ 1 + b := by
  rcases le_total b 1 with h | h
  · exact (Real.rpow_le_one hb h ht0).trans (le_add_of_nonneg_right hb)
  · calc b ^ t ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ht1
      _ = b := Real.rpow_one b
      _ ≤ 1 + b := le_add_of_nonneg_left zero_le_one

variable (K) in
/-- **Siegel's lemma**, simplified. -/
theorem siegel : ∃ c : ℝ, 0 ≤ c ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
    (a : Matrix α β (𝓞 K)), a ≠ 0 → 0 < Fintype.card α →
      2 * Fintype.card α ≤ Fintype.card β → ∀ A : ℝ, 0 ≤ A →
        (∀ k l, house (a k l : K) ≤ A) →
          ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
            ∀ l, house (ξ l : K) ≤ c * (1 + c * Fintype.card β * A) := by
  classical
  have hc : 0 ≤ c₁ K := by unfold c₁; exact mul_nonneg (Nat.cast_nonneg _) (c₂_nonneg K)
  refine ⟨c₁ K, hc, ?_⟩
  intro α β _ _ a ha hp hpq A hA habs
  have hlt : Fintype.card α < Fintype.card β := by omega
  obtain ⟨ξ, hξ0, hξ, hb⟩ := house.exists_ne_zero_int_vec_house_le K a ha hp hlt rfl
    habs rfl
  refine ⟨ξ, hξ0, hξ, fun l => (hb l).trans ?_⟩
  have hqp : (0 : ℝ) < (Fintype.card β : ℝ) - Fintype.card α := by
    have : (Fintype.card α : ℝ) < Fintype.card β := by exact_mod_cast hlt
    linarith
  have ht0 : (0 : ℝ) ≤ (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - Fintype.card α) := by
    positivity
  have ht1 : (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - Fintype.card α) ≤ 1 := by
    rw [div_le_one hqp]
    have : (2 * Fintype.card α : ℝ) ≤ Fintype.card β := by exact_mod_cast hpq
    linarith
  exact mul_le_mul_of_nonneg_left (rpow_le_one_add (by positivity) ht0 ht1) hc

end LSG.SL

end Candidate19

section Candidate20

-- LSG/SchneiderLang/Core.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Schneider–Lang: the core argument

Fix a number field `K` with an embedding `σ : K → ℂ`, entire `gᵢ, h` of order `≤ ρ`, `fᵢ = gᵢ/h`
with `fᵢ' = Qᵢ(f)` on `{h ≠ 0}`, `f_{i₁}, f_{i₂}` algebraically independent, and `m > 4 [K:ℚ] ρ`
distinct points `w_j` with `h(w_j) ≠ 0`, `fᵢ(w_j) = σ(x_{ji})`. Then `False`.

Proof (Lang, *Introduction to transcendental numbers*, Ch. III):
1. rescale (`d₀`) so that the derivation `Dop Q̂` and the values `y_{ji} = d₀ x_{ji}` are integral;
2. Siegel: `F = ∑ ξ_{ab} (d₀f_{i₁})^a (d₀f_{i₂})^b`, `ξ ∈ 𝓞 K` not all `0`, vanishing to order `M`
   at all `w_j`;
3. `G = h^{2L} F` is entire and `≢ 0` (algebraic independence); let `s ≥ M` be the least order of
   `G` at the `w_j`, attained at `w_ν`;
4. `γ = Dop^s(P)(y_ν) ∈ 𝓞 K` is nonzero: Liouville gives a lower bound; Schwarz (radius
   `R = s^{1/(2ρ)}`) + Cauchy give an upper bound; `final_ineq` makes them incompatible.
-/

open MvPolynomial Finset NumberField Filter Topology Complex

namespace LSG.SL

set_option maxHeartbeats 4000000 in
theorem core {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {N : ℕ}
    (g : Fin N → ℂ → ℂ) (h : ℂ → ℂ) (ρ : ℕ) (hρ : 1 ≤ ρ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ i, Differentiable ℂ (g i)) (hh : Differentiable ℂ h)
    (hgC : ∀ i z, ‖g i z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ))
    (hhC : ∀ z, ‖h z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ))
    (Q : Fin N → MvPolynomial (Fin N) K)
    (hQ : ∀ i z, h z ≠ 0 →
      HasDerivAt (fun x => g i x / h x) (eval₂ σ (fun j => g j z / h z) (Q i)) z)
    (i₁ i₂ : Fin N)
    (hind : ∀ P : MvPolynomial (Fin 2) K,
      (∀ z, h z ≠ 0 → eval₂ σ ![g i₁ z / h z, g i₂ z / h z] P = 0) → P = 0)
    (m : ℕ) (hm : 4 * Module.finrank ℚ K * ρ < m) (w : Fin m → ℂ) (hw : Function.Injective w)
    (hwh : ∀ j, h (w j) ≠ 0) (x : Fin m → Fin N → K)
    (hx : ∀ j i, g i (w j) / h (w j) = σ (x j i)) : False := by
  classical
  set d := Module.finrank ℚ K with hd_def
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hm0 : 0 < m := by
    have : 0 < 4 * d * ρ := by positivity
    omega
  have hN : 0 < N := Fin.pos i₁
  /- Step 1: denominators, rescaling, constants. -/
  obtain ⟨d₀, hd₀1, hd₀int⟩ := exists_common_denom
    ((univ.image fun p : Fin m × Fin N => x p.1 p.2) ∪
      (univ.biUnion fun i => (Q i).support.image fun α => (Q i).coeff α))
  have hdx : ∀ j i, IsIntegral ℤ ((d₀ : K) * x j i) := fun j i =>
    hd₀int _ (mem_union_left _ (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩))
  have hdQ : ∀ i α, IsIntegral ℤ ((d₀ : K) * (Q i).coeff α) := by
    intro i α
    by_cases hα : α ∈ (Q i).support
    · exact hd₀int _ (mem_union_right _
        (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨α, hα, rfl⟩⟩))
    · rw [notMem_support_iff.mp hα, mul_zero]; exact isIntegral_zero
  set δ : ℕ := 1 + ∑ i, (Q i).totalDegree with hδ_def
  have hδQ : ∀ i, (Q i).totalDegree ≤ δ := fun i => by
    have := single_le_sum (f := fun i => (Q i).totalDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    omega
  choose Qh hQhdeg hQheval using fun i => exists_scaled σ (Q i) d₀ (hdQ i) (hδQ i)
  set φ : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K) with hφ
  set B : ℝ := 1 + ∑ i, hsum (Qh i) with hB_def
  have hB : ∀ i, hsum (Qh i) ≤ B := fun i => by
    have := single_le_sum (f := fun i => hsum (Qh i)) (fun _ _ => hsum_nonneg _) (mem_univ i)
    linarith
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ i, hsum (Qh i) := sum_nonneg fun _ _ => hsum_nonneg _
    linarith
  have hβ : 1 ≤ (N : ℝ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) hB1
  let y : Fin m → Fin N → 𝓞 K := fun j i => ⟨(d₀ : K) * x j i, hdx j i⟩
  have hφy : ∀ j i, φ (y j i) = (d₀ : ℂ) * σ (x j i) := by
    intro j i
    change σ ((d₀ : K) * x j i) = _
    rw [map_mul, map_natCast]
  set Y0 : ℝ := 1 + ∑ j, ∑ i, house ((y j i : 𝓞 K) : K) with hY0
  have hY : ∀ j i, house ((y j i : 𝓞 K) : K) ≤ Y0 := by
    intro j i
    have h1 := single_le_sum (f := fun i => house ((y j i : 𝓞 K) : K))
      (fun _ _ => house_nonneg _) (mem_univ i)
    have h2 := single_le_sum (f := fun j => ∑ i, house ((y j i : 𝓞 K) : K))
      (fun _ _ => sum_nonneg fun _ _ => house_nonneg _) (mem_univ j)
    linarith
  have hY1 : 1 ≤ Y0 := by
    have : 0 ≤ ∑ j, ∑ i, house ((y j i : 𝓞 K) : K) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => house_nonneg _
    linarith
  obtain ⟨c, hc0, hsiegel⟩ := siegel K
  set r : ℝ := 2 + ∑ j, ‖w j‖ with hr_def
  have hwr : ∀ j, ‖w j‖ + 1 ≤ r := by
    intro j
    have := single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    linarith
  have hr1 : 1 ≤ r := by
    have : 0 ≤ ∑ j, ‖w j‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set h₀ : ℝ := ∏ j, min 1 ‖h (w j)‖ with hh₀_def
  have hh₀pos : 0 < h₀ := prod_pos fun j _ => lt_min one_pos (norm_pos_iff.mpr (hwh j))
  have hmin0 : ∀ j ∈ (univ : Finset (Fin m)), 0 ≤ min 1 ‖h (w j)‖ :=
    fun j _ => le_min zero_le_one (norm_nonneg _)
  have hmin1 : ∀ j ∈ (univ : Finset (Fin m)), min 1 ‖h (w j)‖ ≤ 1 := fun j _ => min_le_left _ _
  have hh₀1 : h₀ ≤ 1 := prod_le_one hmin0 hmin1
  have hh₀le : ∀ j, h₀ ≤ ‖h (w j)‖ := by
    intro j
    rw [hh₀_def, ← mul_prod_erase univ (fun j => min 1 ‖h (w j)‖) (mem_univ j)]
    calc min 1 ‖h (w j)‖ * ∏ k ∈ univ.erase j, min 1 ‖h (w k)‖ ≤ min 1 ‖h (w j)‖ * 1 :=
          mul_le_mul_of_nonneg_left
            (prod_le_one (fun k hk => hmin0 k (mem_of_mem_erase hk))
              (fun k hk => hmin1 k (mem_of_mem_erase hk))) (hmin0 j (mem_univ j))
      _ ≤ ‖h (w j)‖ := by rw [mul_one]; exact min_le_right _ _
  /- Step 2: parameters. -/
  obtain ⟨n, hn2, hpar⟩ := final_ineq (d := d) (m := m) (ρ := ρ) (δ := δ) (d₀ := d₀)
    (β := N * B) (Y := Y0) (c := c) (C := C) (r := r) (h₀ := h₀) hd1 hρ hm hd₀1 hβ hY1 hc0 hC
    hr1 hh₀pos hh₀1
  set L : ℕ := 2 * m * n with hL
  set M : ℕ := m * n ^ 2 with hM
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  /- Step 3: Siegel's lemma. -/
  set Dk := Dop Qh with hDk
  let A : Matrix (Fin m × Fin M) (Fin L × Fin L) (𝓞 K) := fun jk ab =>
    eval (y jk.1) ((Dk ^ (jk.2 : ℕ)) (mon i₁ i₂ ab.1 ab.2))
  have hA0 : A ≠ 0 := by
    intro hA
    have h1 := congrFun (congrFun hA (⟨0, hm0⟩, ⟨0, hM1⟩)) (⟨0, hL1⟩, ⟨0, hL1⟩)
    simp [A, mon] at h1
  have hcardα : Fintype.card (Fin m × Fin M) = m * M := by simp
  have hcardβ : Fintype.card (Fin L × Fin L) = L * L := by simp
  have hentry : ∀ jk ab, house ((A jk ab : 𝓞 K) : K) ≤ Abd (N * B) Y0 δ L M := fun jk ab =>
    (house_entry_le Qh (by linarith) hB hQhdeg i₁ i₂ ab.1.isLt.le ab.2.isLt.le _ (y jk.1) hY1
      (hY jk.1)).trans (Abd_mono hβ hY1 δ L hL1 jk.2.isLt.le)
  have hAbd1 := one_le_Abd hβ hY1 δ L M hL1
  have hpq : 2 * Fintype.card (Fin m × Fin M) ≤ Fintype.card (Fin L × Fin L) := by
    rw [hcardα, hcardβ]
    calc 2 * (m * M) = 2 * (m * m * n * n) := by rw [hM]; ring
      _ ≤ 4 * (m * m * n * n) := Nat.mul_le_mul_right _ (by norm_num)
      _ = L * L := by rw [hL]; ring
  obtain ⟨ξ, hξ0, hξA, hξb⟩ := hsiegel A hA0 (by rw [hcardα]; positivity) hpq _
    (by linarith) hentry
  set Hs : ℝ := Hbd c L (Abd (N * B) Y0 δ L M) with hHs
  have hξH : ∀ ab, house ((ξ ab : 𝓞 K) : K) ≤ Hs := by
    intro ab
    have := hξb ab
    rw [hcardβ] at this
    exact this
  have hHs0 : 0 ≤ Hs := (house_nonneg _).trans (hξH (⟨0, hL1⟩, ⟨0, hL1⟩))
  /- Step 4: the auxiliary polynomial and functions. -/
  let Pc : MvPolynomial (Fin N) (𝓞 K) := ∑ ab : Fin L × Fin L, ξ ab • mon i₁ i₂ ab.1 ab.2
  have hDPc : ∀ k (yv : Fin N → 𝓞 K), eval yv ((Dk ^ k) Pc) =
      ∑ ab : Fin L × Fin L, ξ ab * eval yv ((Dk ^ k) (mon i₁ i₂ ab.1 ab.2)) := by
    intro k yv
    simp only [Pc, map_sum, map_smul, smul_eval]
  have hvan : ∀ j, ∀ k < M, eval (y j) ((Dk ^ k) Pc) = 0 := by
    intro j k hk
    have h1 := congrFun hξA (j, ⟨k, hk⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at h1
    rw [hDPc, ← h1]
    exact sum_congr rfl fun ab _ => mul_comm _ _
  let u : ℂ → Fin N → ℂ := fun z i => (d₀ : ℂ) * (g i z / h z)
  let F : ℂ → ℂ := fun z => eval₂ φ (u z) Pc
  set U : Set ℂ := {z | h z ≠ 0} with hU_def
  have hU : IsOpen U := isOpen_ne_fun hh.continuous continuous_const
  have hd₀C : (d₀ : ℂ) ≠ 0 := by exact_mod_cast (show d₀ ≠ 0 by omega)
  set c' : ℂ := ((d₀ : ℂ) ^ δ)⁻¹ with hc'
  have hu : ∀ z ∈ U, ∀ i, HasDerivAt (fun x => u x i) (c' * eval₂ φ (u z) (Qh i)) z := by
    intro z hz i
    have h1 := (hQ i z hz).const_mul (d₀ : ℂ)
    have h2 := hQheval i (fun j => g j z / h z)
    have hd : c' * eval₂ φ (u z) (Qh i) =
        (d₀ : ℂ) * eval₂ σ (fun j => g j z / h z) (Q i) := by
      change c' * eval₂ φ (fun i => (d₀ : ℂ) * (g i z / h z)) (Qh i) = _
      rw [h2, hc', pow_succ, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hd₀C)]
    rw [hd]
    exact h1
  have hFder : ∀ z ∈ U, ∀ k, iteratedDeriv k F z = c' ^ k * eval₂ φ (u z) ((Dk ^ k) Pc) :=
    fun z hz k => iteratedDeriv_eval₂_Dop φ Qh hU c' hu Pc k z hz
  have hFan : ∀ z ∈ U, AnalyticAt ℂ F z := by
    intro z hz
    have hdiff : DifferentiableOn ℂ F U := fun v hv =>
      (hasDerivAt_Dop φ Qh (hu v hv) Pc).differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (hU.mem_nhds hz)
  have huw : ∀ j, u (w j) = fun i => φ (y j i) := by
    intro j
    funext i
    change (d₀ : ℂ) * (g i (w j) / h (w j)) = _
    rw [hx j i, hφy]
  have hevw : ∀ j P, eval₂ φ (u (w j)) P = φ (eval (y j) P) := by
    intro j P
    rw [huw]
    change _ = φ (eval₂ (RingHom.id _) (y j) P)
    rw [hom_eval₂, RingHom.comp_id]
  let G : ℂ → ℂ := fun z => ∑ ab : Fin L × Fin L, φ (ξ ab) * (((d₀ : ℂ) * g i₁ z) ^ (ab.1 : ℕ) *
    ((d₀ : ℂ) * g i₂ z) ^ (ab.2 : ℕ) * h z ^ (2 * L - ab.1 - ab.2))
  have hGd : Differentiable ℂ G := by
    have h1 := hg i₁
    have h2 := hg i₂
    fun_prop
  have hFexp : ∀ z, F z = ∑ ab : Fin L × Fin L,
      φ (ξ ab) * (u z i₁ ^ (ab.1 : ℕ) * u z i₂ ^ (ab.2 : ℕ)) := by
    intro z
    simp only [F, Pc, eval₂_sum, smul_eq_C_mul, eval₂_mul, eval₂_C, mon, eval₂_pow, eval₂_X]
  have hGF : ∀ z ∈ U, G z = h z ^ (2 * L) * F z := by
    intro z hz
    have hz' : h z ≠ 0 := hz
    rw [hFexp, mul_sum]
    refine sum_congr rfl fun ab _ => ?_
    have hab : (ab.1 : ℕ) + ab.2 ≤ 2 * L := by
      have := ab.1.isLt; have := ab.2.isLt; omega
    have hpow : h z ^ (2 * L) = h z ^ (2 * L - ab.1 - ab.2) * h z ^ (ab.1 : ℕ) *
        h z ^ (ab.2 : ℕ) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    simp only [u, div_pow, mul_pow]
    field_simp
  /- Step 5: `G ≢ 0`. -/
  let P2 : MvPolynomial (Fin 2) K := ∑ ab : Fin L × Fin L,
    monomial (expo ab.1 ab.2) ((ξ ab : K) * (d₀ : K) ^ ((ab.1 : ℕ) + ab.2))
  have hd₀K : (d₀ : K) ≠ 0 := by exact_mod_cast (show d₀ ≠ 0 by omega)
  have hP2 : P2 ≠ 0 := by
    apply poly2_ne_zero
    intro h0
    apply hξ0
    funext ab
    have h1 := congrFun h0 ab
    simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', hd₀K, false_and, or_false] at h1
    simpa using h1
  have hP2eval : ∀ z, eval₂ σ ![g i₁ z / h z, g i₂ z / h z] P2 = F z := by
    intro z
    rw [hFexp]
    simp only [P2, eval₂_sum, eval₂_monomial_expo]
    refine sum_congr rfl fun ab _ => ?_
    simp only [u, map_mul, map_pow, map_natCast, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_pow, pow_add]
    rw [show φ (ξ ab) = σ ((ξ ab : 𝓞 K) : K) from rfl]
    ring
  obtain ⟨z₀, hz₀, hFz₀⟩ : ∃ z, h z ≠ 0 ∧ F z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP2 (hind P2 fun z hz => by rw [hP2eval]; exact hcon z hz)
  have hG0 : G ≠ 0 := by
    intro h0
    have h1 := congrFun h0 z₀
    rw [Pi.zero_apply, hGF z₀ hz₀] at h1
    exact mul_ne_zero (pow_ne_zero _ hz₀) hFz₀ h1
  have hGan : ∀ z, AnalyticAt ℂ G z := fun z => hGd.analyticAt z
  have hGtop : ∀ v, analyticOrderAt G v ≠ ⊤ := fun v h0 =>
    hG0 ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero v hGan).mp h0)
  /- Step 6: orders of vanishing. -/
  have hGev : ∀ z ∈ U, G =ᶠ[𝓝 z] (fun v => h v ^ (2 * L)) * F := fun z hz => by
    filter_upwards [hU.mem_nhds hz] with v hv using hGF v hv
  have hordGF : ∀ j, analyticOrderAt G (w j) = analyticOrderAt F (w j) := by
    intro j
    rw [analyticOrderAt_congr (hGev _ (hwh j)),
      analyticOrderAt_mul (show AnalyticAt ℂ (fun v => h v ^ (2 * L)) (w j) from
        (hh.analyticAt _).pow _) (hFan _ (hwh j)),
      (analyticOrderAt_eq_zero (f := fun v => h v ^ (2 * L)) (z₀ := w j)).mpr
        (Or.inr (pow_ne_zero _ (hwh j))), zero_add]
  have hordM : ∀ j, (M : ℕ∞) ≤ analyticOrderAt G (w j) := by
    intro j
    rw [hordGF, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hFan _ (hwh j))]
    intro k hk
    rw [hFder _ (hwh j), hevw, hvan j k hk, map_zero, mul_zero]
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨ν, -, hν⟩ := exists_min_image univ (fun j => analyticOrderNatAt G (w j)) univ_nonempty
  set s := analyticOrderNatAt G (w ν) with hs_def
  have hsord : ∀ j, (s : ℕ∞) ≤ analyticOrderAt G (w j) := by
    intro j
    rw [← Nat.cast_analyticOrderNatAt (hGtop (w j))]
    exact_mod_cast hν j (mem_univ _)
  have hsν : analyticOrderAt F (w ν) = s := by
    rw [← hordGF, hs_def, Nat.cast_analyticOrderNatAt (hGtop _)]
  have hMs : M ≤ s := by
    have h1 := hordM ν
    rw [← Nat.cast_analyticOrderNatAt (hGtop _)] at h1
    exact_mod_cast h1
  obtain ⟨hvanν, hnzν⟩ :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hFan _ (hwh ν))).mp hsν
  /- Step 7: the algebraic number `γ` and Liouville. -/
  set γ : 𝓞 K := eval (y ν) ((Dk ^ s) Pc) with hγ_def
  have hγF : iteratedDeriv s F (w ν) = c' ^ s * φ γ := by rw [hFder _ (hwh ν), hevw]
  have hγ0 : γ ≠ 0 := by
    intro h0
    apply hnzν
    rw [hγF, h0, map_zero, mul_zero]
  have hliou := one_le_norm_mul_house_pow γ hγ0 σ
  have hhouse : house ((γ : 𝓞 K) : K) ≤
      ((L * L : ℕ) : ℝ) * Hs * Abd (N * B) Y0 δ L s := by
    have e : ((γ : 𝓞 K) : K) = ∑ ab : Fin L × Fin L,
        ((ξ ab : 𝓞 K) : K) * ((eval (y ν) ((Dk ^ s) (mon i₁ i₂ ab.1 ab.2)) : 𝓞 K) : K) := by
      rw [hγ_def, hDPc]
      simp only [map_sum, map_mul]
    rw [e]
    refine (house_sum_le' _ _).trans ?_
    calc ∑ ab : Fin L × Fin L, house (((ξ ab : 𝓞 K) : K) *
          ((eval (y ν) ((Dk ^ s) (mon i₁ i₂ ab.1 ab.2)) : 𝓞 K) : K))
        ≤ ∑ _ab : Fin L × Fin L, Hs * Abd (N * B) Y0 δ L s :=
          sum_le_sum fun ab _ => (house_mul_le _ _).trans (mul_le_mul (hξH ab)
            (house_entry_le Qh (by linarith) hB hQhdeg i₁ i₂ ab.1.isLt.le ab.2.isLt.le s (y ν)
              hY1 (hY ν)) (house_nonneg _) hHs0)
      _ = ((L * L : ℕ) : ℝ) * Hs * Abd (N * B) Y0 δ L s := by
          rw [sum_const, card_univ, hcardβ, nsmul_eq_mul]; ring
  /- Step 8: the analytic upper bound. -/
  obtain ⟨h2r, hfin⟩ := hpar n le_rfl L M rfl rfl s hMs
  set R := Rad ρ s with hR_def
  have hrR : r < R := by linarith
  set E : ℝ := Real.exp (C * (1 + R) ^ ρ) with hE_def
  have hR0 : 0 < R := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set Bg : ℝ := ((L * L : ℕ) : ℝ) * Hs * (d₀ : ℝ) ^ (2 * L) * E ^ (2 * L) with hBg
  have hGR : ∀ v : ℂ, ‖v‖ = R → ‖G v‖ ≤ Bg := by
    intro v hv
    have hgv : ∀ i, ‖g i v‖ ≤ E := fun i => by
      have := hgC i v
      rwa [hv] at this
    have hhv : ‖h v‖ ≤ E := by
      have := hhC v
      rwa [hv] at this
    exact norm_G_le (fun ab => φ (ξ ab)) (fun ab => (norm_embedding_le_house _ σ).trans (hξH ab))
      _ _ _ hE1 d₀ hd₀1 (hgv i₁) (hgv i₂) hhv
  have hZ : (univ.image w).card = m := by
    rw [card_image_of_injective _ hw, card_univ, Fintype.card_fin]
  have hDG := norm_iteratedDeriv_le_of_zeros hGd (univ.image w) s
    (fun v hv => by obtain ⟨j, -, rfl⟩ := mem_image.mp hv; exact hsord j) hrR
    (fun v hv => by obtain ⟨j, -, rfl⟩ := mem_image.mp hv; linarith [hwr j]) hGR (hwr ν)
  rw [hZ] at hDG
  have hLeib : iteratedDeriv s G (w ν) = h (w ν) ^ (2 * L) * iteratedDeriv s F (w ν) := by
    rw [(hGev _ (hwh ν)).iteratedDeriv_eq s]
    exact iteratedDeriv_mul_eq_of_vanish (show AnalyticAt ℂ (fun v => h v ^ (2 * L)) (w ν) from
      (hh.analyticAt _).pow _).contDiffAt
      (hFan _ (hwh ν)).contDiffAt hvanν
  have hhν : h (w ν) ≠ 0 := hwh ν
  have hσγ : ‖σ ((γ : 𝓞 K) : K)‖ ≤ (d₀ : ℝ) ^ (δ * s) * s.factorial *
      (Bg * (2 * r / (R - r)) ^ (s * m)) / h₀ ^ (2 * L) := by
    have e1 : σ ((γ : 𝓞 K) : K) = (d₀ : ℂ) ^ (δ * s) * (iteratedDeriv s G (w ν) / h (w ν) ^ (2 * L)) := by
      rw [hLeib, mul_div_cancel_left₀ _ (pow_ne_zero _ hhν), hγF, hc', inv_pow, ← pow_mul,
        mul_comm δ s]
      change φ γ = _
      field_simp
    rw [e1, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    have hhpow : h₀ ^ (2 * L) ≤ ‖h (w ν)‖ ^ (2 * L) := pow_le_pow_left₀ hh₀pos.le (hh₀le ν) _
    have hnum0 : 0 ≤ (s.factorial : ℝ) * (Bg * (2 * r / (R - r)) ^ (s * m)) :=
      (norm_nonneg _).trans hDG
    calc (d₀ : ℝ) ^ (δ * s) * (‖iteratedDeriv s G (w ν)‖ / ‖h (w ν)‖ ^ (2 * L))
        ≤ (d₀ : ℝ) ^ (δ * s) * ((s.factorial : ℝ) * (Bg * (2 * r / (R - r)) ^ (s * m)) /
            h₀ ^ (2 * L)) := by
          gcongr
      _ = _ := by ring
  /- Step 9: contradiction. -/
  have hkey := hliou.trans (mul_le_mul hσγ (pow_le_pow_left₀ (house_nonneg _) hhouse _)
    (pow_nonneg (house_nonneg _) _) ((norm_nonneg _).trans hσγ))
  linarith

end LSG.SL

end Candidate20

section Candidate21

-- LSG/SchneiderLang/Main.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Schneider–Lang criterion

`LSG.schneiderLang : LSG.SchneiderLang`. Reduction to `LSG.SL.core`: make the order `ρ` a positive
integer and the growth constant common and nonnegative; if the set of `K`-points were infinite,
pick `4 [K:ℚ] ρ + 1` of them.
-/

open MvPolynomial

namespace LSG

theorem SL.exp_growth_le {C C' ρ : ℝ} {ρ' : ℕ} (hCC : C ≤ C') (hC' : 0 ≤ C') (hρ : ρ ≤ ρ')
    (t : ℝ) (ht : 0 ≤ t) : Real.exp (C * (1 + t) ^ ρ) ≤ Real.exp (C' * (1 + t) ^ ρ') := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith
  have h2 : (1 + t) ^ ρ ≤ (1 + t) ^ ρ' := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hρ
  have h3 : 0 ≤ (1 + t) ^ ρ := Real.rpow_nonneg (by linarith) _
  calc C * (1 + t) ^ ρ ≤ C' * (1 + t) ^ ρ := mul_le_mul_of_nonneg_right hCC h3
    _ ≤ C' * (1 + t) ^ ρ' := mul_le_mul_of_nonneg_left h2 hC'

/-- **The Schneider–Lang criterion** (Lang, *Introduction to transcendental numbers*, Ch. III,
Thm 1). -/
theorem schneiderLang : SchneiderLang := by
  intro K _ N g h ρ hg hh hgG hhG hQ hind
  classical
  have : NumberField K := ⟨⟩
  set σ : K →+* ℂ := algebraMap K ℂ with hσ
  by_contra hfin
  have hinf : Set.Infinite {w : ℂ | h w ≠ 0 ∧ ∀ i, ∃ k : K, g i w / h w = (k : ℂ)} := hfin
  -- order and growth constant
  set ρ' : ℕ := max 1 ⌈ρ⌉₊ with hρ'
  have hρ'1 : 1 ≤ ρ' := le_max_left _ _
  have hρρ' : ρ ≤ (ρ' : ℝ) :=
    (Nat.le_ceil ρ).trans (by exact_mod_cast le_max_right 1 ⌈ρ⌉₊)
  choose Cg hCg using hgG
  obtain ⟨Ch, hCh⟩ := hhG
  set C : ℝ := |Ch| + ∑ i, |Cg i| with hC
  have hC0 : 0 ≤ C := by positivity
  have hCgC : ∀ i, Cg i ≤ C := fun i => by
    have := Finset.single_le_sum (f := fun i => |Cg i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (Cg i), abs_nonneg Ch]
  have hChC : Ch ≤ C := by
    have : 0 ≤ ∑ i, |Cg i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [le_abs_self Ch]
  have hgC : ∀ i z, ‖g i z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ') := fun i z =>
    (hCg i z).trans (SL.exp_growth_le (hCgC i) hC0 hρρ' _ (norm_nonneg _))
  have hhC : ∀ z, ‖h z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ') := fun z =>
    (hCh z).trans (SL.exp_growth_le hChC hC0 hρρ' _ (norm_nonneg _))
  -- derivatives and independence in `eval₂` form
  choose Q hQ' using hQ
  have hQ'' : ∀ i z, h z ≠ 0 →
      HasDerivAt (fun x => g i x / h x) (eval₂ σ (fun j => g j z / h z) (Q i)) z := by
    intro i z hz
    simpa [aeval_def] using hQ' i z hz
  obtain ⟨i₁, i₂, hind'⟩ := hind
  have hind'' : ∀ P : MvPolynomial (Fin 2) K,
      (∀ z, h z ≠ 0 → eval₂ σ ![g i₁ z / h z, g i₂ z / h z] P = 0) → P = 0 := by
    intro P hP
    exact hind' P fun z hz => by rw [aeval_def]; exact hP z hz
  -- many points
  set m : ℕ := 4 * Module.finrank ℚ K * ρ' + 1 with hm
  obtain ⟨t, hts, htc⟩ := hinf.exists_subset_card_eq m
  let e : Fin m ≃ t := (t.equivFin.trans (finCongr htc)).symm
  let w : Fin m → ℂ := fun j => (e j : ℂ)
  have hw : Function.Injective w := Subtype.val_injective.comp e.injective
  have hwS : ∀ j, w j ∈ {w : ℂ | h w ≠ 0 ∧ ∀ i, ∃ k : K, g i w / h w = (k : ℂ)} :=
    fun j => hts (e j).2
  have hwh : ∀ j, h (w j) ≠ 0 := fun j => (hwS j).1
  choose x hx using fun j => (hwS j).2
  exact SL.core σ g h ρ' hρ'1 C hC0 hg hh hgC hhC Q hQ'' i₁ i₂ hind'' m (by omega) w hw hwh x
    (fun j i => hx j i)

end LSG

end Candidate21

section Candidate22

-- LSG/Schneider.lean
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Schneider's theorems on elliptic periods

For a period pair `L` with `g₂, g₃` algebraic and a nonzero period `ω`:
* `LSG.Schneider.period_transcendental_of` : `ω` is transcendental;
* `LSG.Schneider.period_div_pi_transcendental_of` : `ω / π` is transcendental;

both conditional on the Schneider–Lang criterion `LSG.SchneiderLang` and on
`LSG.WeierstrassOrderTwo L` (`℘`, `℘'` are quotients of entire functions of order `≤ 2`).

Proof (Lang, *Introduction to transcendental numbers*, Ch. III): reduce to `ω` primitive, so
that `ω/2 ∉ Λ`; the points `w_k = ω/2 + kω` (`k ∈ ℤ`) are pairwise distinct and off the lattice.
* If `ω ∈ Q̄`: the functions `(z, ℘, ℘')` over `K = ℚ(g₂, g₃, e, ω)`, `e = ℘(ω/2)`, take the
  values `(w_k, e, 0) ∈ K³` at every `w_k`.
* If `ω/π ∈ Q̄`: `λ = 2πi/ω ∈ Q̄`, and `(℘, ℘', exp (λz))` over `K = ℚ(g₂, g₃, e, λ)` take the
  values `(e, 0, -1)`.
In both cases Schneider–Lang allows only finitely many such points.
-/

open Complex Filter Topology PeriodPair Real

namespace LSG.Schneider

open LSG.Weierstrass

variable (L : PeriodPair)

/-! ### Growth helpers -/

lemma growthLE_two_mul {f h : ℂ → ℂ} (hf : ∃ a : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (a * (1 + ‖z‖) ^ (2 : ℝ)))
    (hh : GrowthLE 2 h) : GrowthLE 2 (fun z => f z * h z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨C, hC⟩ := hh
  refine ⟨a + C, fun z => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (ha z) (hC z) (norm_nonneg _) (Real.exp_pos _).le

lemma norm_le_exp_sq (z : ℂ) : ‖z‖ ≤ Real.exp (1 * (1 + ‖z‖) ^ (2 : ℝ)) := by
  rw [Real.rpow_two, one_mul]
  have h0 := norm_nonneg z
  have h1 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  have h2 := Real.add_one_le_exp ((1 + ‖z‖) ^ 2)
  linarith

lemma norm_cexp_le_exp_sq (c z : ℂ) : ‖cexp (c * z)‖ ≤ Real.exp (‖c‖ * (1 + ‖z‖) ^ (2 : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_two]
  apply Real.exp_le_exp.mpr
  have h0 := norm_nonneg z
  have hc := norm_nonneg c
  have h1 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  calc (c * z).re ≤ ‖c * z‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖z‖ := norm_mul _ _
    _ ≤ ‖c‖ * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h1 hc

/-! ### Small algebraic facts -/

lemma isAlgebraic_I : IsAlgebraic ℚ I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
  intro hp
  have := congrArg (Polynomial.coeff · 0) hp
  simp at this

/-- The points `ω/2 + kω` are pairwise distinct. -/
lemma injective_half_add_mul {ω : ℂ} (h0 : ω ≠ 0) :
    Function.Injective (fun k : ℤ => ω / 2 + k * ω) := by
  intro k l hkl
  simp only [add_right_inj] at hkl
  exact_mod_cast mul_right_cancel₀ h0 hkl

/-! ### The primitive cases -/

section Primitive

variable {L}
variable (hSL : SchneiderLang) (hW : WeierstrassOrderTwo L)
  (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃)
  {ω : ℂ} (hω : ω ∈ L.lattice) (h0 : ω ≠ 0) (h2 : ω / 2 ∉ L.lattice)
include hSL hW hg₂ hg₃ hω h0 h2

/-- Schneider's theorem, primitive case: `ω / π` is not algebraic. -/
theorem not_isAlgebraic_div_pi_primitive (halg : IsAlgebraic ℚ (ω / π)) : False := by
  obtain ⟨h, gP, gP', hh, hgP, hgP', Gh, GgP, GgP', hzero, hval⟩ := hW
  have hne : ∀ z, h z ≠ 0 → z ∉ L.lattice := fun z hz hm => hz ((hzero z).mpr hm)
  have hne' : ∀ z, z ∉ L.lattice → h z ≠ 0 := fun z hz h0 => hz ((hzero z).mp h0)
  set e := ℘[L] (ω / 2) with he_def
  have he : IsAlgebraic ℚ e := isAlgebraic_weierstrassP_half L hg₂ hg₃ hω h2
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlam_eq : 2 * (π : ℂ) * I / ω = 2 * I * (ω / π)⁻¹ := by field_simp
  have hlam : IsAlgebraic ℚ (2 * (π : ℂ) * I / ω) := by
    rw [hlam_eq]
    have h2' : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
    exact (h2'.mul isAlgebraic_I).mul (IsAlgebraic.inv_iff.mpr halg)
  set K := IntermediateField.adjoin ℚ ({L.g₂, L.g₃, e, 2 * (π : ℂ) * I / ω} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hg₂.isIntegral
    · exact hg₃.isIntegral
    · exact he.isIntegral
    · exact hlam.isIntegral)
  have m₂ : L.g₂ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have me : e ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have mlam : 2 * (π : ℂ) * I / ω ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hfin := hSL K 3 ![gP, gP', fun z => cexp (2 * π * I / ω * z) * h z] h 2
    (by
      intro i
      fin_cases i
      · exact hgP
      · exact hgP'
      · exact (differentiable_id.const_mul _).cexp.mul hh)
    hh
    (by
      intro i
      fin_cases i
      · exact GgP
      · exact GgP'
      · exact growthLE_two_mul ⟨_, norm_cexp_le_exp_sq _⟩ Gh)
    Gh
    (by
      intro i
      fin_cases i
      · refine ⟨MvPolynomial.X 1, fun z hz => ?_⟩
        simp only [MvPolynomial.aeval_X, Fin.isValue, Matrix.cons_val]
        rw [← (hval z (hne z hz)).2]
        refine (hasDerivAt_weierstrassP L (hne z hz)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_compl_lattice L).mem_nhds (hne z hz)] with x hx
        simp [← (hval x hx).1]
      · refine ⟨6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C (⟨L.g₂, m₂⟩ / 2), fun z hz => ?_⟩
        simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Fin.isValue, Matrix.cons_val, map_ofNat, map_div₀]
        change HasDerivAt (fun x => gP' x / h x)
          (6 * (gP z / h z) ^ 2 - L.g₂ / 2) z
        rw [← (hval z (hne z hz)).1]
        refine (hasDerivAt_derivWeierstrassP L (hne z hz)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_compl_lattice L).mem_nhds (hne z hz)] with x hx
        exact (hval x hx).2.symm
      · refine ⟨MvPolynomial.C ⟨2 * π * I / ω, mlam⟩ * MvPolynomial.X 2, fun z hz => ?_⟩
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Fin.isValue,
          Matrix.cons_val]
        change HasDerivAt (fun x => cexp (2 * π * I / ω * x) * h x / h x)
          (2 * π * I / ω * (cexp (2 * π * I / ω * z) * h z / h z)) z
        rw [mul_div_cancel_right₀ _ hz]
        have hd := ((hasDerivAt_id' z).const_mul (2 * π * I / ω)).cexp
        rw [mul_one, mul_comm (cexp (2 * π * I / ω * z)) (2 * π * I / ω)] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [hh.continuous.continuousAt.eventually_ne hz] with x hx
        exact mul_div_cancel_right₀ _ hx
        )
    ⟨0, 2, fun P hP => algIndep_weierstrassP_exp L h0 P fun z hz => by
      have := hP z (hne' z hz)
      simpa [mul_div_cancel_right₀ _ (hne' z hz), ← (hval z hz).1] using this⟩
  refine (Set.infinite_of_injective_forall_mem (injective_half_add_mul h0) ?_) hfin
  intro k
  have hw := half_add_mul_notMem L hω h2 k
  refine ⟨hne' _ hw, fun i => ?_⟩
  fin_cases i
  · refine ⟨⟨e, me⟩, ?_⟩
    simp [← (hval _ hw).1, weierstrassP_half_add_mul L hω k, he_def]
  · refine ⟨0, ?_⟩
    simp [← (hval _ hw).2, derivWeierstrassP_half_add_mul L hω k]
  · refine ⟨-1, ?_⟩
    have hexp : 2 * (π : ℂ) * I / ω * (ω / 2 + k * ω) = π * I + k * (2 * π * I) := by
      field_simp
    change cexp (2 * (π : ℂ) * I / ω * (ω / 2 + k * ω)) * h (ω / 2 + k * ω) /
      h (ω / 2 + k * ω) = _
    rw [mul_div_cancel_right₀ _ (hne' _ hw), hexp, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

end Primitive

end LSG.Schneider

end Candidate22

open Real Set

namespace OMA390388

noncomputable def periodIntegrand (x : ℝ) : ℝ :=
  (√(1 + 3 * cos x ^ 2))⁻¹

noncomputable def normalizedPeriod : ℝ :=
  (∫ x in (0 : ℝ)..π / 2, periodIntegrand x) / (π / 2)

lemma radicand_bounds (x : ℝ) : 1 ≤ 1 + 3 * cos x ^ 2 ∧ 1 + 3 * cos x ^ 2 ≤ 4 := by
  have h := sin_sq_add_cos_sq x
  constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (cos x)]

lemma continuous_periodIntegrand : Continuous periodIntegrand := by
  unfold periodIntegrand
  apply Continuous.inv₀ (by fun_prop)
  intro x
  exact (sqrt_pos.2 (zero_lt_one.trans_le (radicand_bounds x).1)).ne'

lemma periodIntegrand_bounds (x : ℝ) : 1 / 2 ≤ periodIntegrand x ∧ periodIntegrand x ≤ 1 := by
  have h₁ : (1 : ℝ) ≤ √(1 + 3 * cos x ^ 2) := by
    simpa using sqrt_le_sqrt (radicand_bounds x).1
  have h₂ : √(1 + 3 * cos x ^ 2) ≤ 2 := by
    apply (sqrt_le_left (by norm_num)).2
    norm_num
    exact (radicand_bounds x).2
  exact ⟨by simpa [periodIntegrand, one_div] using inv_anti₀ (zero_lt_one.trans_le h₁) h₂,
    by simpa [periodIntegrand] using inv_anti₀ zero_lt_one h₁⟩

theorem normalizedPeriod_bounds : 1 / 2 < normalizedPeriod ∧ normalizedPeriod < 1 := by
  have hπ : 0 < π / 2 := by positivity
  have hlo := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    (f := fun _ => (1 : ℝ) / 2) continuous_const.continuousOn
    continuous_periodIntegrand.continuousOn (fun x _ => (periodIntegrand_bounds x).1)
    ⟨π / 2, ⟨hπ.le, le_rfl⟩, by norm_num [periodIntegrand]⟩
  have hhi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    (g := fun _ => (1 : ℝ)) continuous_periodIntegrand.continuousOn
    continuous_const.continuousOn (fun x _ => (periodIntegrand_bounds x).2)
    ⟨0, ⟨le_rfl, hπ.le⟩, by
      norm_num [periodIntegrand, show (4 : ℝ) = 2 ^ 2 by norm_num]⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi
  exact ⟨(lt_div_iff₀ hπ).2 (by simpa [mul_comm] using hlo),
    (div_lt_iff₀ hπ).2 (by simpa [mul_comm] using hhi)⟩

theorem normalizedPeriod_legendre :
    normalizedPeriod =
      (∫ x in (0 : ℝ)..π / 2, (√(1 - 3 / 4 * sin x ^ 2))⁻¹) / π := by
  have hp (x : ℝ) :
      1 + 3 * cos x ^ 2 = 4 * (1 - 3 / 4 * sin x ^ 2) := by
    linarith [sin_sq_add_cos_sq x]
  unfold normalizedPeriod
  have hi :
      (∫ x in (0 : ℝ)..π / 2, periodIntegrand x) =
        ∫ x in (0 : ℝ)..π / 2, (1 / 2 : ℝ) * (√(1 - 3 / 4 * sin x ^ 2))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x _
    rw [periodIntegrand, hp, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num], mul_inv]
    rw [one_div]
  rw [hi, intervalIntegral.integral_const_mul]
  ring

example : OMA.R_mo_390388_R1.H2 ↔ Irrational normalizedPeriod := Iff.rfl

end OMA390388


namespace OMA390388.Rectangular

open Complex PeriodPair
open scoped ComplexConjugate

noncomputable def rect (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : PeriodPair where
  ω₁ := a
  ω₂ := b * I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] at hx hy
    exact ⟨hx.resolve_right ha.ne', hy.resolve_right hb.ne'⟩

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

lemma mem_rect {z : ℂ} :
    z ∈ (rect a b ha hb).lattice ↔ ∃ m n : ℤ, (m : ℂ) * a + n * (b * I) = z :=
  PeriodPair.mem_lattice

lemma real_notMem {t : ℝ} (ht : 0 < t) (hta : t < a) :
    (t : ℂ) ∉ (rect a b ha hb).lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := (mem_rect ha hb).1 hm
  have hr : (m : ℝ) * a = t := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re h
  have hm₀ : 0 < (m : ℝ) := (mul_pos_iff_of_pos_right ha).1 (hr ▸ ht)
  have hm₁ : (m : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ ha).1
    simpa [hr] using hta
  have h₀ : (0 : ℤ) < m := by exact_mod_cast hm₀
  have h₁ : m < 1 := by exact_mod_cast hm₁
  omega

lemma conj_mem {z : ℂ} (hz : z ∈ (rect a b ha hb).lattice) :
    conj z ∈ (rect a b ha hb).lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_rect ha hb).1 hz
  exact (mem_rect ha hb).2 ⟨m, -n, by simp⟩

def conjEquiv : (rect a b ha hb).lattice ≃ (rect a b ha hb).lattice where
  toFun l := ⟨conj l, conj_mem ha hb l.2⟩
  invFun l := ⟨conj l, conj_mem ha hb l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

lemma wp_conj (z : ℂ) :
    ℘[rect a b ha hb] (conj z) = conj (℘[rect a b ha hb] z) := by
  unfold weierstrassP
  rw [Complex.conj_tsum]
  rw [← (conjEquiv ha hb).tsum_eq
    (fun l => 1 / (conj z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)]
  simp [conjEquiv]

lemma rot_mem {z : ℂ} (hz : z ∈ (rect b a hb ha).lattice) :
    I * z ∈ (rect a b ha hb).lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_rect hb ha).1 hz
  refine (mem_rect ha hb).2 ⟨-n, m, ?_⟩
  push_cast
  linear_combination -(n : ℂ) * a * I_sq

lemma rot_inv_mem {z : ℂ} (hz : z ∈ (rect a b ha hb).lattice) :
    -(I * z) ∈ (rect b a hb ha).lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_rect ha hb).1 hz
  refine (mem_rect hb ha).2 ⟨n, -m, ?_⟩
  push_cast
  linear_combination (n : ℂ) * b * I_sq

def rotEquiv : (rect b a hb ha).lattice ≃ (rect a b ha hb).lattice where
  toFun l := ⟨I * l, rot_mem ha hb l.2⟩
  invFun l := ⟨-(I * l), rot_inv_mem ha hb l.2⟩
  left_inv l := by
    apply Subtype.ext
    change -(I * (I * (l : ℂ))) = l
    linear_combination -(l : ℂ) * I_sq
  right_inv l := by
    apply Subtype.ext
    change I * -(I * (l : ℂ)) = l
    linear_combination -(l : ℂ) * I_sq

lemma wp_rot (z : ℂ) :
    ℘[rect a b ha hb] (I * z) = -℘[rect b a hb ha] z := by
  unfold weierstrassP
  rw [← (rotEquiv ha hb).tsum_eq
    (fun l => 1 / (I * z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2), ← tsum_neg]
  congr 1
  funext l
  change 1 / (I * z - I * (l : ℂ)) ^ 2 - 1 / (I * (l : ℂ)) ^ 2 =
    -(1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, I_sq]
  simp only [neg_one_mul, div_neg]
  ring

end OMA390388.Rectangular


namespace OMA390388.Legendre

open Real Set Filter
open scoped Topology

noncomputable def kernel (m x : ℝ) : ℝ := (√(1 - m * sin x ^ 2))⁻¹

/-- The complete elliptic integral of the first kind with parameter m (modulus √m). -/
noncomputable def K (m : ℝ) : ℝ := ∫ x in (0 : ℝ)..π / 2, kernel m x

lemma rad_pos {m : ℝ} (hm : m < 1) (x : ℝ) : 0 < 1 - m * sin x ^ 2 := by
  by_cases hn : 0 ≤ m
  · have hs : sin x ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
    have := mul_le_mul_of_nonneg_left hs hn
    linarith
  · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (sq_nonneg (sin x))
    linarith

lemma continuous_kernel {m : ℝ} (hm : m < 1) : Continuous (kernel m) := by
  unfold kernel
  exact Continuous.inv₀ (by fun_prop) (fun x => (sqrt_pos.2 (rad_pos hm x)).ne')

lemma K_pos {m : ℝ} (hm : m < 1) : 0 < K m := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := kernel m) (show (0 : ℝ) < π / 2 by positivity)
    continuous_const.continuousOn (continuous_kernel hm).continuousOn ?_ ?_ |>.trans_eq' (by simp)
  · exact fun x _ => (inv_pos.2 (sqrt_pos.2 (rad_pos hm x))).le
  · exact ⟨0, ⟨le_rfl, by positivity⟩, inv_pos.2 (sqrt_pos.2 (rad_pos hm 0))⟩

lemma K_strictMono {m n : ℝ} (hmn : m < n) (hn : n < 1) : K m < K n := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0 : ℝ) < π / 2 by positivity) (continuous_kernel (hmn.trans hn)).continuousOn
    (continuous_kernel hn).continuousOn (fun x _ => ?_) ⟨π / 2, ⟨by positivity, le_rfl⟩, ?_⟩
  · exact inv_anti₀ (sqrt_pos.2 (rad_pos hn x))
      (sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right hmn.le (sq_nonneg (sin x))]))
  · unfold kernel
    apply inv_strictAnti₀ (sqrt_pos.2 (rad_pos hn _))
    apply sqrt_lt_sqrt (rad_pos hn _).le
    simpa using sub_lt_sub_left hmn 1

noncomputable def F (m u : ℝ) : ℝ := ∫ x in (0 : ℝ)..arcsin u, kernel m x

lemma continuous_F {m : ℝ} (hm : m < 1) : Continuous (F m) := by
  have hc := continuous_kernel hm
  have hc' (x : ℝ) : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, kernel m t) (kernel m x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (continuous_iff_continuousAt.mpr fun x => (hc' x).continuousAt).comp continuous_arcsin

@[simp] lemma F_zero (m : ℝ) : F m 0 = 0 := by simp [F]

@[simp] lemma F_one (m : ℝ) : F m 1 = K m := by simp [F, K]

lemma hasDerivAt_F {m u : ℝ} (hm : m < 1) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (F m) ((√(1 - m * u ^ 2))⁻¹ * (√(1 - u ^ 2))⁻¹) u := by
  have hc := continuous_kernel hm
  have hd : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, kernel m t) (kernel m (arcsin u)) (arcsin u) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hs : -1 ≤ u := by linarith [hu.1]
  have hh := hd.comp u (hasDerivAt_arcsin (by linarith [hu.1]) hu.2.ne)
  change HasDerivAt (F m) (kernel m (arcsin u) * _) u at hh
  rwa [kernel, sin_arcsin hs hu.2.le, one_div] at hh

/-- Integrate the cubic differential equation along a real branch from a double pole to e₁. -/
lemma elliptic_integral_of_branch {a e₁ e₂ e₃ : ℝ} (ha : 0 < a)
    (h₁₂ : e₂ < e₁) (h₂₃ : e₃ < e₂)
    {p q phi : ℝ → ℝ} (hphi : ContinuousOn phi (Icc 0 a))
    (hphi0 : phi 0 = 1) (hphip : ∀ t ∈ Ioc 0 a, phi t = t ^ 2 * (p t - e₃))
    (hend : p a = e₁) (hp : ∀ t ∈ Ioo 0 a, e₁ < p t)
    (hd : ∀ t ∈ Ioo 0 a, HasDerivAt p (q t) t)
    (hode : ∀ t ∈ Ioo 0 a, q t ^ 2 = 4 * (p t - e₁) * (p t - e₂) * (p t - e₃)) :
    K ((e₂ - e₃) / (e₁ - e₃)) = √(e₁ - e₃) * a := by
  let d := e₁ - e₃
  let m := (e₂ - e₃) / d
  have hd₀ : 0 < d := sub_pos.2 (h₂₃.trans h₁₂)
  have hm : m < 1 := (div_lt_one hd₀).2 (sub_lt_sub_right h₁₂ _)
  have hp' (t : ℝ) (ht : t ∈ Ioc 0 a) : e₁ ≤ p t := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (hp t ⟨ht.1, h⟩).le
    · rw [hend]
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 a) : 0 < p t - e₃ :=
    sub_pos.2 ((h₂₃.trans h₁₂).trans_le (hp' t ht))
  let u := fun t => √d * t / √(phi t)
  have hu (t : ℝ) (ht : t ∈ Ioc 0 a) : u t = √d / √(p t - e₃) := by
    dsimp [u]
    rw [hphip t ht, sqrt_mul (sq_nonneg t), sqrt_sq ht.1.le]
    have ht₀ := ht.1.ne'
    have hs₀ := (sqrt_pos.2 (hpos t ht)).ne'
    field_simp
  have hu₀ : u 0 = 0 := by simp [u]
  have hua : u a = 1 := by rw [hu a ⟨ha, le_rfl⟩, hend, div_self (sqrt_pos.2 hd₀).ne']
  have huc : ContinuousOn u (Icc 0 a) := by
    refine (continuousOn_const.mul continuousOn_id).div hphi.sqrt ?_
    rintro t ⟨ht₁, ht₂⟩
    apply (sqrt_pos.2 ?_).ne'
    rcases ht₁.eq_or_lt with h | h
    · rw [← h, hphi0]; norm_num
    · rw [hphip t ⟨h, ht₂⟩]
      exact mul_pos (pow_pos h _) (hpos _ ⟨h, ht₂⟩)
  have hui (t : ℝ) (ht : t ∈ Ioo 0 a) : u t ∈ Ioo 0 1 := by
    rw [hu t ⟨ht.1, ht.2.le⟩]
    refine ⟨div_pos (sqrt_pos.2 hd₀) (sqrt_pos.2 (hpos _ ⟨ht.1, ht.2.le⟩)), ?_⟩
    exact (div_lt_one (sqrt_pos.2 (hpos _ ⟨ht.1, ht.2.le⟩))).2
      (sqrt_lt_sqrt hd₀.le (sub_lt_sub_right (hp t ht) _))
  let ud := fun t => -(√d * (q t / (2 * √(p t - e₃)))) / (√(p t - e₃)) ^ 2
  have hud (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt u (ud t) t := by
    have hs := ((hd t ht).sub_const e₃).sqrt (hpos _ ⟨ht.1, ht.2.le⟩).ne'
    have hh := (hasDerivAt_const t (√d)).div hs (sqrt_pos.2 (hpos _ ⟨ht.1, ht.2.le⟩)).ne'
    simp only [zero_mul, zero_sub] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hu s ⟨hs.1, hs.2.le⟩
  let f := fun t => F m (u t)
  have hf : ContinuousOn f (Icc 0 a) := (continuous_F hm).comp_continuousOn huc
  let fd := fun t => ((√(1 - m * u t ^ 2))⁻¹ * (√(1 - u t ^ 2))⁻¹) * ud t
  have hfd (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt f (fd t) t :=
    (hasDerivAt_F hm (hui t ht)).comp t (hud t ht)
  obtain ⟨t, ht, hdt⟩ := exists_hasDerivAt_eq_slope f fd ha hf hfd
  have hK : fd t = K m / a := by simpa [f, hu₀, hua] using hdt
  have hsq : (fd t) ^ 2 = d := by
    have hpos' := hpos t ⟨ht.1, ht.2.le⟩
    have hu1 := (hui t ht).2
    have hu0 := (hui t ht).1
    have hrad₁ : 0 < 1 - u t ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hu1) (show 0 < 1 + u t by linarith)]
    have hrad₂ : 0 < 1 - m * u t ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hm) (sq_pos_of_pos hu0)]
    have hU : u t ^ 2 = d / (p t - e₃) := by
      rw [hu t ⟨ht.1, ht.2.le⟩, div_pow, sq_sqrt hd₀.le, sq_sqrt hpos'.le]
    have hUD : ud t ^ 2 = d * (1 - u t ^ 2) * (1 - m * u t ^ 2) := by
      dsimp [ud]
      rw [div_pow, neg_sq, mul_pow, div_pow, mul_pow, sq_sqrt hd₀.le,
        sq_sqrt hpos'.le, hU, hode t ht]
      dsimp [m, d]
      have hd_ne : e₁ - e₃ ≠ 0 := hd₀.ne'
      have hp_ne := hpos'.ne'
      field_simp [hd_ne, hp_ne]
      ring
    change (((√(1 - m * u t ^ 2))⁻¹ * (√(1 - u t ^ 2))⁻¹) * ud t) ^ 2 = d
    rw [mul_pow, mul_pow, inv_pow, inv_pow, sq_sqrt hrad₁.le, sq_sqrt hrad₂.le, hUD]
    field_simp [hrad₁.ne', hrad₂.ne']
  have hs : K m / a = √d := by
    have h := sq_sqrt hd₀.le
    rw [hK] at hsq
    nlinarith [div_pos (K_pos hm) ha, sqrt_nonneg d]
  exact ((div_eq_iff ha.ne').1 hs)

end OMA390388.Legendre


namespace OMA390388.Rectangular

open Complex PeriodPair Real Set Filter LSG.Weierstrass
open scoped ComplexConjugate Topology

noncomputable def pt (L : PeriodPair) (u v : ℚ) : ℂ := u * L.ω₁ + v * L.ω₂

lemma pt_mem (L : PeriodPair) (u v : ℚ) :
    pt L u v ∈ L.lattice ↔ u.den = 1 ∧ v.den = 1 :=
  L.mul_ω₁_add_mul_ω₂_mem_lattice

lemma pt_add (L : PeriodPair) (u v u' v' : ℚ) :
    pt L (u + u') (v + v') = pt L u v + pt L u' v' := by
  simp only [pt, Rat.cast_add]
  ring

lemma pt_sub (L : PeriodPair) (u v u' v' : ℚ) :
    pt L (u - u') (v - v') = pt L u v - pt L u' v' := by
  simp only [pt, Rat.cast_sub]
  ring

lemma wp_pt_ne (L : PeriodPair) (u v u' v' : ℚ)
    (h₁ : ¬ (u.den = 1 ∧ v.den = 1)) (h₂ : ¬ (u'.den = 1 ∧ v'.den = 1))
    (hs : ¬ ((u - u').den = 1 ∧ (v - v').den = 1))
    (ha : ¬ ((u + u').den = 1 ∧ (v + v').den = 1)) :
    ℘[L] (pt L u v) ≠ ℘[L] (pt L u' v') := by
  intro h
  have h₁' := (pt_mem L u v).not.mpr h₁
  have h₂' := (pt_mem L u' v').not.mpr h₂
  rcases (weierstrassP_eq_iff L h₂' h₁').mp h with hd | hd
  · exact hs ((pt_mem L _ _).1 (by rwa [pt_sub]))
  · exact ha ((pt_mem L _ _).1 (by rwa [pt_add]))

lemma cubic_at_pt (L : PeriodPair) (u v : ℚ)
    (h : ¬ (u.den = 1 ∧ v.den = 1))
    (h₂ : (u + u).den = 1 ∧ (v + v).den = 1) :
    4 * ℘[L] (pt L u v) ^ 3 - L.g₂ * ℘[L] (pt L u v) - L.g₃ = 0 := by
  have hp : (pt L u v + pt L u v) / 2 = pt L u v := by ring
  have hn := (pt_mem L u v).not.mpr h
  have hmem : pt L u v + pt L u v ∈ L.lattice := by
    rw [← pt_add]
    exact (pt_mem L _ _).2 h₂
  have hz := derivWeierstrassP_half L hmem
  rw [hp] at hz
  simpa [hz] using (L.derivWeierstrassP_sq _ hn).symm

noncomputable def root (L : PeriodPair) (u v : ℚ) : ℝ := (℘[L] (pt L u v)).re

lemma cubic_coefficients {u v w A B : ℂ}
    (hu : 4 * u ^ 3 - A * u - B = 0) (hv : 4 * v ^ 3 - A * v - B = 0)
    (hw : 4 * w ^ 3 - A * w - B = 0) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    u + v + w = 0 ∧ A = -4 * (u * v + u * w + v * w) ∧ B = 4 * u * v * w := by
  have hp (y : ℂ) (hy : 4 * y ^ 3 - A * y - B = 0) (hn : u ≠ y) :
      A = 4 * (u ^ 2 + u * y + y ^ 2) := by
    have hh : (u - y) * (A - 4 * (u ^ 2 + u * y + y ^ 2)) = 0 := by
      linear_combination hy - hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn))
  have h₁ := hp v hv huv
  have h₂ := hp w hw huw
  have hh : (v - w) * (u + v + w) = 0 := by linear_combination (h₂ - h₁) / 4
  have hsum := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hvw)
  have hw' : w = -u - v := by linear_combination hsum
  refine ⟨hsum, ?_, ?_⟩
  · rw [h₁, hw']
    ring
  · have hB : B = 4 * u ^ 3 - A * u := by linear_combination -hu
    rw [hB, h₁, hw']
    ring

section

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

lemma wp_pt_ofReal (u v : ℚ) (hv : (-v - v).den = 1) :
    ℘[rect a b ha hb] (pt (rect a b ha hb) u v) = (root (rect a b ha hb) u v : ℂ) := by
  let L := rect a b ha hb
  let z := pt L u v
  have h : conj z = z + pt L 0 (-v - v) := by
    simp [z, L, pt, rect]
    ring
  have hm : pt L 0 (-v - v) ∈ L.lattice := (pt_mem L _ _).2 ⟨by decide, hv⟩
  have hc := wp_conj ha hb z
  rw [h, L.weierstrassP_add_coe z ⟨_, hm⟩] at hc
  exact (conj_eq_iff_re.mp hc.symm).symm

lemma root_ne (u v u' v' : ℚ) (hv : (-v - v).den = 1) (hv' : (-v' - v').den = 1)
    (h₁ : ¬ (u.den = 1 ∧ v.den = 1)) (h₂ : ¬ (u'.den = 1 ∧ v'.den = 1))
    (hs : ¬ ((u - u').den = 1 ∧ (v - v').den = 1))
    (hadd : ¬ ((u + u').den = 1 ∧ (v + v').den = 1)) :
    root (rect a b ha hb) u v ≠ root (rect a b ha hb) u' v' := by
  intro h
  apply wp_pt_ne _ _ _ _ _ h₁ h₂ hs hadd
  rw [wp_pt_ofReal ha hb u v hv, wp_pt_ofReal ha hb u' v' hv', h]

lemma root_rot (u v : ℚ) :
    root (rect b a hb ha) u v = -root (rect a b ha hb) (-v) u := by
  have hz : I * pt (rect b a hb ha) u v = pt (rect a b ha hb) (-v) u := by
    simp [pt, rect]
    linear_combination (v : ℂ) * a * I_sq
  have h := congrArg Complex.re (wp_rot ha hb (pt (rect b a hb ha) u v))
  rw [hz, neg_re] at h
  change root (rect a b ha hb) (-v) u = -root (rect b a hb ha) u v at h
  linarith

lemma root_shift (u v : ℚ) :
    root (rect a b ha hb) (u + 1) v = root (rect a b ha hb) u v := by
  let L := rect a b ha hb
  have hz : pt L (u + 1) v = pt L u v + L.ω₁ := by
    simp only [pt, Rat.cast_add, Rat.cast_one]
    ring
  change (℘[L] (pt L (u + 1) v)).re = (℘[L] (pt L u v)).re
  rw [hz]
  exact congrArg Complex.re (L.weierstrassP_add_coe (pt L u v) ⟨_, L.ω₁_mem_lattice⟩)

end

noncomputable def e₁ (L : PeriodPair) : ℝ := root L (1 / 2) 0
noncomputable def e₂ (L : PeriodPair) : ℝ := root L (1 / 2) (1 / 2)
noncomputable def e₃ (L : PeriodPair) : ℝ := root L 0 (1 / 2)

lemma coeffs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let L := rect a b ha hb
    e₁ L + e₂ L + e₃ L = 0 ∧
      L.g₂ = -4 * ((e₁ L : ℂ) * e₂ L + (e₁ L : ℂ) * e₃ L + (e₂ L : ℂ) * e₃ L) ∧
      L.g₃ = 4 * (e₁ L : ℂ) * e₂ L * e₃ L := by
  let L := rect a b ha hb
  have hroot (u v : ℚ) (hr : (-v - v).den = 1)
      (h : ¬ (u.den = 1 ∧ v.den = 1)) (h₂ : (u + u).den = 1 ∧ (v + v).den = 1) :
      4 * (root L u v : ℂ) ^ 3 - L.g₂ * root L u v - L.g₃ = 0 := by
    rw [← wp_pt_ofReal ha hb u v hr]
    exact cubic_at_pt L u v h h₂
  have h12 : e₁ L ≠ e₂ L :=
    root_ne ha hb _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : e₁ L ≠ e₃ L :=
    root_ne ha hb _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : e₂ L ≠ e₃ L :=
    root_ne ha hb _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h₁, h₂, h₃⟩ := cubic_coefficients
    (hroot (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hroot (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hroot 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (Complex.ofReal_injective.ne h12) (Complex.ofReal_injective.ne h13) (Complex.ofReal_injective.ne h23)
  exact ⟨by exact_mod_cast h₁, h₂, h₃⟩

noncomputable def p (L : PeriodPair) (t : ℝ) : ℝ := (℘[L] (t : ℂ)).re
noncomputable def q (L : PeriodPair) (t : ℝ) : ℝ := (℘'[L] (t : ℂ)).re
noncomputable def phi (L : PeriodPair) (t : ℝ) : ℝ :=
  t ^ 2 * (L.weierstrassPExcept 0 (t : ℂ)).re + 1

lemma p_ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ℘[rect a b ha hb] (t : ℂ) = (p (rect a b ha hb) t : ℂ) := by
  have h := wp_conj ha hb (t : ℂ)
  rw [conj_ofReal] at h
  exact (conj_eq_iff_re.mp h.symm).symm

lemma q_ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ℘'[rect a b ha hb] (t : ℂ) = (q (rect a b ha hb) t : ℂ) := by
  let L := rect a b ha hb
  have h := (conjEquiv ha hb).tsum_eq (fun l =>
    (2 : ℂ) / ((t : ℂ) - (l : ℂ)) ^ 3)
  have hc : conj (℘'[L] (t : ℂ)) = ℘'[L] (t : ℂ) := by
    unfold derivWeierstrassP
    rw [map_neg, Complex.conj_tsum]
    simp only [map_div₀, map_ofNat, map_pow, map_sub, Complex.conj_ofReal]
    congr 1
  exact (Complex.conj_eq_iff_re.mp hc).symm

lemma phi_eq (L : PeriodPair) {t : ℝ} (ht : t ≠ 0) : phi L t = t ^ 2 * p L t := by
  have h := congrArg Complex.re (weierstrassP_eq_except_zero L (t : ℂ))
  rw [show (1 : ℂ) / (t : ℂ) ^ 2 = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.ofReal_re] at h
  rw [phi, p, h]
  field_simp

lemma continuousAt_phi (L : PeriodPair) {t : ℝ} (h : (t : ℂ) ∉ (L.lattice : Set ℂ) \ {0}) :
    ContinuousAt (phi L) t := by
  have hw := (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp
    Complex.continuous_ofReal.continuousAt
  exact ((continuousAt_id.pow 2).mul (Complex.continuous_re.continuousAt.comp hw)).add continuousAt_const

lemma tends_p (L : PeriodPair) : Tendsto (p L) (𝓝[>] (0 : ℝ)) atTop := by
  have h0 : phi L 0 = 1 := by simp [phi]
  have hφ : Tendsto (phi L) (𝓝[>] 0) (𝓝 1) := by
    rw [← h0]
    exact (continuousAt_phi L (by simp)).tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  refine (hφ.pos_mul_atTop one_pos hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [phi_eq L ht.ne']
  field_simp [ht.ne']

lemma limit_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p (rect a b ha hb) (a / 2) = e₁ (rect a b ha hb) := by
  unfold p e₁ root
  congr 2
  simp [pt, rect]
  ring

lemma hasDerivAt_p {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ}
    (ht : 0 < t) (ht' : t < a) :
    HasDerivAt (p (rect a b ha hb)) (q (rect a b ha hb) t) t :=
  (hasDerivAt_weierstrassP _ (real_notMem ha hb ht ht')).real_of_complex

lemma above_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {e t : ℝ}
    (he : 4 * (e : ℂ) ^ 3 - (rect a b ha hb).g₂ * e - (rect a b ha hb).g₃ = 0)
    (ht : t ∈ Ioo 0 (a / 2)) : e < p (rect a b ha hb) t := by
  let L := rect a b ha hb
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (a / 2) := Ioo_mem_nhdsGT (half_pos ha)
  obtain ⟨t₀, ht₀, ht₀'⟩ := (hnear.and ((tends_p L).eventually_gt_atTop e)).exists
  by_contra! hh
  have hsubset : uIcc t t₀ ⊆ Ioo 0 (a / 2) := ordConnected_Ioo.uIcc_subset ht ht₀
  have hc : ContinuousOn (p L) (uIcc t t₀) := fun x hx =>
    (hasDerivAt_p ha hb (hsubset hx).1 ((hsubset hx).2.trans (half_lt_self ha))).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hp⟩ := intermediate_value_uIcc hc (mem_uIcc.2 (Or.inl ⟨hh, ht₀'.le⟩))
  have hc' := hsubset hc
  have hn := real_notMem ha hb hc'.1 (hc'.2.trans (half_lt_self ha))
  have hz := L.derivWeierstrassP_sq (c : ℂ) hn
  rw [p_ofReal ha hb, hp, he] at hz
  have hz' := (derivWeierstrassP_eq_zero_iff L hn).1 ((pow_eq_zero_iff two_ne_zero).1 hz)
  have hntwo := real_notMem ha hb (t := 2 * c) (by linarith [hc'.1]) (by linarith [hc'.2])
  push_cast at hntwo
  exact hntwo hz'

lemma e₁_ge_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {e : ℝ}
    (he : 4 * (e : ℂ) ^ 3 - (rect a b ha hb).g₂ * e - (rect a b ha hb).g₃ = 0) :
    e ≤ e₁ (rect a b ha hb) := by
  rw [← limit_half ha hb]
  have hc := (hasDerivAt_p ha hb (half_pos ha) (half_lt_self ha)).continuousAt
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / 2))))
  filter_upwards [Ioo_mem_nhdsLT (half_pos ha)] with t ht
  exact (above_root ha hb he ht).le

lemma factored_cubic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    let L := rect a b ha hb
    4 * z ^ 3 - L.g₂ * z - L.g₃ = 4 * (z - e₁ L) * (z - e₂ L) * (z - e₃ L) := by
  let L := rect a b ha hb
  obtain ⟨hs, h₂, h₃⟩ := coeffs ha hb
  have hs' : (e₁ L : ℂ) + e₂ L + e₃ L = 0 := by exact_mod_cast hs
  change 4 * z ^ 3 - L.g₂ * z - L.g₃ = _
  rw [h₂, h₃]
  linear_combination (4 * z ^ 2) * hs'

lemma roots_ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let L := rect a b ha hb
    e₃ L < e₂ L ∧ e₂ L < e₁ L := by
  have first_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      let L := rect a b ha hb
      e₂ L < e₁ L := by
    let L := rect a b ha hb
    have he : 4 * (e₂ L : ℂ) ^ 3 - L.g₂ * e₂ L - L.g₃ = 0 := by
      rw [factored_cubic ha hb]
      simp [L]
    apply lt_of_le_of_ne (e₁_ge_root ha hb he)
    exact (root_ne ha hb (1/2) 0 (1/2) (1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have hrot₁ : e₁ (rect b a hb ha) = -e₃ (rect a b ha hb) := by
    simpa [e₁, e₃] using root_rot ha hb (1 / 2) 0
  have hrot₂ : e₂ (rect b a hb ha) = -e₂ (rect a b ha hb) := by
    have h := root_rot ha hb (1 / 2) (1 / 2)
    rw [← root_shift ha hb (-(1 / 2)) (1 / 2)] at h
    norm_num at h
    exact h
  have hh := first_ge hb ha
  change e₂ (rect b a hb ha) < e₁ (rect b a hb ha) at hh
  rw [hrot₁, hrot₂] at hh
  exact ⟨neg_lt_neg_iff.mp hh, first_ge ha hb⟩

lemma e_rot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let L := rect a b ha hb
    let R := rect b a hb ha
    e₁ R = -e₃ L ∧ e₂ R = -e₂ L ∧ e₃ R = -e₁ L := by
  have hrot₁ : e₁ (rect b a hb ha) = -e₃ (rect a b ha hb) := by
    simpa [e₁, e₃] using root_rot ha hb (1 / 2) 0
  have hrot₂ : e₂ (rect b a hb ha) = -e₂ (rect a b ha hb) := by
    have h := root_rot ha hb (1 / 2) (1 / 2)
    rw [← root_shift ha hb (-(1 / 2)) (1 / 2)] at h
    norm_num at h
    exact h
  have hrot₃ : e₃ (rect b a hb ha) = -e₁ (rect a b ha hb) := by
    have h := root_rot ha hb 0 (1 / 2)
    rw [← root_shift ha hb (-(1 / 2)) 0] at h
    norm_num at h
    exact h
  exact ⟨hrot₁, hrot₂, hrot₃⟩

/-- The real half-period formula for a rectangular lattice. -/
lemma modulus_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let L := rect a b ha hb
    Legendre.K ((e₂ L - e₃ L) / (e₁ L - e₃ L)) = √(e₁ L - e₃ L) * (a / 2) := by
  let L := rect a b ha hb
  obtain ⟨h₂₃, h₁₂⟩ := roots_ordered ha hb
  refine Legendre.elliptic_integral_of_branch (half_pos ha) h₁₂ h₂₃
    (p := p L) (q := q L) (phi := fun t => phi L t - t ^ 2 * e₃ L)
    ?_ (by simp [phi]) ?_ (limit_half ha hb) ?_ ?_ ?_
  · apply ContinuousOn.sub _ (continuousOn_id.pow 2 |>.mul continuousOn_const)
    intro t ht
    apply (continuousAt_phi L ?_).continuousWithinAt
    rintro ⟨hn, hnot⟩
    have htne : (t : ℂ) ≠ 0 := by simpa using hnot
    have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (Complex.ofReal_ne_zero.mp htne).symm
    exact real_notMem ha hb ht₀ (ht.2.trans_lt (half_lt_self ha)) hn
  · intro t ht
    rw [phi_eq L ht.1.ne']
    ring
  · intro t ht
    refine above_root ha hb ?_ ht
    rw [factored_cubic ha hb]
    simp
  · intro t ht
    exact hasDerivAt_p ha hb ht.1 (ht.2.trans (half_lt_self ha))
  · intro t ht
    have h := L.derivWeierstrassP_sq (t : ℂ)
      (real_notMem ha hb ht.1 (ht.2.trans (half_lt_self ha)))
    rw [factored_cubic ha hb, p_ofReal ha hb, q_ofReal ha hb] at h
    exact_mod_cast h

end OMA390388.Rectangular


namespace OMA390388.Legendre

/-- Comparing two complementary first kind integrals fixes both their parameter and scale. -/
lemma modulus_and_scale_unique {m n s : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hn₀ : 0 < n) (hn₁ : n < 1)
    (h₁ : K m = s * K n) (h₂ : K (1 - m) = s * K (1 - n)) :
    m = n ∧ s = 1 := by
  have hK₁ : 0 < K n := K_pos hn₁
  have hK₂ : 0 < K (1 - n) := K_pos (by linarith)
  have hmn : m = n := by
    rcases lt_trichotomy m n with hl | he | hg
    · have hl' : K m < K n := K_strictMono hl hn₁
      have hg' : K (1 - n) < K (1 - m) := K_strictMono (by linarith) (by linarith)
      have hl'' : s < 1 := (mul_lt_mul_iff_left₀ hK₁).1 (by simpa only [one_mul, ← h₁] using hl')
      have hg'' : 1 < s := (mul_lt_mul_iff_left₀ hK₂).1 (by simpa only [one_mul, ← h₂] using hg')
      exact (lt_asymm hl'' hg'').elim
    · exact he
    · have hg' : K n < K m := K_strictMono hg hm₁
      have hl' : K (1 - m) < K (1 - n) := K_strictMono (by linarith) (by linarith)
      have hg'' : 1 < s := (mul_lt_mul_iff_left₀ hK₁).1 (by simpa only [one_mul, ← h₁] using hg')
      have hl'' : s < 1 := (mul_lt_mul_iff_left₀ hK₂).1 (by simpa only [one_mul, ← h₂] using hl')
      exact (lt_asymm hl'' hg'').elim
  refine ⟨hmn, ?_⟩
  rw [hmn] at h₁
  exact mul_right_cancel₀ hK₁.ne' (h₁.symm.trans (one_mul _).symm)

end OMA390388.Legendre


namespace OMA390388

open Complex PeriodPair Real Rectangular Legendre

lemma kernel_K_three_quarters :
    normalizedPeriod = K (3 / 4) / π :=
  normalizedPeriod_legendre

noncomputable def targetLattice : PeriodPair :=
  rect (2 * K (3 / 4)) (2 * K (1 / 4))
    (mul_pos two_pos (K_pos (by norm_num))) (mul_pos two_pos (K_pos (by norm_num)))

/-- Compare both generators to fix the scale and the three roots of the differential equation. -/
lemma targetLattice_invariants : targetLattice.g₂ = 13 / 12 ∧ targetLattice.g₃ = -35 / 216 := by
  let a := 2 * K (3 / 4)
  let b := 2 * K (1 / 4)
  have hK₁ : 0 < K (3 / 4) := K_pos (by norm_num)
  have hK₂ : 0 < K (1 / 4) := K_pos (by norm_num)
  have ha : 0 < a := mul_pos two_pos hK₁
  have hb : 0 < b := mul_pos two_pos hK₂
  let L := rect a b ha hb
  let d := e₁ L - e₃ L
  let m := (e₂ L - e₃ L) / d
  obtain ⟨h₂₃, h₁₂⟩ := roots_ordered ha hb
  have hd : 0 < d := sub_pos.2 (h₂₃.trans h₁₂)
  have hm₀ : 0 < m := div_pos (sub_pos.2 h₂₃) hd
  have hm₁ : m < 1 := (div_lt_one hd).2 (sub_lt_sub_right h₁₂ _)
  have hreal : K m = √d * K (3 / 4) := by
    have h := modulus_eq ha hb
    change K m = √d * (a / 2) at h
    rwa [show a / 2 = K (3 / 4) by dsimp [a]; ring] at h
  have himag : K (1 - m) = √d * K (1 / 4) := by
    let L' := rect b a hb ha
    have h := modulus_eq hb ha
    change K ((e₂ L' - e₃ L') / (e₁ L' - e₃ L')) = √(e₁ L' - e₃ L') * (b / 2) at h
    have hr := e_rot ha hb
    change e₁ L' = -e₃ L ∧ e₂ L' = -e₂ L ∧ e₃ L' = -e₁ L at hr
    rw [hr.1, hr.2.1, hr.2.2, show -e₃ L - -e₁ L = d by dsimp [d]; ring,
      show b / 2 = K (1 / 4) by dsimp [b]; ring] at h
    have harg : (-e₂ L - -e₁ L) / d = 1 - m := by
      dsimp [m]
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd.ne']
      dsimp [d]
      ring
    rwa [harg] at h
  obtain ⟨hm, hsd⟩ := modulus_and_scale_unique hm₀ hm₁ (by norm_num : 0 < (3 : ℝ) / 4)
    (by norm_num) hreal (by simpa only [show 1 - (3 : ℝ) / 4 = 1 / 4 by norm_num] using himag)
  have hd₁ : d = 1 := by simpa [hsd] using (sq_sqrt hd.le).symm
  have he13 : e₁ L - e₃ L = 1 := hd₁
  have he23 : e₂ L - e₃ L = 3 / 4 := by
    change (e₂ L - e₃ L) / d = _ at hm
    simpa [hd₁] using hm
  have hc := coeffs ha hb
  change e₁ L + e₂ L + e₃ L = 0 ∧
    L.g₂ = -4 * ((e₁ L : ℂ) * e₂ L + (e₁ L : ℂ) * e₃ L + (e₂ L : ℂ) * e₃ L) ∧
    L.g₃ = 4 * (e₁ L : ℂ) * e₂ L * e₃ L at hc
  have he₁ : e₁ L = 5 / 12 := by linarith [hc.1]
  have he₂ : e₂ L = 1 / 6 := by linarith [hc.1]
  have he₃ : e₃ L = -7 / 12 := by linarith [hc.1]
  have hg₂ := hc.2.1
  have hg₃ := hc.2.2
  rw [he₁, he₂, he₃] at hg₂ hg₃
  push_cast at hg₂ hg₃
  change L.g₂ = 13 / 12 ∧ L.g₃ = -35 / 216
  constructor
  · rw [hg₂]
    norm_num
  · rw [hg₃]
    norm_num

lemma targetLattice_algebraic :
    IsAlgebraic ℚ targetLattice.g₂ ∧ IsAlgebraic ℚ targetLattice.g₃ := by
  have hinv := targetLattice_invariants
  have h (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := isAlgebraic_natCast (R := ℚ) n
  constructor
  · rw [hinv.1, div_eq_mul_inv]
    exact (h 13).mul (IsAlgebraic.inv_iff.mpr (h 12))
  · rw [hinv.2, div_eq_mul_inv]
    exact (h 35).neg.mul (IsAlgebraic.inv_iff.mpr (h 216))

lemma period_ratio_of_rational (r : ℚ) (hr : (r : ℝ) = normalizedPeriod) :
    IsAlgebraic ℚ (targetLattice.ω₁ / (π : ℂ)) := by
  have hr' : (r : ℝ) = K (3 / 4) / π := hr.trans kernel_K_three_quarters
  have hz : targetLattice.ω₁ / (π : ℂ) = (↑(2 * r) : ℂ) := by
    have hr'' : ((r : ℝ) : ℂ) = (↑(K (3 / 4)) : ℂ) / (π : ℂ) := by exact_mod_cast hr'
    change ((↑(2 * K (3 / 4)) : ℂ) / (π : ℂ)) = _
    push_cast at hr'' ⊢
    rw [mul_div_assoc, ← hr'']
  rw [hz]
  exact isAlgebraic_ratCast ℚ (A := ℂ) (2 * r)

lemma irrational_normalizedPeriod : Irrational normalizedPeriod := by
  rintro ⟨r, hr⟩
  obtain ⟨hg₂, hg₃⟩ := targetLattice_algebraic
  exact LSG.Schneider.not_isAlgebraic_div_pi_primitive
    LSG.schneiderLang (LSG.Weierstrass.weierstrassOrderTwo _) hg₂ hg₃
    targetLattice.ω₁_mem_lattice (LSG.Weierstrass.ω₁_ne_zero _)
    targetLattice.ω₁_div_two_notMem_lattice (period_ratio_of_rational r hr)

end OMA390388

-- Step mo-390388.R1.H2: hypothesis H2 of reduction mo-390388.R1
-- Credit: @apullin
theorem OMA.solution : OMA.R_mo_390388_R1.H2 := by
  exact OMA390388.irrational_normalizedPeriod

