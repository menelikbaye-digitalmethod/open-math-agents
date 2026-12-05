import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

/-!
For a meromorphic germ of finite order d at 1, doubling a positive offset
makes the norm ratio tend to 2^d. At the same dyadic levels the finite
descent counts eventually grow by a power of two, by the parent reduction.
One-sided factor-three estimates on two possibly different subsequences
put the exponents within one. Their common parity then gives equality.

The first input is the Mordell-Weil and finite two-descent package.
The second is continuation, finite order and two-primary Selmer parity.
The last two inputs are finite-level estimates at dyadic arguments and
contain neither the analytic order nor the divisible subgroup of Sha.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1


open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Growth computation from the parent reduction by @ilpoli, using both dyadic groups.
theorem dyadic_product_eventual_growth (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    [Module.Finite ℤ E.Point] (hfin : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}) :
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let C (n : ℕ) := D n * s n
    ∃ M : ℕ, ∀ n ≥ M, 0 < C n ∧
      C (n+1) = 2 ^ (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) * C n := by
  intro V D s C
  obtain ⟨M, hM⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N, hN⟩ := eventual_growth hfin
  refine ⟨max M N, ?_⟩
  intro n hn
  obtain ⟨hs0, hs⟩ := hN n ((le_max_right _ _).trans hn)
  have hd : D (n+1) = 2 ^ Module.finrank ℤ E.Point * D n := hM n ((le_max_left _ _).trans hn)
  have hq : D n ≠ 0 := by
    change (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact Nat.mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  change s (n+1) = 2 ^ (Nat.log 2 (Nat.card V)) * s n at hs
  change 0 < D n * s n ∧ D (n+1) * s (n+1) = 2 ^ _ * (D n * s n)
  refine ⟨Nat.pos_of_ne_zero (Nat.mul_ne_zero hq hs0), ?_⟩
  rw [hd, hs, pow_add]
  ring


open Filter Set
open scoped Topology

private theorem h3_dilation_int {L : ℂ → ℂ} (hf : MeromorphicAt L (1 : ℂ)) {d : ℤ}
    (hd : meromorphicOrderAt L 1 = (d : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ ‖L (1 + 2 * (x : ℂ))‖ / ‖L (1 + (x : ℂ))‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ) ^ d)) := by
  obtain ⟨g, hg, hg0, hLg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hd
  have hpath (b : ℝ) (hb : 0 < b) :
      Tendsto (fun x : ℝ ↦ (1 : ℂ) + (b : ℂ) * (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun x : ℝ ↦ (1 : ℂ) + (b : ℂ) * (x : ℂ)) := by fun_prop
      simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') (Complex.ofReal_ne_zero.mpr hx.ne')
  have h1 : Tendsto (fun x : ℝ ↦ (1:ℂ) + (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by simpa using hpath 1 zero_lt_one
  have h2 : Tendsto (fun x : ℝ ↦ (1:ℂ) + 2 * (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by simpa using hpath 2 zero_lt_two
  have hratio := ((hg.continuousAt.tendsto.comp (h2.mono_right nhdsWithin_le_nhds)).norm.div
    (hg.continuousAt.tendsto.comp (h1.mono_right nhdsWithin_le_nhds)).norm (norm_ne_zero_iff.mpr hg0)).const_mul ((2:ℝ)^d)
  simp only [div_self (norm_ne_zero_iff.mpr hg0), mul_one] at hratio
  apply hratio.congr'
  filter_upwards [h2.eventually hLg, h1.eventually hLg, self_mem_nhdsWithin] with x hx2 hx1 hx
  change 0 < x at hx
  change (2:ℝ)^d * (‖g (1 + 2 * (x:ℂ))‖ / ‖g (1+(x:ℂ))‖) = _
  rw [hx2, hx1]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_zpow, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, mul_zpow]
  have hxd : x ^ d ≠ 0 := zpow_ne_zero _ hx.ne'
  field_simp

private theorem h3_dilation {L : ℂ → ℂ} (hf : MeromorphicAt L (1 : ℂ)) {d : ℕ}
    (hd : meromorphicOrderAt L 1 = (d : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ ‖L (1 + 2 * (x : ℂ))‖ / ‖L (1 + (x : ℂ))‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ)^d)) := by
  simpa using h3_dilation_int hf (d := (d:ℤ)) (by exact_mod_cast hd)

theorem dyadic_exponents_eq_of_parity_and_factor_three {d a : ℕ}
    (hpar : d % 2 = a % 2)
    (hda : (2 : ℝ)^d ≤ 3 * 2^a) (had : (2 : ℝ)^a ≤ 3 * 2^d) : d = a := by
  have no_gap (u v : ℕ) (h : (2 : ℝ)^v ≤ 3 * 2^u) : ¬ u + 2 ≤ v := by
    intro hgap
    have hpow : (2 : ℝ) ^ (u + 2) ≤ 2^v := pow_le_pow_right₀ (by norm_num) hgap
    rw [pow_add] at hpow
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) u]
  have h₁ := no_gap a d hda
  have h₂ := no_gap d a had
  omega

theorem dyadic_tendsto_zero_right :
    Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝[>] (0 : ℝ)) := by
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
     Eventually.of_forall (fun n ↦ pow_pos (by norm_num : (0 : ℝ) < 1/2) n)⟩

def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Module.Finite ℤ E.Point ∧ Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = (d : WithTop ℤ) ∧
    d % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
  let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let t (n : ℕ) := (((1/2 : ℝ)^n : ℝ) : ℂ)
  let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
  ∃ᶠ n in atTop, Q n ≤ 3 * ((C (n+1) : ℝ) / (C n : ℝ))

def H4 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
  let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let t (n : ℕ) := (((1/2 : ℝ)^n : ℝ) : ℂ)
  let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
  ∃ᶠ n in atTop, ((C (n+1) : ℝ) / (C n : ℝ)) ≤ 3 * Q n

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro finite parity upper lower E hE
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let a := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  obtain ⟨hmw, hfin⟩ := finite E
  let : Module.Finite ℤ E.Point := hmw
  obtain ⟨L, d, hL, hd, hpar⟩ := parity E
  let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let t (n : ℕ) := (((1/2 : ℝ)^n : ℝ) : ℂ)
  let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
  obtain ⟨M, hM⟩ := dyadic_product_eventual_growth E hfin
  have hcount : ∀ᶠ n in atTop, (C (n+1) : ℝ) / (C n : ℝ) = 2^a := by
    filter_upwards [eventually_ge_atTop M] with n hn
    obtain ⟨hpos, hem⟩ := hM n hn
    change 0 < C n at hpos
    change C (n+1) = 2^a * C n at hem
    rw [hem]
    push_cast
    have hne : (C n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  have hlim : Tendsto Q atTop (𝓝 ((2:ℝ)^d)) :=
    (h3_dilation (hL.1 1) hd).comp dyadic_tendsto_zero_right
  have hu : ∃ᶠ n in atTop, Q n ≤ 3 * ((C (n+1) : ℝ) / (C n : ℝ)) := upper E L hL
  have hl : ∃ᶠ n in atTop, ((C (n+1) : ℝ) / (C n : ℝ)) ≤ 3 * Q n := lower E L hL
  have hda : (2:ℝ)^d ≤ 3 * 2^a :=
    le_of_tendsto_of_frequently hlim ((hu.and_eventually hcount).mono fun _ h => h.2 ▸ h.1)
  have had : (2:ℝ)^a ≤ 3 * 2^d :=
    ge_of_tendsto_of_frequently (hlim.const_mul 3) ((hl.and_eventually hcount).mono fun _ h => h.2 ▸ h.1)
  have heq : d = a := dyadic_exponents_eq_of_parity_and_factor_three hpar hda had
  refine ⟨L, hL, ?_⟩
  change meromorphicOrderAt L 1 = (a : WithTop ℤ)
  simpa only [heq] using hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1
