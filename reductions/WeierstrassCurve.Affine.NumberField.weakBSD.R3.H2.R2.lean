import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

/-! A one-sided criterion for the algebraic rank lower bound in weak BSD.
The descent quotients of a finitely generated point group have eventual
growth factor two to the rank. This is the arithmetic input of @carterleffen's
rational R1 reduction and @nijv's #9131 proves Mordell–Weil over number fields.
The analytic estimate here uses only a cofinal sequence of pairs of values,
with a fixed multiplicative error, and works also at a pole or a zero germ. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2

open Filter Set
open scoped Topology

/-- Eventual growth of the orders of the finite weak-descent quotients. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
    ∀ᶠ n in atTop, 0 < D n ∧ D (n+1) = 2^(Module.finrank ℤ E.Point) * D n

/-- A coarse one-sided comparison on arbitrarily late dyadic scales. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (D (n+1) : ℝ) * ‖L (z (n+1))‖ ≤ (3/2 : ℝ) * (D n : ℝ) * ‖L (z n)‖

private theorem sample_tendsto : Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    change Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h
  · exact Eventually.of_forall fun n ↦ by simp

/-- For a germ of order m, the ratio of the norms of successive dyadic
samples tends to 2^(-m), including when the germ has a pole. -/
theorem tendsto_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) {m : ℤ}
    (hm : meromorphicOrderAt f 1 = m) :
    Tendsto (fun n ↦ ‖f (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖)
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
  let sample (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have ht := sample_tendsto
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hg₀ : Tendsto (fun n ↦ ‖g (sample n)‖) atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).norm
  have hg₁ : Tendsto (fun n ↦ ‖g (sample (n+1))‖) atTop (𝓝 ‖g 1‖) :=
    hg₀.comp (tendsto_add_atTop_nat 1)
  have hr := (hg₁.div hg₀ (norm_ne_zero_iff.mpr hne)).const_mul ((2 : ℝ)⁻¹ ^ m)
  rw [div_self (norm_ne_zero_iff.mpr hne), mul_one] at hr
  apply hr.congr'
  filter_upwards [ht.eventually he, ht'.eventually he] with n hn hn₁
  change f (sample n) = (sample n - 1) ^ m • g (sample n) at hn
  change f (sample (n + 1)) = (sample (n+1) - 1) ^ m • g (sample (n+1)) at hn₁
  change (2 : ℝ)⁻¹ ^ m * (‖g (sample (n+1))‖ / ‖g (sample n)‖) =
    ‖f (sample (n+1))‖ / ‖f (sample n)‖
  rw [hn₁, hn]
  have hdist (i : ℕ) : ‖sample i - 1‖ = (2 : ℝ)⁻¹ ^ i := by
    simp [sample]
  simp only [smul_eq_mul, norm_mul, norm_zpow, hdist, pow_succ, mul_zpow]
  have hnon : ((2 : ℝ)⁻¹ ^ n) ^ m ≠ 0 := by positivity
  rw [mul_assoc, mul_div_mul_left _ _ hnon]
  ring

/-- Every multiplicative gap between two distinct integral orders is at least two. -/
theorem rank_le_order_of_dyadic_upper {f : ℂ → ℂ} (hf : MeromorphicAt f 1) (a : ℕ)
    (h : ∃ᶠ n in atTop, (2 : ℝ)^a *
      (‖f (1 + (2 : ℂ)⁻¹^(n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹^n)‖) ≤ 3/2) :
    (a : WithTop ℤ) ≤ meromorphicOrderAt f 1 := by
  by_cases ht : meromorphicOrderAt f 1 = ⊤
  · rw [ht]; exact le_top
  let m := (meromorphicOrderAt f 1).untop₀
  have hm : meromorphicOrderAt f 1 = (m : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top ht).symm
  have lim := (tendsto_ratio hf hm).const_mul ((2 : ℝ)^a)
  have bound := isClosed_Iic.mem_of_frequently_of_tendsto h lim
  have hp : (2 : ℝ)^((a : ℤ)-m) ≤ 3/2 := by
    simpa [Set.mem_Iic, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),div_eq_mul_inv] using bound
  have ha : (a : ℤ) ≤ m := by
    by_contra hn
    have hg := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 : ℤ) ≤ (a : ℤ)-m by omega)
    norm_num at hg
    linarith
  rw [hm]
  exact_mod_cast ha

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro growth comparison K _ _ _ E _ L hL
  apply rank_le_order_of_dyadic_upper (hL.1 1)
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
  let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  apply ((comparison K E L hL).and_eventually (growth K E)).mono
  rintro n ⟨hn, hpos, hg⟩
  change (D (n+1) : ℝ) * ‖L (z (n+1))‖ ≤ (3/2 : ℝ) * (D n : ℝ) * ‖L (z n)‖ at hn
  change 0 < D n at hpos
  change D (n+1) = 2^Module.finrank ℤ E.Point * D n at hg
  have hd : (0 : ℝ) < D n := by exact_mod_cast hpos
  have hratio : (D (n+1) : ℝ) / D n = (2 : ℝ)^Module.finrank ℤ E.Point := by
    rw [hg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ hd.ne'
  change _ * (‖L (z (n+1))‖ / ‖L (z n)‖) ≤ _
  rw [← hratio]
  by_cases hzero : ‖L (z n)‖ = 0
  · norm_num [hzero]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hd (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)))]
  simpa only [mul_assoc] using hn

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2
