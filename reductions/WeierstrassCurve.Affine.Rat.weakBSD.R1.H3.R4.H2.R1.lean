import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4
import Mathlib

/-!
# The convergence boundary of the dyadic descent series

At scale k, sum the counts X(n) with weights 2^(-kn). A nonzero value in some
positive layer already yields finiteness at the first layer. The eventual
integer growth exponent then gives an exact geometric convergence criterion
at every scale. Two implications about Taylor derivatives identify the
central order with that exponent.
-/
-- Credit: @perturbedmuffin
-- Uses: #514312 by @theopavlove (finite quotient and torsion maps).
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

open Filter Asymptotics
open scoped Topology

private theorem finite_layers_of_not_summable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : ¬ Summable (fun n : ℕ =>
      ((Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
        Nat.card {x : B // (2 ^ n : ℕ) • x = 0} : ℕ) : ℝ))) :
    Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range) ∧
    Finite {x : B // (2 : ℕ) • x = 0} := by
  let X (n : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
    Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
  have hn : ∃ n : ℕ, X (n + 1) ≠ 0 := by
    by_contra! hz
    apply h
    change Summable (fun n : ℕ => (X n : ℝ))
    apply (summable_nat_add_iff 1).mp
    simp [hz]
  obtain ⟨n, hn⟩ := hn
  let R := (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range
  let T := (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range
  change Nat.card (A ⧸ R) * Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} ≠ 0 at hn
  obtain ⟨hR, hB⟩ := mul_ne_zero_iff.mp hn
  constructor
  · have := Nat.finite_of_card_ne_zero hR
    have hRT : R ≤ T.comap (AddMonoidHom.id A) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(2 ^ n : ℕ) • x, ?_⟩
      change (2 : ℕ) • ((2 ^ n : ℕ) • x) = (2 ^ (n + 1) : ℕ) • x
      rw [pow_succ', mul_smul]
    apply Finite.of_surjective (QuotientAddGroup.map R T (AddMonoidHom.id A) hRT)
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T y
    exact ⟨QuotientAddGroup.mk' R x, rfl⟩
  · have := Nat.finite_of_card_ne_zero hB
    refine Finite.of_injective (fun x : {s : B // (2 : ℕ) • s = 0} ↦
      (⟨x.val, ?_⟩ : {s : B // (2 ^ (n + 1) : ℕ) • s = 0})) ?_
    · rw [pow_succ, mul_smul, x.property, smul_zero]
    · intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : {s : B // (2 ^ (n + 1) : ℕ) • s = 0} → B) hxy)

private theorem normalized_descent_layers {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range))
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    let X := fun n : ℕ =>
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∃ (q : ℕ) (c : ℝ), 0 < c ∧
      Tendsto (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ q) ^ n) atTop (𝓝 c) := by
  intro X
  obtain ⟨a, i, ha⟩ := OMA.BSDLayerArithmetic.quotient_two_pow_growth hA
  obtain ⟨b, j, hb⟩ := OMA.BSDLayerArithmetic.torsion_two_pow_growth hB
  refine ⟨a + b, OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence (by positivity) ?_⟩
  refine ⟨max i j, fun n hn => ?_⟩
  obtain ⟨hA₀, hAstep⟩ := ha n ((le_max_left _ _).trans hn)
  obtain ⟨hB₀, hBstep⟩ := hb n ((le_max_right _ _).trans hn)
  refine ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero hA₀ hB₀)), ?_⟩
  have hrec : X (n + 1) = 2 ^ (a + b) * X n := by
    dsimp only [X]
    rw [hAstep, hBstep, pow_add]
    ring
  exact_mod_cast hrec

private theorem summable_at_dyadic_scale_iff {X : ℕ → ℕ} {q : ℕ} {c : ℝ}
    (hc : 0 < c) (hX : Tendsto (fun n : ℕ => (X n : ℝ) / ((2 : ℝ)^q)^n) atTop (𝓝 c))
    (b : ℕ) : Summable (fun n : ℕ => (X n : ℝ) / ((2 : ℝ)^b)^n) ↔ q < b := by
  let r : ℝ := (2 : ℝ)^q / 2^b
  have hr : 0 < r := by dsimp [r]; positivity
  have hratio : Tendsto (fun n : ℕ => ((X n : ℝ) / ((2:ℝ)^b)^n) / r^n) atTop (𝓝 c) := by
    convert hX using 1
    funext n
    dsimp [r]
    rw [div_pow]
    field_simp
  have htheta : (fun n : ℕ => (X n : ℝ)/((2:ℝ)^b)^n) =Θ[atTop] (fun n : ℕ => r^n) :=
    (isTheta_of_div_tendsto_nhds_ne_zero hratio hc.ne').symm
  rw [htheta.summable_iff_nat, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hr.le]
  dsimp [r]
  rw [div_lt_one (by positivity), pow_lt_pow_iff_right₀ (by norm_num)]

private theorem order_at_counting_threshold (L : ℂ → ℂ) (q : ℕ) (S : ℕ → Prop)
    (han : AnalyticAt ℂ L 1) (hthreshold : ∀ k, S k ↔ q < k)
    (hdiv : ∀ k, (∀ j < k, iteratedDeriv j L 1 = 0) → ¬ S k)
    (hconv : ∀ k, iteratedDeriv k L 1 ≠ 0 → S (k + 1)) :
    meromorphicOrderAt L 1 = (q : WithTop ℤ) := by
  have hlower (k : ℕ) (hk : k < q) : iteratedDeriv k L 1 = 0 := by
    by_contra hne
    have := (hthreshold (k + 1)).mp (hconv k hne)
    omega
  have hlead : iteratedDeriv q L 1 ≠ 0 := by
    intro hz
    refine hdiv (q + 1) ?_ ((hthreshold (q + 1)).mpr (Nat.lt_succ_self q))
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | rfl
    · exact hlower j h
    · exact hz
  have horder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mpr ⟨hlower, hlead⟩
  rw [han.meromorphicOrderAt_eq, horder]
  simp

/-- The Hasse–Weil L-series of a rational elliptic curve has an analytic continuation. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- A vanishing Taylor jet prevents convergence at the corresponding dyadic scale. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, (∀ j < k, iteratedDeriv j L 1 = 0) →
    ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^k)^n)

/-- A nonzero Taylor derivative gives convergence one dyadic scale above its index. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, iteratedDeriv k L 1 ≠ 0 →
    Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^(k+1))^n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H2 := by
  intro hcont hdiv hconv E inst X
  obtain ⟨L, hL⟩ := hcont E
  have hnon : ¬ Summable (fun n : ℕ ↦ (X n : ℝ)) := by
    simpa only [pow_zero, one_pow, div_one] using hdiv E L hL 0 (by simp)
  obtain ⟨hA, hB⟩ := finite_layers_of_not_summable (A := E.Point) (B := E.tateShafarevich) hnon
  obtain ⟨q, c, hc, hscale⟩ := normalized_descent_layers hA hB
  let S := fun k : ℕ ↦ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^k)^n)
  have hcrit (k : ℕ) : S k ↔ q < k := by
    exact summable_at_dyadic_scale_iff hc hscale k
  have horder := order_at_counting_threshold L q S (hL.1 1) hcrit (hdiv E L hL) (hconv E L hL)
  refine ⟨L, q, id, hL.hasMeromorphicContinuation, horder, tendsto_id, ?_⟩
  simpa only [id_eq, Real.log_pow] using
    OMA.BSDAsymptotic.real_log_slope_of_normalized X (by positivity : 0 < (2 : ℝ)^q) hc hscale

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
