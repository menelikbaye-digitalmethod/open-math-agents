import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2

/-!
# Reduction of the Dyadic BSD Lower-Bound Summability Criterion via Explicit `2`-Primary Selmer Corank, Unconditional `L`-Order Finiteness, Primitive Short Integral Models, `2`-Parity, and Low-Corank `2`-Converse

This file reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2` (non-summability of
`X(n) / (2^k)^n` whenever the first `k` central Taylor derivatives of `L(E, s)` vanish at `s = 1`)
into four orthogonal, cleaner hypotheses on **primitive short integral Weierstrass models**
`W : y^2 = x^3 + A x + B` (`A, B : ℤ`, `∀ m ≥ 2, ¬(m^4 ∣ A ∧ m^6 ∣ B)`), completely eliminating
`X(n)`, `Summable`, `Tendsto`, and `iteratedDeriv`, and separating three proved theorems in the
literature from the single open higher-order BSD frontier (`a ≥ 4, q ≥ 2`):

1. **`H1` (Mordell--Weil & First-Layer `2`-Torsion `Sha[2]` Finiteness on Primitive Short Models)**:
   `Module.Finite ℤ W.Point ∧ Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}` — both halves are
   proved theorems over `ℚ` and already formalized in merged `weakBSD.R1.H1` and
   `weakBSD.R1.H2.R1.H1`.
2. **`H2` (`2`-Parity Theorem for Analytic Order vs. `2`-Primary Selmer Corank)**:
   `a % 2 = q % 2`, where `analyticOrderAt L 1 = (a : ℕ∞)` and
   `q = Module.finrank ℤ W.Point + Nat.log 2 #{x ∈ Sha(W/ℚ)[2] | ∀ m, x ∈ 2^m Sha(W/ℚ)}`
   (proved by Dokchitser--Dokchitser, *Annals of Math.* 172 (2010), Thm. 1.4 + Monsky + Wiles/BCDT).
3. **`H3` (Low-Corank `2`-Converse Theorem)**:
   `q ≤ 1 → a = q` (proved unconditionally across all local reduction types in
   *Goldfeld's Analytic Density Conjecture and the 2-Converse for Elliptic Curves*, Sept. 2026,
   extending Skinner--Urban 2014 / Skinner 2020 / Burungale--Skinner--Tian).
   In-file arithmetic combines `H2` and `H3` to discharge **all curves of analytic order `a ≤ 3`**
   (`a ∈ {0, 1, 2, 3}`, including `11a1`, `37a1`, `389a1`, `5077a1`) and **all scales
   `k ≤ 2 + a % 2`** without invoking `H4`.
4. **`H4` (Higher-Order BSD `2`-Selmer Corank Lower Bound)**:
   `2 ≤ q → 4 ≤ a → a ≤ q`, isolating the exact open BSD lower-bound frontier starting at `(a, q) = (4, 2)`.

### Proved Unconditionally In-File
- Full `VariableChange ℚ` invariance of `#(E(ℚ)/2^n E(ℚ))`, `#Sha(E/ℚ)[2^n]` (via `G_ℚ`-equivariant
  geometric `VariableChange` isomorphism and `ContinuousCohomology.map` on locally trivial `H^1`
  classes, adapted from `reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.lean`,
  Apache-2.0), and `E.LFunction` across all primes including `2` and `3`, normalizing arbitrary
  `E / ℚ` to primitive short integral models `W = ⟨0, 0, 0, A, B⟩`.
- Unconditional non-degeneracy `analyticOrderAt L 1 ≠ ⊤` from `HasseWeil.HasAnalyticContinuation`,
  yielding a unique finite `a : ℕ` with `analyticOrderAt L 1 = a` and
  `(∀ j < k, iteratedDeriv j L 1 = 0) ↔ k ≤ a`.
- Exact algebraic identification of the stabilized `2^n`-torsion growth factor of `Sha` as
  `#{x ∈ Sha[2] | ∀ m, ∃ y, 2^m • y = x} = 2^{t_2}`, proving
  `¬ Summable (X(n) / (2^k)^n) ↔ k ≤ Module.finrank ℤ W.Point + t_2`.

Credits: `ContinuousCohomology` Sha-invariance and primitive short model reduction adapted from
`reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.lean` (Apache-2.0); desk notes by
`@Ajaypal260` (#749459) and `@dongbei-vb` (#750772).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R2

section
section
open WeierstrassCurve WeierstrassCurve.Affine
private theorem points_map_equiv {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (e : K ≃+* F) (E : Affine K) :
    Nonempty (E.Point ≃+ (E.map e.toRingHom).toAffine.Point) := by
  letI : Algebra K F := e.toRingHom.toAlgebra
  let f := Point.map (W' := E) (Algebra.ofId K F)
  have hb : Function.Bijective f := by
    refine ⟨Point.map_injective _, ?_⟩
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨.some x y ((E.baseChange_nonsingular (Algebra.ofId K F).injective ..).mp h), rfl⟩
  exact ⟨AddEquiv.ofBijective f hb⟩
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
section
variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
private lemma heightOneEquiv_exists (e : R ≃+* S) :
    ∃ p : HeightOneSpectrum R ≃ HeightOneSpectrum S, ∀ v, (p v).asIdeal = v.asIdeal.map e := by
  let f (v : HeightOneSpectrum R) : HeightOneSpectrum S :=
    .ofPrime (Ideal.map_prime_of_equiv e v.prime v.ne_bot)
  let g (w : HeightOneSpectrum S) : HeightOneSpectrum R :=
    .ofPrime (Ideal.map_prime_of_equiv e.symm w.prime w.ne_bot)
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e).map e.symm = _
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective]
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e.symm).map e = _
    rw [Ideal.map_symm, Ideal.map_comap_of_surjective _ e.surjective]

private lemma intValuation_equiv (e : R ≃+* S) {v : HeightOneSpectrum R} {w : HeightOneSpectrum S}
    (hw : w.asIdeal = v.asIdeal.map e) (a : R) : w.intValuation (e a) = v.intValuation a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let g : Ideal R ≃* Ideal S :=
    { (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv with
      map_mul' := fun I J ↦ Ideal.map_mul _ _ _ }
  have h := multiplicity_map_eq g (a := v.asIdeal) (b := Ideal.span {a})
  change multiplicity (v.asIdeal.map e) ((Ideal.span {a}).map e) = _ at h
  rw [Ideal.map_span, Set.image_singleton] at h
  rw [w.intValuation_eq_exp_neg_multiplicity (by simpa using ha),
    v.intValuation_eq_exp_neg_multiplicity ha, hw, h]

private lemma valuation_equiv {K F : Type*} [Field K] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    {v : HeightOneSpectrum R} {w : HeightOneSpectrum S} (hw : w.asIdeal = v.asIdeal.map d)
    (a : K) : w.valuation F (e a) = v.valuation K a := by
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R a
  simp only [map_div₀, hc, valuation_of_algebraMap, intValuation_equiv d hw]
end
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MonoidWithZeroHom
open scoped WithZero Topology WithZeroTopology
private lemma continuous_of_val_eq {A B : Type*} [Field A] [Field B]
    [va : Valued A ℤᵐ⁰] [vb : Valued B ℤᵐ⁰] (f : A ≃+* B)
    (hf : ∀ x, vb.v (f x) = va.v x) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toRingHom ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨y, hy⟩ := ValueGroup₀.restrict₀_surjective (.ofClass vb.v) γ.val
  change vb.v.restrict y = _ at hy
  have hy0 : y ≠ 0 := by intro h; subst y; exact γ.ne_zero (by simpa using hy.symm)
  use Units.mk0 (va.v.restrict (f.symm y)) (by simp [hy0])
  intro x hx
  change va.v.restrict x < va.v.restrict (f.symm y) at hx
  change vb.v.restrict (f x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff, hf]
  simpa [Valuation.restrict_lt_iff, ← hf (f.symm y)] using hx

private lemma completions_equiv {R S K F : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDedekindDomain S] [Field F] [Algebra S F] [IsFractionRing S F]
    (e : K ≃+* F) (v : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hv : ∀ x, w.valuation F (e x) = v.valuation K x) :
    ∃ g : v.adicCompletion K ≃+* w.adicCompletion F,
      (∀ x, g (algebraMap K _ x) = algebraMap F _ (e x)) ∧
      ∃ d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F,
        ∀ x, g (algebraMap _ _ x) = algebraMap _ _ (d x) := by
  let f := WithVal.congr (v.valuation K) (w.valuation F) e
  have h : ∀ x, Valued.v (f x) = Valued.v x := fun x ↦ hv x.ofVal
  have hf := continuous_of_val_eq f h
  have hi := continuous_of_val_eq f.symm (fun x ↦ by simpa using (h (f.symm x)).symm)
  let c := UniformSpace.Completion.mapRingEquiv f hf hi
  let g := ((adicCompletion.equiv K v).trans c).trans (adicCompletion.equiv F w).symm
  have hg (x : K) : g (algebraMap K _ x) = algebraMap F _ (e x) := by
    apply adicCompletion.ext
    exact UniformSpace.Completion.mapRingHom_coe (f := f.toRingHom) hf (WithVal.toVal _ x)
  have hcont : Continuous g :=
    (adicCompletion.continuous_ofCompletion F w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))
  have hval (x : v.adicCompletion K) : Valued.v (g x) = Valued.v x := by
    refine (denseRange_algebraMap K v).induction_on (p := fun z ↦ Valued.v (g z) = Valued.v z) x ?_ ?_
    · exact isClosed_eq ((Valued.continuous_valuation_of_surjective
        (valuedAdicCompletion_surjective F w)).comp hcont)
        (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v))
    · intro a
      rw [hg]
      exact (valuedAdicCompletion_eq_valuation' _ _).trans
        ((hv a).trans (valuedAdicCompletion_eq_valuation' _ _).symm)
  let d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F :=
    { toFun := fun x ↦ ⟨g x, (hval x).le.trans x.property⟩
      invFun := fun y ↦ ⟨g.symm y, by
        change Valued.v (g.symm y) ≤ 1
        rw [← hval (g.symm y), g.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ ↦ Subtype.ext (g.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (g.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (g.map_add _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (g.map_mul _ _) }
  exact ⟨g, hg, d, fun _ ↦ rfl⟩
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial

section

section DVRMinimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_le_one_of_isIntegral (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma withZero_mul_lt_mul_left {a b c : ℤᵐ⁰} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  obtain ⟨ua, hua⟩ := WithZero.ne_zero_iff_exists.mp ha.ne'
  obtain ⟨uc, huc⟩ := WithZero.ne_zero_iff_exists.mp (lt_of_le_of_lt zero_le' hbc).ne'
  rw [← hua, ← huc]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, ← WithZero.coe_mul]; exact WithZero.zero_lt_coe _
  · obtain ⟨ub, hub⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← huc, ← hub] at hbc
    rw [← hub]
    rw [← WithZero.coe_mul, ← WithZero.coe_mul]
    exact WithZero.coe_lt_coe.mpr (mul_lt_mul_right (WithZero.coe_lt_coe.mp hbc) ua)

private lemma withZero_mul_lt_mul_right {a b c : ℤᵐ⁰} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact withZero_mul_lt_mul_left hc hab

private lemma withZero_pow_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : a ^ n < a ^ (n + 1) := by
      rw [pow_succ]
      simpa using withZero_mul_lt_mul_left (pow_pos ha0 n) ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_trans (ih h) hstep
    · exact hstep

private lemma val_add_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  rw [add_comm]; exact v.map_add_eq_of_lt_left h

private lemma val_sub_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x - y) = v y := by
  rw [sub_eq_add_neg, val_add_eq_of_lt_left (by simpa using h), v.map_neg]

private lemma val_sub_eq_of_lt_right {v : Valuation K ℤᵐ⁰} {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]; exact v.map_add_eq_of_lt_left (by simpa using h)

private lemma withZero_ofAdd_pow (z : ℤ) (n : ℕ) :
    (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) ^ n =
      WithZero.coe (Multiplicative.ofAdd ((n : ℤ) * z)) := by
  rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma withZero_ofAdd_mul (a b : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : ℤᵐ⁰) * WithZero.coe (Multiplicative.ofAdd b) =
      WithZero.coe (Multiplicative.ofAdd (a + b)) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]

/-- If `W` and `⟨1, r, s, t⟩ • W` are both integral over a DVR `R`, then `r, s, t` have
valuation `≤ 1` (Silverman VII.1.3(b), unit-scale part, valid in every residue characteristic). -/
private lemma val_rst_le_one {W : WeierstrassCurve K} [IsIntegral R W]
    {r s t : K} (hInt : IsIntegral R (VariableChange.mk 1 r s t • W)) :
    valuation K (maximalIdeal R) r ≤ 1 ∧
    valuation K (maximalIdeal R) s ≤ 1 ∧
    valuation K (maximalIdeal R) t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_le_one_of_isIntegral (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_le_one_of_isIntegral (R := R) (VariableChange.mk 1 r s t • W)
  have hb2' : v (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) ≤ 1 := by
    simpa [variableChange_a₂] using hb2
  have hb3' : v (W.a₃ + r * W.a₁ + 2 * t) ≤ 1 := by
    simpa [variableChange_a₃] using hb3
  have hb4' : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) ≤ 1 := by
    simpa [variableChange_a₄] using hb4
  have hb6' : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) ≤ 1 := by
    simpa [variableChange_a₆] using hb6
  have hv2_le : v (2 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (2 : R)
    simpa [map_ofNat] using this
  have hv3_le : v (3 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (3 : R)
    simpa [map_ofNat] using this
  have hmul_le_left {x y : K} (hy : v y ≤ 1) : v (x * y) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_right' hy
  have hmul_le_right {x y : K} (hx : v x ≤ 1) : v (x * y) ≤ v y := by
    rw [map_mul]; exact mul_le_of_le_one_left' hx
  have hr : v r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    set M := max (v r ^ 3) (v t ^ 2)
    have hM1 : (1 : ℤᵐ⁰) < M :=
      lt_of_lt_of_le (by simpa using withZero_pow_lt_pow hr_gt (by decide : 0 < 3)) (le_max_left _ _)
    have hr3_le : v r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : v t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_r3 : v r < v r ^ 3 := by simpa using withZero_pow_lt_pow hr_gt (by decide : 1 < 3)
    have hr2_lt_r3 : v r ^ 2 < v r ^ 3 := withZero_pow_lt_pow hr_gt (by decide : 2 < 3)
    have ht_lt_M : v t < M := by
      rcases le_or_gt (v t) 1 with ht1 | ht1
      · exact lt_of_le_of_lt ht1 hM1
      · exact lt_of_lt_of_le (by simpa using withZero_pow_lt_pow ht1 (by decide : 1 < 2)) ht2_le
    have hrt_lt_M : v r * v t < M := by
      by_contra hge
      push Not at hge
      have h6 : M ^ 6 ≤ (v r * v t) ^ 6 := pow_le_pow_left' hge 6
      have hpow : (v r * v t) ^ 6 = (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5 : (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 ≤ M ^ 5 := by
        calc (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3
            ≤ M ^ 2 * M ^ 3 := mul_le_mul' (pow_le_pow_left' hr3_le 2) (pow_le_pow_left' ht2_le 3)
          _ = M ^ 5 := by rw [← pow_add]
      exact not_lt_of_ge (h6.trans (hpow ▸ h5)) (withZero_pow_lt_pow hM1 (by decide : 5 < 6))
    have hrest : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) < M := by
      have t1 : v W.a₆ < M := lt_of_le_of_lt ha6 hM1
      have t2 : v (r * W.a₄) < M := lt_of_le_of_lt (hmul_le_left ha4) (lt_of_lt_of_le hr_lt_r3 hr3_le)
      have t3 : v (r ^ 2 * W.a₂) < M := by
        calc v (r ^ 2 * W.a₂) ≤ v (r ^ 2) := hmul_le_left ha2
          _ = v r ^ 2 := map_pow v r 2
          _ < M := lt_of_lt_of_le hr2_lt_r3 hr3_le
      have t4 : v (t * W.a₃) < M := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_M
      have t5 : v (r * t * W.a₁) < M := by
        calc v (r * t * W.a₁) ≤ v (r * t) := hmul_le_left ha1
          _ = v r * v t := map_mul v r t
          _ < M := hrt_lt_M
      have h12 : v (W.a₆ + r * W.a₄) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt t1 t2)
      have h123 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt h12 t3)
      have h1234 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃) < M :=
        lt_of_le_of_lt (v.map_sub _ _) (max_lt h123 t4)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h1234 t5)
    have hr3_eq_t2 : v r ^ 3 = v t ^ 2 := by
      by_contra hne
      have hdom : v (r ^ 3 - t ^ 2) = M := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [M]; rw [max_eq_right hlt.le]
          rw [← map_pow v t 2]
          exact val_sub_eq_of_lt_left (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hlt)
        · dsimp only [M]; rw [max_eq_left hgt.le]
          rw [← map_pow v r 3]
          exact val_sub_eq_of_lt_right (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hgt)
      have heq_a6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
          (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) + (r ^ 3 - t ^ 2) := by ring
      rw [heq_a6] at hb6'
      rw [val_add_eq_of_lt_left (hdom.symm ▸ hrest), hdom] at hb6'
      exact not_lt_of_ge hb6' hM1
    have hr_ne0 : v r ≠ 0 := (lt_trans zero_lt_one hr_gt).ne'
    have ht_ne0 : v t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hr3_eq_t2
      exact pow_ne_zero 3 hr_ne0 hr3_eq_t2
    obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_ne0
    obtain ⟨mt, hmt⟩ := WithZero.ne_zero_iff_exists.mp ht_ne0
    set a : ℤ := Multiplicative.toAdd mr
    set b : ℤ := Multiplicative.toAdd mt
    have hvr : v r = WithZero.coe (Multiplicative.ofAdd a) := by simp [a, ← hmr]
    have hvt : v t = WithZero.coe (Multiplicative.ofAdd b) := by simp [b, ← hmt]
    have ha_pos : 0 < a := by
      have : (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰) <
          WithZero.coe (Multiplicative.ofAdd a) := by simpa [← hvr] using hr_gt
      exact WithZero.coe_lt_coe.mp this
    have h3a2b : 3 * a = 2 * b := by
      rw [hvr, hvt, withZero_ofAdd_pow, withZero_ofAdd_pow] at hr3_eq_t2
      have h := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hr3_eq_t2)
      norm_num at h
      exact h
    set d : ℤ := b - a
    have hd_pos : 0 < d := by omega
    have ha_eq : a = 2 * d := by omega
    have hb_eq : b = 3 * d := by omega
    have hlt_ofAdd {x y : ℤ} (hxy : x < y) :
        (WithZero.coe (Multiplicative.ofAdd x) : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd y) :=
      WithZero.coe_lt_coe.mpr hxy
    have hs_le : v s ≤ WithZero.coe (Multiplicative.ofAdd d) := by
      by_contra hs_gt
      push Not at hs_gt
      have hs1 : (1 : ℤᵐ⁰) < v s := lt_trans (by simpa using hlt_ofAdd hd_pos) hs_gt
      have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs1 (by decide : 1 < 2)
      have hr_lt_s2 : v r < v s ^ 2 := by
        have hpow_d : (WithZero.coe (Multiplicative.ofAdd d) : ℤᵐ⁰) ^ 2 =
            WithZero.coe (Multiplicative.ofAdd (2 * d)) := by
          rw [withZero_ofAdd_pow]; norm_num
        rw [hvr, ha_eq, ← hpow_d]
        exact pow_lt_pow_left₀ hs_gt zero_le' (by decide : 2 ≠ 0)
      have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs1 hs_lt_s2
      have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
        rw [map_pow]
        have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
        have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
        have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt (hmul_le_right hv3_le) hr_lt_s2
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
      rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
      exact not_lt_of_ge hb2' h1_lt_s2
    rcases eq_or_lt_of_le hv2_le with hv2_eq | hv2_lt
    · have h2t : v (2 * t) = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        rw [map_mul, hv2_eq, one_mul, hvt, hb_eq]
      have h1_lt_3d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 3 * d by omega)
      have hrest3 : v (W.a₃ + r * W.a₁) < v (2 * t) := by
        rw [h2t]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt ha3 h1_lt_3d) ?_)
        calc v (r * W.a₁) ≤ v r := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < WithZero.coe (Multiplicative.ofAdd (3 * d)) := hlt_ofAdd (by omega)
      rw [val_add_eq_of_lt_left hrest3, h2t] at hb3'
      exact not_lt_of_ge hb3' h1_lt_3d
    · have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, val_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
      have h3r2 : v (3 * r ^ 2) = WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, hv3_eq, one_mul, map_pow, hvr, ha_eq, withZero_ofAdd_pow]
        congr 2; ring
      have h1_lt_4d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 4 * d by omega)
      have h2st_lt : v (2 * s * t) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, map_mul]
        calc v 2 * v s * v t
            ≤ v 2 * WithZero.coe (Multiplicative.ofAdd d) * WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [hvt, hb_eq]; exact mul_le_mul_left (mul_le_mul_right hs_le _) _
          _ = v 2 * WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
              rw [mul_assoc, withZero_ofAdd_mul]; congr 3; ring
          _ < 1 * WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
              withZero_mul_lt_mul_right (WithZero.zero_lt_coe _) hv2_lt
          _ = WithZero.coe (Multiplicative.ofAdd (4 * d)) := one_mul _
      have c1 : v W.a₄ < WithZero.coe (Multiplicative.ofAdd (4 * d)) := lt_of_le_of_lt ha4 h1_lt_4d
      have c2 : v (s * W.a₃) < WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
        lt_of_le_of_lt (hmul_le_left ha3) (lt_of_le_of_lt hs_le (hlt_ofAdd (by omega)))
      have c3 : v (2 * r * W.a₂) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (2 * r * W.a₂) ≤ v (2 * r) := hmul_le_left ha2
          _ ≤ v r := hmul_le_right hv2_le
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c4 : v (t * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (t * W.a₁) ≤ v t := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by rw [hvt, hb_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c5 : v (r * s * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (r * s * W.a₁) ≤ v (r * s) := hmul_le_left ha1
          _ = v r * v s := map_mul _ _ _
          _ ≤ WithZero.coe (Multiplicative.ofAdd (2 * d)) * WithZero.coe (Multiplicative.ofAdd d) := by
              rw [hvr, ha_eq]; exact mul_le_mul_right hs_le _
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [withZero_ofAdd_mul]; congr 2; ring
          _ < _ := hlt_ofAdd (by omega)
      have heq_a4 : W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t =
          (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) + 3 * r ^ 2 := by ring
      rw [heq_a4] at hb4'
      have hrest4 : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) < v (3 * r ^ 2) := by
        rw [h3r2]
        have u1 := lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)
        have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
        have u3 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u2 c4)
        have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 h2st_lt)
      rw [val_add_eq_of_lt_left hrest4, h3r2] at hb4'
      exact not_lt_of_ge hb4' h1_lt_4d
  have ht : v t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have ht_lt_t2 : v t < v t ^ 2 := by simpa using withZero_pow_lt_pow ht_gt (by decide : 1 < 2)
    have h1_lt_t2 : (1 : ℤᵐ⁰) < v t ^ 2 := lt_trans ht_gt ht_lt_t2
    have hr2_le : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 2
    have hr3_le : v (r ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 3
    have hrest6 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) < v (t ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₆ < v t ^ 2 := lt_of_le_of_lt ha6 h1_lt_t2
      have c2 : v (r * W.a₄) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha4).trans hr) h1_lt_t2
      have c3 : v (r ^ 2 * W.a₂) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha2).trans hr2_le) h1_lt_t2
      have c4 : v (r ^ 3) < v t ^ 2 := lt_of_le_of_lt hr3_le h1_lt_t2
      have c5 : v (t * W.a₃) < v t ^ 2 := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_t2
      have c6 : v (r * t * W.a₁) < v t ^ 2 :=
        lt_of_le_of_lt ((hmul_le_left ha1).trans (hmul_le_right hr)) ht_lt_t2
      have u1 := lt_of_le_of_lt (v.map_add _ _) (max_lt c1 c2)
      have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
      have u3 := lt_of_le_of_lt (v.map_add _ _) (max_lt u2 c4)
      have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 c6)
    have heq6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) - t ^ 2 := by ring
    rw [heq6] at hb6'
    rw [val_sub_eq_of_lt_left hrest6, map_pow] at hb6'
    exact not_lt_of_ge hb6' h1_lt_t2
  have hs : v s ≤ 1 := by
    by_contra hs_gt
    push Not at hs_gt
    have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs_gt (by decide : 1 < 2)
    have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs_gt hs_lt_s2
    have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
      have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
      have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt ((hmul_le_right hv3_le).trans hr) h1_lt_s2
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
    rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
    exact not_lt_of_ge hb2' h1_lt_s2
  exact ⟨hr, hs, ht⟩

end DVRMinimal
end
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
private lemma dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := W))).2
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
    le_of_not_gt (fun hh ↦ h hh inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma minimal_of_dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (h : ∀ (C : VariableChange K) [IsIntegral R (C • W)],
      valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  constructor
  apply maximalFor_iff_forall_gt.mpr
  simp only [one_smul]
  refine ⟨inferInstance, fun C hc hi ↦ ?_⟩
  haveI := hi
  apply (h C).not_gt
  change (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) <
    (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hc
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hc

private lemma integral_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [Algebra R K] [Algebra S F] (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  obtain ⟨I, rfl⟩ := IsIntegral.integral (R := R) (W := W)
  refine ⟨I.map d.toRingHom, ?_⟩
  change I.map (e.toRingHom.comp (algebraMap R K)) = I.map ((algebraMap S F).comp d.toRingHom)
  congr 1
  exact RingHom.ext hc

private lemma minimal_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (hv : ∀ x, valuation F (maximalIdeal S) (e x) = valuation K (maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  haveI := integral_map d e hc W
  apply minimal_of_dominating_disc
  intro C hI
  let B := C.map e.symm.toRingHom
  have hB : B.map e.toRingHom = C := by simp [B, VariableChange.map_map]
  have hh : (B • W).map e.toRingHom = C • W.map e.toRingHom := by
    rw [← map_variableChange, hB]
  have hci (x : S) : e.symm (algebraMap S F x) = algebraMap R K (d.symm x) :=
    e.injective (by simp [hc])
  haveI : IsIntegral R (B • W) := by
    have hh' := integral_map d.symm e.symm hci (C • W.map e.toRingHom)
    rw [← hh, WeierstrassCurve.map_map] at hh'
    simpa using hh'
  rw [← hh, map_Δ, map_Δ]
  exact (hv _).le.trans ((dominating_disc W B).trans (hv _).symm.le)
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
/-- Two minimal equations for an elliptic curve differ by an integral change of variables. -/
lemma lift_minimal_change {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ B : VariableChange R, B.map (algebraMap R K) = C := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle := dominating_disc (R := R) W C
  haveI : IsIntegral R (C⁻¹ • (C • W)) := by simpa using (inferInstance : IsIntegral R W)
  have hge := dominating_disc (R := R) (C • W) C⁻¹
  have he : v (C • W).Δ = v W.Δ := le_antisymm hle (by simpa using hge)
  have hz : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at he
  have hp : v (↑C.u⁻¹ : K) ^ 12 = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have hu : v (↑C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    simpa [Units.val_inv_eq_inv_val] using this
  have hu' : (↑C.u : K) ∈ MonoidHom.mker v := hu
  rw [show MonoidHom.mker v = _ from mker_valuation_eq_isUnitSubmonoid] at hu'
  obtain ⟨a, ha, h⟩ := hu'
  let b := (show IsUnit a from ha).unit
  have hb : Units.map (algebraMap R K).toMonoidHom b = C.u := Units.ext h
  have hbval : algebraMap R K (b : R) = (C.u : K) := h
  let B := VariableChange.mk b⁻¹ 0 0 0
  let C₀ := VariableChange.mk 1 C.r C.s C.t
  have hmul : B.map (algebraMap R K) * C = C₀ := by
    ext <;> simp [B, C₀, VariableChange.mul_def, hbval]
  have hI : IsIntegral R (C₀ • W) := by
    use B • (C • W).integralModel R
    rw [← hmul, mul_smul]
    exact (congrArg ((B.map (algebraMap R K)) • ·) (baseChange_integralModel_eq R (C • W)).symm).trans
      (map_variableChange _ _ _)
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one hI
  obtain ⟨r, hr⟩ := exists_lift_of_le_one hr
  obtain ⟨s, hs⟩ := exists_lift_of_le_one hs
  obtain ⟨t, ht⟩ := exists_lift_of_le_one ht
  exact ⟨⟨b,r,s,t⟩, VariableChange.ext hb hr hs ht⟩
end

section
open WeierstrassCurve WeierstrassCurve.VariableChange
/-- The affine coordinate bijection, adapted from atlas-lean’s VariableChangePoint
(at commit 805f71dcbadd), preserves the point count in good reduction. -/
private lemma card_change {F : Type*} [Field F] (D : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let f (C : VariableChange F) (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  have mul (A B : VariableChange F) (p) : f (A * B) p = f B (f A p) := by
    ext <;> simp only [f, mul_def, Units.val_mul] <;> ring
  have one (p) : f 1 p = p := by ext <;> simp [f, one_def]
  let g : F × F ≃ F × F := ⟨f D, f D⁻¹,
    fun p ↦ by rw [← mul, mul_inv_cancel, one],
    fun p ↦ by rw [← mul, inv_mul_cancel, one]⟩
  have he (p : F × F) : (D • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (g p).1 (g p).2 := by
    rcases p with ⟨x, y⟩
    change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation
      (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t)
    rw [(D • W).toAffine.equation_iff_variableChange, W.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero, zero_add,
      Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one, Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  exact Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((g.subtypeEquiv he).optionCongr.trans W.toAffine.pointEquiv.symm))
end

section
open WeierstrassCurve Polynomial
private lemma split_change {F : Type*} [Field F] (V : VariableChange F) (W : WeierstrassCurve F) :
    let Q := fun I : WeierstrassCurve F ↦ C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
      C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    (Q W).Splits → (Q (V • W)).Splits := by
  intro Q h
  let u : F := V.u
  let j : F := ↑V.u⁻¹
  have hju : j * u = 1 := V.u.inv_mul
  let T := C u * X + C V.s
  have ht : T.natDegree ≤ 1 := by
    dsimp [T]; compute_degree
  have hconst : 54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄ =
      j ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ - V.s * W.a₁ * W.c₄ - V.s ^ 2 * W.c₄) := by
    simp only [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      variableChange_c₄, c₄, j]
    ring
  have hEq : Q (V • W) = C (j ^ 6) * (Q W).comp T := by
    dsimp only [Q]
    rw [hconst]
    simp only [ofNat_comp, map_ofNat, variableChange_c₄, variableChange_a₁, ← show j = (↑V.u⁻¹ : F) from rfl,
      add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp, T, map_pow, map_sub, map_mul, map_add]
    have hj : (C j : F[X]) * C u = 1 := by rw [← map_mul, hju, map_one]
    linear_combination (norm := ring) -(C j ^ 4 * C W.c₄ * X ^ 2 *
      (C j * C u + 1) + C j ^ 5 * (C W.a₁ + 2 * C V.s) * C W.c₄ * X) * hj
  rw [hEq]
  exact (h.comp_of_natDegree_le_one ht).C_mul _
end

section
open WeierstrassCurve IsLocalRing Polynomial
section
variable {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
lemma reduction_eq_change (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (A : WeierstrassCurve K) (T : WeierstrassCurve F) [IsMinimal R A] [IsMinimal S T]
    (B : VariableChange S) (hB : B.map (algebraMap S F) • A.map e.toRingHom = T) :
    T.reduction S = B.map (residue S) • (A.reduction R).map (ResidueField.mapEquiv d).toRingHom := by
  have hI : T.integralModel S = B • (A.integralModel R).map d.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S F)
    change (T.integralModel S).baseChange F = (B • (A.integralModel R).map d.toRingHom).map (algebraMap S F)
    rw [baseChange_integralModel_eq, ← hB, ← map_variableChange]
    congr 1
    calc A.map e.toRingHom = ((A.integralModel R).baseChange K).map e.toRingHom := by
          rw [baseChange_integralModel_eq]
      _ = _ := congrArg (A.integralModel R).map
          (show e.toRingHom.comp (algebraMap R K) = (algebraMap S F).comp d.toRingHom from RingHom.ext hc)
  unfold reduction
  rw [hI, ← map_variableChange]
  rfl

private lemma mult_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    HasMultiplicativeReduction R A ↔ (A.reduction R).Δ = 0 ∧ (A.reduction R).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff]
  simp only [show IsMinimal R A from inferInstance, true_and, reduction, map_Δ, map_c₄,
    residue_eq_zero_iff, ← integralModel_Δ_eq R A, ← integralModel_c₄_eq R A,
    IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  rw [ne_eq, residue_eq_zero_iff]
  rfl

private lemma split_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    let I := A.reduction R
    HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).Splits := by
  dsimp only
  rw [hasSplitMultiplicativeReduction_iff]
  simp only [reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.map_C, map_Δ, map_a₁, map_a₂, map_c₄, map_b₂, map_b₄,
    map_b₆, map_sub, map_mul, map_add, map_ofNat, Polynomial.map_ofNat]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h, hs⟩
end
end

section
open WeierstrassCurve IsLocalRing Polynomial
private lemma split_map_forward {k l : Type*} [Field k] [Field l] (U : WeierstrassCurve k) (f : k ≃+* l) :
    let Qk (U : WeierstrassCurve k) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    let Ql (U : WeierstrassCurve l) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    (Qk U).Splits → (Ql (U.map f.toRingHom)).Splits := by
  intro Qk Ql h
  have hmap := h.map f.toRingHom
  simpa only [Qk, Ql, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_a₁, map_a₂, map_c₄, map_b₂,
    map_b₄, map_b₆, map_pow, map_add, map_mul, map_sub, map_ofNat, Polynomial.map_ofNat] using hmap

lemma factor_of_reduction {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (W : WeierstrassCurve K) (Y : WeierstrassCurve F)
    (d : ResidueField R ≃+* ResidueField S) (B : VariableChange (ResidueField S))
    (hred : (Y.minimal S).reduction S = B • ((W.minimal R).reduction R).map d.toRingHom) :
    Y.localEulerFactor S = W.localEulerFactor R := by
  classical
  let A := W.minimal R
  let T := Y.minimal S
  let I := A.reduction R
  let J := T.reduction S
  change J = B • I.map d.toRingHom at hred
  have hg : HasGoodReduction S T ↔ HasGoodReduction R A := by
    rw [hasGoodReduction_iff_isElliptic_reduction, hasGoodReduction_iff_isElliptic_reduction]
    change J.IsElliptic ↔ I.IsElliptic
    simp [hred, isElliptic_iff, variableChange_Δ]
  have hm : HasMultiplicativeReduction S T ↔ HasMultiplicativeReduction R A := by
    rw [mult_iff_red, mult_iff_red]
    change J.Δ = 0 ∧ J.c₄ ≠ 0 ↔ I.Δ = 0 ∧ I.c₄ ≠ 0
    simp [hred, variableChange_Δ, variableChange_c₄]
  let QI (U : WeierstrassCurve (ResidueField R)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  let QJ (U : WeierstrassCurve (ResidueField S)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  have hs : HasSplitMultiplicativeReduction S T ↔ HasSplitMultiplicativeReduction R A := by
    have ht : HasSplitMultiplicativeReduction S T ↔ HasMultiplicativeReduction S T ∧ (QJ J).Splits := split_iff_red T
    have ha : HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧ (QI I).Splits := split_iff_red A
    rw [ht, ha, hm]
    apply and_congr_right
    intro _
    change (QJ J).Splits ↔ (QI I).Splits
    rw [hred]
    constructor
    · intro h
      have hh := split_change B⁻¹ (B • I.map d.toRingHom) h
      rw [inv_smul_smul] at hh
      have ht := split_map_forward _ d.symm hh
      simpa [WeierstrassCurve.map_map, QI] using ht
    · intro h
      exact split_change B _ (split_map_forward I d h)
  have hc (h : HasGoodReduction R A) : Nat.card J.toAffine.Point = Nat.card I.toAffine.Point := by
    haveI : I.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp h
    obtain ⟨g⟩ := points_map_equiv d I.toAffine
    rw [hred, card_change]
    exact Nat.card_congr g.symm.toEquiv
  have hn : Nat.card (ResidueField S) = Nat.card (ResidueField R) := Nat.card_congr d.symm.toEquiv
  unfold localEulerFactor localPowerSeries localPolynomial
  by_cases h : HasGoodReduction R A
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_pos h, if_pos (hg.mpr h), hn]
    rw [show Nat.card (T.reduction S).toAffine.Point = Nat.card (A.reduction R).toAffine.Point from hc h]
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_neg h, if_neg (hg.not.mpr h), hn, hs, hm]
end

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
private lemma local_factor_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).localEulerFactor S = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := W.map e.toRingHom
  let T := Y.minimal S
  have hv := valuation_equiv d e hc (v := maximalIdeal R) (w := maximalIdeal S)
    (IsLocalRing.map_ringEquiv_maximalIdeal d).symm
  haveI : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  haveI := minimal_map d e hc hv A
  let C := (Y.exists_isMinimal S).choose * ((W.exists_isMinimal R).choose.map e.toRingHom)⁻¹
  have hC : C • A.map e.toRingHom = T := by
    dsimp only [C, A, T, minimal]
    rw [← map_variableChange, mul_smul, inv_smul_smul]
  haveI : IsMinimal S (C • A.map e.toRingHom) := hC ▸ inferInstanceAs (IsMinimal S T)
  obtain ⟨B, hb⟩ := lift_minimal_change (R := S) (A.map e.toRingHom) C
  apply factor_of_reduction W Y (IsLocalRing.ResidueField.mapEquiv d) (B.map (IsLocalRing.residue S))
  exact reduction_eq_change d e hc A T B (hb ▸ hC)

open NumberField IsDedekindDomain.HeightOneSpectrum
/-- A field isomorphism reindexes the Euler product and preserves its factors. -/
lemma LFunction_map {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    (e : K ≃+* F) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let d := RingOfIntegers.mapRingEquiv e
  obtain ⟨p, hp⟩ := heightOneEquiv_exists d
  let f (v : HeightOneSpectrum (𝓞 F)) := ((W.map e.toRingHom).baseChange (v.adicCompletion F)).localEulerFactor
    (v.adicCompletionIntegers F)
  letI : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  unfold LFunction ArithmeticFunction.eulerProduct
  rw [← p.tprod_eq f]
  apply tprod_congr
  intro v
  obtain ⟨g, hg, D, hD⟩ := completions_equiv e v (p v)
    (valuation_equiv d e (fun _ ↦ rfl) (hp v))
  have hY : (W.map e.toRingHom).baseChange ((p v).adicCompletion F) =
      (W.baseChange (v.adicCompletion K)).map g.toRingHom :=
    congrArg W.map (show ((algebraMap F _).comp e.toRingHom) = g.toRingHom.comp (algebraMap K _) from
      RingHom.ext (fun x ↦ (hg x).symm))
  dsimp only [f]
  rw [hY]
  haveI : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  exact local_factor_map D g hD _

end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing

lemma localEulerFactor_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    (V • W).localEulerFactor R = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := V • W
  let T := Y.minimal R
  haveI : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  let C_min : VariableChange K :=
    (Y.exists_isMinimal R).choose * V * (W.exists_isMinimal R).choose⁻¹
  have hC : C_min • A = T := by
    dsimp only [C_min, A, T, Y, minimal]
    rw [mul_smul, mul_smul, inv_smul_smul]
  haveI : IsMinimal R (C_min • A) := hC ▸ inferInstanceAs (IsMinimal R T)
  obtain ⟨B, hB⟩ := lift_minimal_change (R := R) A C_min
  apply factor_of_reduction W Y (ResidueField.mapEquiv (RingEquiv.refl R)) (B.map (residue R))
  apply reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl K) (fun _ ↦ rfl) A T B
  have hmapA : A.map (RingEquiv.refl K).toRingHom = A := WeierstrassCurve.map_id A
  rw [hmapA, hB, hC]

lemma LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    (V • W).LFunction = W.LFunction := by
  letI : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  apply tprod_congr
  intro v
  have hbc : (V • W).baseChange (v.adicCompletion K) =
      (V.map (algebraMap K (v.adicCompletion K))) • W.baseChange (v.adicCompletion K) := by
    change (V • W).map (algebraMap K (v.adicCompletion K)) =
      (V.map (algebraMap K (v.adicCompletion K))) • W.map (algebraMap K (v.adicCompletion K))
    rw [map_variableChange]
  rw [hbc]
  haveI : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  exact localEulerFactor_variableChange (W.baseChange (v.adicCompletion K)) _

end

section VariableChangeMordellWeil
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.VariableChange

lemma points_variableChange_addEquiv {F : Type*} [Field F] [DecidableEq F]
    (D : VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    Nonempty ((D • W).toAffine.Point ≃+ W.toAffine.Point) := by
  let fx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
  let fy (C : VariableChange F) (x y : F) : F :=
    (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
  have hmul_x (A B : VariableChange F) (x : F) :
      fx (A * B) x = fx B (fx A x) := by
    simp only [fx, mul_def, Units.val_mul]; ring
  have hmul_y (A B : VariableChange F) (x y : F) :
      fy (A * B) x y = fy B (fx A x) (fy A x y) := by
    simp only [fx, fy, mul_def, Units.val_mul]; ring
  have hone_x (x : F) : fx 1 x = x := by simp [fx, one_def]
  have hone_y (x y : F) : fy 1 x y = y := by simp [fy, one_def]
  have heq_iff (E : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
      (C • E).toAffine.Equation x y ↔ E.toAffine.Equation (fx C x) (fy C x y) := by
    rw [(C • E).toAffine.equation_iff_variableChange, E.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [fx, fy, Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero,
      zero_add, Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
      Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  have hns_fwd {x y : F} (h : (D • W).toAffine.Nonsingular x y) :
      W.toAffine.Nonsingular (fx D x) (fy D x y) :=
    W.toAffine.equation_iff_nonsingular.mp ((heq_iff W D x y).mp h.1)
  have hns_bwd {x y : F} (h : W.toAffine.Nonsingular x y) :
      (D • W).toAffine.Nonsingular (fx D⁻¹ x) (fy D⁻¹ x y) := by
    have heq : (D⁻¹ • (D • W)).toAffine.Equation x y := by
      simpa [inv_smul_smul] using h.1
    exact (D • W).toAffine.equation_iff_nonsingular.mp ((heq_iff (D • W) D⁻¹ x y).mp heq)
  let toFun : (D • W).toAffine.Point → W.toAffine.Point
    | 0 => 0
    | .some x y h => .some (fx D x) (fy D x y) (hns_fwd h)
  let invFun : W.toAffine.Point → (D • W).toAffine.Point
    | 0 => 0
    | .some x y h => .some (fx D⁻¹ x) (fy D⁻¹ x y) (hns_bwd h)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Point.some.injEq]
      rw [← hmul_x, ← hmul_y, mul_inv_cancel, hone_x, hone_y]
      exact ⟨rfl, rfl⟩
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Point.some.injEq]
      rw [← hmul_x, ← hmul_y, inv_mul_cancel, hone_x, hone_y]
      exact ⟨rfl, rfl⟩
  have hu0 : (D.u : F) ≠ 0 := D.u.ne_zero
  have hfx_inj {x₁ x₂ : F} : fx D x₁ = fx D x₂ ↔ x₁ = x₂ := by
    dsimp [fx]
    constructor
    · intro h
      have h' : (D.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hu0))
    · rintro rfl; rfl
  have hnegY (x y : F) :
      fy D x ((D • W).toAffine.negY x y) = W.toAffine.negY (fx D x) (fy D x y) := by
    simp only [fx, fy, Affine.negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    change (D.u : F) ^ 3 * (-y - (D.u : F)⁻¹ * (W.a₁ + 2 * D.s) * x -
        (D.u : F)⁻¹ ^ 3 * (W.a₃ + D.r * W.a₁ + 2 * D.t)) +
        (D.u : F) ^ 2 * D.s * x + D.t =
      -((D.u : F) ^ 3 * y + (D.u : F) ^ 2 * D.s * x + D.t) -
        W.a₁ * ((D.u : F) ^ 2 * x + D.r) - W.a₃
    field_simp [hu0]
    ring
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
            map_add' := ?_ }⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
  any_goals rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (D • W).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have hx' : fx D x₁ = fx D x₂ := congrArg (fx D) hxy.1
    have hy' : fy D x₁ y₁ = W.toAffine.negY (fx D x₂) (fy D x₂ y₂) := by
      rw [hxy.1, hxy.2, hnegY]
    change (0 : W.toAffine.Point) =
      Point.some (fx D x₁) (fy D x₁ y₁) (hns_fwd h₁) +
        Point.some (fx D x₂) (fy D x₂ y₂) (hns_fwd h₂)
    exact (Point.add_of_Y_eq hx' hy').symm
  · have hxy' : ¬(fx D x₁ = fx D x₂ ∧ fy D x₁ y₁ = W.toAffine.negY (fx D x₂) (fy D x₂ y₂)) := by
      rintro ⟨hx', hy'⟩
      have hx : x₁ = x₂ := hfx_inj.mp hx'
      subst hx
      rw [← hnegY x₁ y₂] at hy'
      have hy0 : (D.u : F) ^ 3 * (y₁ - (D • W).toAffine.negY x₁ y₂) = 0 := by
        dsimp only [fy] at hy'
        linear_combination hy'
      exact hxy ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (pow_ne_zero 3 hu0))⟩
    rw [Point.add_some hxy]
    change toFun (Point.some _ _ (Affine.nonsingular_add h₁ h₂ hxy)) =
      Point.some (fx D x₁) (fy D x₁ y₁) (hns_fwd h₁) +
        Point.some (fx D x₂) (fy D x₂ y₂) (hns_fwd h₂)
    rw [Point.add_some hxy']
    simp only [toFun, Point.some.injEq]
    have hslope : W.toAffine.slope (fx D x₁) (fx D x₂) (fy D x₁ y₁) (fy D x₂ y₂) =
        (D.u : F) * (D • W).toAffine.slope x₁ x₂ y₁ y₂ + D.s := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (D • W).toAffine.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
        rcases hx, (D • W).toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy with ⟨rfl, rfl⟩
        have hy' : fy D x₁ y₁ ≠ W.toAffine.negY (fx D x₁) (fy D x₁ y₁) := fun h ↦ hxy' ⟨rfl, h⟩
        rw [W.toAffine.slope_of_Y_ne rfl hy', (D • W).toAffine.slope_of_Y_ne rfl hy]
        have hden_eq : fy D x₁ y₁ - W.toAffine.negY (fx D x₁) (fy D x₁ y₁) =
            (D.u : F) ^ 3 * (y₁ - (D • W).toAffine.negY x₁ y₁) := by
          rw [← hnegY]; dsimp only [fy]; ring
        have hden_ne : y₁ - (D • W).toAffine.negY x₁ y₁ ≠ 0 :=
          sub_ne_zero.mpr hy
        rw [hden_eq]
        field_simp [hu0, hden_ne]
        dsimp only [WeierstrassCurve.toAffine]
        simp only [fx, fy, Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
          variableChange_a₄, Units.val_inv_eq_inv_val]
        field_simp [hu0]
        ring
      · have hx' : fx D x₁ ≠ fx D x₂ := mt hfx_inj.mp hx
        rw [W.toAffine.slope_of_X_ne hx', (D • W).toAffine.slope_of_X_ne hx]
        have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hdx' : fx D x₁ - fx D x₂ = (D.u : F) ^ 2 * (x₁ - x₂) := by dsimp [fx]; ring
        rw [hdx']
        dsimp [fy]
        field_simp [hu0, hdx]
        ring
    let L := (D • W).toAffine.slope x₁ x₂ y₁ y₂
    have haddX : fx D ((D • W).toAffine.addX x₁ x₂ L) =
        W.toAffine.addX (fx D x₁) (fx D x₂) ((D.u : F) * L + D.s) := by
      dsimp only [WeierstrassCurve.toAffine]
      simp only [fx, Affine.addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [hu0]
      ring
    have haddY : fy D ((D • W).toAffine.addX x₁ x₂ L) ((D • W).toAffine.addY x₁ x₂ y₁ L) =
        W.toAffine.addY (fx D x₁) (fx D x₂) (fy D x₁ y₁) ((D.u : F) * L + D.s) := by
      simp only [Affine.addY]
      rw [hnegY, haddX]
      congr 1
      simp only [Affine.negAddY]
      rw [← haddX]
      dsimp [fx, fy]
      ring
    rw [hslope]
    exact ⟨haddX, haddY⟩

lemma finrank_point_variableChange {F : Type*} [Field F] [DecidableEq F]
    (D : VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    Module.finrank ℤ (D • W).toAffine.Point = Module.finrank ℤ W.toAffine.Point := by
  obtain ⟨e⟩ := points_variableChange_addEquiv D W
  exact e.toIntLinearEquiv.finrank_eq

end VariableChangeMordellWeil
section GaloisEquivariantVariableChange
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.VariableChange
open scoped Classical

lemma galoisRep_variableChange_addEquiv
    (D : VariableChange ℚ) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ e : (D • E).toAffine.galoisRepresentation.V ≃+ E.toAffine.galoisRepresentation.V,
      ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (P : (D • E).toAffine.galoisRepresentation.V),
        e ((D • E).toAffine.galoisRepresentation.ρ σ P) =
          E.toAffine.galoisRepresentation.ρ σ (e P) := by
  let DK : VariableChange (AlgebraicClosure ℚ) := D.map (algebraMap ℚ (AlgebraicClosure ℚ))
  let EK : WeierstrassCurve (AlgebraicClosure ℚ) := E.baseChange (AlgebraicClosure ℚ)
  have hDE_eq : ((D • E).toAffine)⁄(AlgebraicClosure ℚ) = (DK • EK).toAffine := by
    change ((D • E).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine = (DK • EK).toAffine
    rw [← map_variableChange]
    rfl
  let fx (C : VariableChange (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ :=
    (C.u : AlgebraicClosure ℚ) ^ 2 * x + C.r
  let fy (C : VariableChange (AlgebraicClosure ℚ)) (x y : AlgebraicClosure ℚ) : AlgebraicClosure ℚ :=
    (C.u : AlgebraicClosure ℚ) ^ 3 * y + (C.u : AlgebraicClosure ℚ) ^ 2 * C.s * x + C.t
  have hmul_x (A B : VariableChange (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) :
      fx (A * B) x = fx B (fx A x) := by
    simp only [fx, mul_def, Units.val_mul]; ring
  have hmul_y (A B : VariableChange (AlgebraicClosure ℚ)) (x y : AlgebraicClosure ℚ) :
      fy (A * B) x y = fy B (fx A x) (fy A x y) := by
    simp only [fx, fy, mul_def, Units.val_mul]; ring
  have hone_x (x : AlgebraicClosure ℚ) : fx 1 x = x := by simp [fx, one_def]
  have hone_y (x y : AlgebraicClosure ℚ) : fy 1 x y = y := by simp [fy, one_def]
  have heq_iff (M : WeierstrassCurve (AlgebraicClosure ℚ))
      (C : VariableChange (AlgebraicClosure ℚ)) (x y : AlgebraicClosure ℚ) :
      (C • M).toAffine.Equation x y ↔ M.toAffine.Equation (fx C x) (fy C x y) := by
    rw [(C • M).toAffine.equation_iff_variableChange, M.toAffine.equation_iff_variableChange,
      ← mul_smul]
    dsimp only [WeierstrassCurve.toAffine]
    simp only [fx, fy, Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero,
      zero_add, Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
      Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  have : EK.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have hns_fwd {x y : AlgebraicClosure ℚ}
      (h : (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Nonsingular x y) :
      (E.toAffine⁄(AlgebraicClosure ℚ)).Nonsingular (fx DK x) (fy DK x y) := by
    have h' : (DK • EK).toAffine.Nonsingular x y := by rwa [← hDE_eq]
    exact EK.toAffine.equation_iff_nonsingular.mp ((heq_iff EK DK x y).mp h'.1)
  have hns_bwd {x y : AlgebraicClosure ℚ}
      (h : (E.toAffine⁄(AlgebraicClosure ℚ)).Nonsingular x y) :
      (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Nonsingular (fx DK⁻¹ x) (fy DK⁻¹ x y) := by
    have heq : (DK⁻¹ • (DK • EK)).toAffine.Equation x y := by
      simpa [inv_smul_smul] using h.1
    have h' : (DK • EK).toAffine.Nonsingular (fx DK⁻¹ x) (fy DK⁻¹ x y) :=
      (DK • EK).toAffine.equation_iff_nonsingular.mp ((heq_iff (DK • EK) DK⁻¹ x y).mp heq)
    rwa [hDE_eq]
  let toFun : (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Point →
      (E.toAffine⁄(AlgebraicClosure ℚ)).Point
    | 0 => 0
    | .some x y h => .some (fx DK x) (fy DK x y) (hns_fwd h)
  let invFun : (E.toAffine⁄(AlgebraicClosure ℚ)).Point →
      (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Point
    | 0 => 0
    | .some x y h => .some (fx DK⁻¹ x) (fy DK⁻¹ x y) (hns_bwd h)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Point.some.injEq]
      rw [← hmul_x, ← hmul_y, mul_inv_cancel, hone_x, hone_y]
      exact ⟨rfl, rfl⟩
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Point.some.injEq]
      rw [← hmul_x, ← hmul_y, inv_mul_cancel, hone_x, hone_y]
      exact ⟨rfl, rfl⟩
  have hu0 : (DK.u : AlgebraicClosure ℚ) ≠ 0 := DK.u.ne_zero
  have hfx_inj {x₁ x₂ : AlgebraicClosure ℚ} : fx DK x₁ = fx DK x₂ ↔ x₁ = x₂ := by
    dsimp [fx]
    constructor
    · intro h
      have h' : (DK.u : AlgebraicClosure ℚ) ^ 2 * (x₁ - x₂) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hu0))
    · rintro rfl; rfl
  have hnegY (x y : AlgebraicClosure ℚ) :
      fy DK x ((((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x y) =
        (E.toAffine⁄(AlgebraicClosure ℚ)).negY (fx DK x) (fy DK x y) := by
    rw [hDE_eq]
    change fy DK x ((DK • EK).toAffine.negY x y) = EK.toAffine.negY (fx DK x) (fy DK x y)
    dsimp only [WeierstrassCurve.toAffine]
    simp only [fx, fy, Affine.negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp [hu0]
    ring
  let e₀ : (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Point ≃+
      (E.toAffine⁄(AlgebraicClosure ℚ)).Point :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_add' := by
        rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
        any_goals rfl
        by_cases hxy : x₁ = x₂ ∧ y₁ = (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          have hx' : fx DK x₁ = fx DK x₂ := congrArg (fx DK) hxy.1
          have hy' : fy DK x₁ y₁ = (E.toAffine⁄(AlgebraicClosure ℚ)).negY (fx DK x₂) (fy DK x₂ y₂) := by
            rw [hxy.1, hxy.2, hnegY]
          change (0 : (E.toAffine⁄(AlgebraicClosure ℚ)).Point) =
            Point.some (fx DK x₁) (fy DK x₁ y₁) (hns_fwd h₁) +
              Point.some (fx DK x₂) (fy DK x₂ y₂) (hns_fwd h₂)
          exact (Point.add_of_Y_eq hx' hy').symm
        · have hxy' : ¬(fx DK x₁ = fx DK x₂ ∧
              fy DK x₁ y₁ = (E.toAffine⁄(AlgebraicClosure ℚ)).negY (fx DK x₂) (fy DK x₂ y₂)) := by
            rintro ⟨hx', hy'⟩
            have hx : x₁ = x₂ := hfx_inj.mp hx'
            subst hx
            rw [← hnegY x₁ y₂] at hy'
            have hy0 : (DK.u : AlgebraicClosure ℚ) ^ 3 *
                (y₁ - (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x₁ y₂) = 0 := by
              dsimp only [fy] at hy'
              linear_combination hy'
            exact hxy ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (pow_ne_zero 3 hu0))⟩
          rw [Point.add_some hxy]
          change toFun (Point.some _ _ (Affine.nonsingular_add h₁ h₂ hxy)) =
            Point.some (fx DK x₁) (fy DK x₁ y₁) (hns_fwd h₁) +
              Point.some (fx DK x₂) (fy DK x₂ y₂) (hns_fwd h₂)
          rw [Point.add_some hxy']
          simp only [toFun, Point.some.injEq]
          have hslope : (E.toAffine⁄(AlgebraicClosure ℚ)).slope (fx DK x₁) (fx DK x₂)
              (fy DK x₁ y₁) (fy DK x₂ y₂) =
              (DK.u : AlgebraicClosure ℚ) *
                (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).slope x₁ x₂ y₁ y₂ + DK.s := by
            by_cases hx : x₁ = x₂
            · have hy : y₁ ≠ (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x₂ y₂ :=
                fun h ↦ hxy ⟨hx, h⟩
              rcases hx, ((((D • E).toAffine)⁄(AlgebraicClosure ℚ)).Y_eq_of_Y_ne
                h₁.1 h₂.1 hx hy) with ⟨rfl, rfl⟩
              have hy' : fy DK x₁ y₁ ≠
                  (E.toAffine⁄(AlgebraicClosure ℚ)).negY (fx DK x₁) (fy DK x₁ y₁) :=
                fun h ↦ hxy' ⟨rfl, h⟩
              rw [(E.toAffine⁄(AlgebraicClosure ℚ)).slope_of_Y_ne rfl hy',
                (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).slope_of_Y_ne rfl hy]
              have hden_eq : fy DK x₁ y₁ -
                  (E.toAffine⁄(AlgebraicClosure ℚ)).negY (fx DK x₁) (fy DK x₁ y₁) =
                  (DK.u : AlgebraicClosure ℚ) ^ 3 *
                    (y₁ - (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x₁ y₁) := by
                rw [← hnegY]; dsimp only [fy]; ring
              have hden_ne : y₁ - (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).negY x₁ y₁ ≠ 0 :=
                sub_ne_zero.mpr hy
              rw [hden_eq]
              field_simp [hu0, hden_ne]
              rw [hDE_eq]
              dsimp only [EK, WeierstrassCurve.toAffine, Affine.baseChange,
                WeierstrassCurve.baseChange, WeierstrassCurve.map]
              simp only [fx, fy, Affine.negY, variableChange_a₁, variableChange_a₂,
                variableChange_a₃, variableChange_a₄, Units.val_inv_eq_inv_val]
              field_simp [hu0]
              ring
            · have hx' : fx DK x₁ ≠ fx DK x₂ := mt hfx_inj.mp hx
              rw [(E.toAffine⁄(AlgebraicClosure ℚ)).slope_of_X_ne hx',
                (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).slope_of_X_ne hx]
              have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              have hdx' : fx DK x₁ - fx DK x₂ = (DK.u : AlgebraicClosure ℚ) ^ 2 * (x₁ - x₂) := by
                dsimp [fx]; ring
              rw [hdx']
              dsimp [fy]
              field_simp [hu0, hdx]
              ring
          let L := (((D • E).toAffine)⁄(AlgebraicClosure ℚ)).slope x₁ x₂ y₁ y₂
          have haddX : fx DK ((((D • E).toAffine)⁄(AlgebraicClosure ℚ)).addX x₁ x₂ L) =
              (E.toAffine⁄(AlgebraicClosure ℚ)).addX (fx DK x₁) (fx DK x₂)
                ((DK.u : AlgebraicClosure ℚ) * L + DK.s) := by
            rw [hDE_eq]
            change fx DK ((DK • EK).toAffine.addX x₁ x₂ L) =
              EK.toAffine.addX (fx DK x₁) (fx DK x₂) ((DK.u : AlgebraicClosure ℚ) * L + DK.s)
            dsimp only [WeierstrassCurve.toAffine]
            simp only [fx, Affine.addX, variableChange_a₁, variableChange_a₂,
              Units.val_inv_eq_inv_val]
            field_simp [hu0]
            ring
          have haddY : fy DK ((((D • E).toAffine)⁄(AlgebraicClosure ℚ)).addX x₁ x₂ L)
              ((((D • E).toAffine)⁄(AlgebraicClosure ℚ)).addY x₁ x₂ y₁ L) =
              (E.toAffine⁄(AlgebraicClosure ℚ)).addY (fx DK x₁) (fx DK x₂) (fy DK x₁ y₁)
                ((DK.u : AlgebraicClosure ℚ) * L + DK.s) := by
            simp only [Affine.addY]
            rw [hnegY, haddX]
            congr 1
            simp only [Affine.negAddY]
            rw [← haddX]
            dsimp [fx, fy]
            ring
          rw [hslope]
          exact ⟨haddX, haddY⟩ }
  let e : (D • E).toAffine.galoisRepresentation.V ≃+ E.toAffine.galoisRepresentation.V := e₀
  refine ⟨e, fun σ P ↦ ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · let φ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ := σ.toAlgHom
    have hDKu : (DK.u : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) D.u := rfl
    have hDKr : DK.r = algebraMap ℚ (AlgebraicClosure ℚ) D.r := rfl
    have hDKs : DK.s = algebraMap ℚ (AlgebraicClosure ℚ) D.s := rfl
    have hDKt : DK.t = algebraMap ℚ (AlgebraicClosure ℚ) D.t := rfl
    have hcomm_x : fx DK (φ x) = φ (fx DK x) := by
      dsimp only [fx]
      rw [hDKu, hDKr]
      simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    have hcomm_y : fy DK (φ x) (φ y) = φ (fy DK x y) := by
      dsimp only [fy]
      rw [hDKu, hDKs, hDKt]
      simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    exact (Point.some.injEq ..).mpr ⟨hcomm_x, hcomm_y⟩

end GaloisEquivariantVariableChange

section SummableThree
open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain Polynomial
open scoped Topology

lemma equationFiber_natCard_le_two {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [show Nat.card {y : F // W.Equation x y} = Set.ncard {y : F | W.Equation x y} from rfl]
  have hset : {y : F | W.Equation x y} = p.rootSet F := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, WeierstrassCurve.Affine.equation_iff]
    dsimp [p]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact (Polynomial.ncard_rootSet_le p F).trans hdeg.le

lemma natCard_point_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  letI : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  letI : Finite W.Point := Finite.of_injective encode hinj
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} :=
    { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨@Nat.card_pos W.Point ⟨.zero⟩ _, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := Finite.card_option
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr eqv, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

lemma powerSeries_inv_quad_bound {a b q : ℤ} (hq : 1 ≤ q) (ha : |a| ≤ q) (hb : |b| ≤ q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |F.coeff m| ≤ (2 * q) ^ m := by
  have hpoly : ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  rw [hpoly] at hF
  have h0 : F.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul] using hc
  have hmul1 : ∀ k : ℕ, (F * (PowerSeries.C a * PowerSeries.X)).coeff (k + 1) = a * F.coeff k := by
    intro k
    have : F * (PowerSeries.C a * PowerSeries.X) = (PowerSeries.C a * F) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hmul2_one : (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff 1 = 0 := by
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hmul2 : ∀ k : ℕ, (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff (k + 2) = b * F.coeff k := by
    intro k
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · rw [h0]; simp
    · have h1 := congrArg (PowerSeries.coeff 1) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 0, hmul2_one, add_zero, h0, mul_one,
        PowerSeries.coeff_one, if_neg one_ne_zero] at h1
      have hF1 : F.coeff 1 = a := sub_eq_zero.mp h1
      rw [hF1, pow_one]; linarith
    · have hn := congrArg (PowerSeries.coeff (n + 2)) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 (n + 1), hmul2 n,
        PowerSeries.coeff_one, if_neg (by omega)] at hn
      have hrec : F.coeff (n + 2) = a * F.coeff (n + 1) + (-b) * F.coeff n := by linarith
      have ih1 : |F.coeff (n + 1)| ≤ (2 * q) ^ (n + 1) := ih (n + 1) (by omega)
      have ih0 : |F.coeff n| ≤ (2 * q) ^ n := ih n (by omega)
      have hpow0 : 0 ≤ (2 * q) ^ n := pow_nonneg (by linarith) n
      have hpow1 : 0 ≤ (2 * q) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
      rw [hrec]
      calc
        |a * F.coeff (n + 1) + (-b) * F.coeff n|
            ≤ |a * F.coeff (n + 1)| + |(-b) * F.coeff n| := abs_add_le _ _
        _ = |a| * |F.coeff (n + 1)| + |b| * |F.coeff n| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ q * (2 * q) ^ (n + 1) + q * (2 * q) ^ n :=
          add_le_add (mul_le_mul ha ih1 (abs_nonneg _) (by linarith))
            (mul_le_mul hb ih0 (abs_nonneg _) (by linarith))
        _ = (2 * q ^ 2 + q) * (2 * q) ^ n := by rw [pow_succ]; ring
        _ ≤ (4 * q ^ 2) * (2 * q) ^ n := mul_le_mul_of_nonneg_right (by nlinarith) hpow0
        _ = (2 * q) ^ (n + 2) := by rw [pow_add]; ring

lemma localPowerSeries_coeff_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (m : ℕ) :
    |(((W.localPowerSeries R).coeff m : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ m := by
  classical
  let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : 0 < Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hFp : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    exact PowerSeries.invOfUnit_mul _ _ hc
  suffices hint : |(W.localPowerSeries R).coeff m| ≤ (2 * q) ^ m by
    exact_mod_cast hint
  obtain ⟨a, b, ha, hb, hp⟩ : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧
      W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
    unfold localPolynomial
    split_ifs with hg hm hm'
    · let C' := ((W.minimal R).reduction R).toAffine
      obtain ⟨hlo, hhi⟩ := natCard_point_bounds C'
      refine ⟨q + 1 - (Nat.card C'.Point : ℤ), q, ?_, ?_, rfl⟩
      · rw [abs_le]
        dsimp [q] at *
        constructor <;> omega
      · rw [abs_of_nonneg (by linarith)]
    · refine ⟨1, 0, by rw [abs_one]; exact hq, by simp; linarith, by simp⟩
    · refine ⟨-1, 0, by simp [hq], by simp; linarith, ?_⟩
      ext k; rcases k with _ | _ | k <;> simp
    · refine ⟨0, 0, by simp; linarith, by simp; linarith, by simp⟩
  rw [hp] at hFp
  exact powerSeries_inv_quad_bound hq ha hb _ hFp m

lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

lemma adicCompletionIntegers_residueField_equiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hball : {z : v.adicCompletion K | Valued.v (z - (x : v.adicCompletion K)) < 1} ∈
        nhds (x : v.adicCompletion K) := by
      rw [Valued.mem_nhds]
      exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨w, hwball, z, rfl⟩ :=
      mem_closure_iff_nhds.mp ((v.denseRange_algebraMap K) (x : v.adicCompletion K)) _ hball
    rw [Set.mem_setOf_eq] at hwball
    have hz1 : v.valuation K z ≤ 1 := by
      rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
        (v.valuedAdicCompletion_eq_valuation' z).symm]
      calc Valued.v (algebraMap K (v.adicCompletion K) z)
          = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
              + (x : v.adicCompletion K)) := by ring_nf
        _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
              (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le hwball.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))))).mpr ?_
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
        algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
        show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
          v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
        Valuation.map_sub_swap]
      simpa using ha
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
        = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
            + (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
          ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

lemma local_card_eq_norm {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
  exact Nat.card_congr e.symm.toEquiv

lemma prime_norm_sq_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
  classical
  let A : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) | I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hx2⟩ :=
    (hn.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A (2 : ℝ) := hxS.of_re_le_re hx2.le
  have hnorm := summable_norm_iff.mpr htS
  let F : Ideal (𝓞 K) → ℝ := fun I ↦ ((I.absNorm : ℝ) ^ 2)⁻¹
  have hId : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) | I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A ((2 : ℝ) : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) | I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) | I.absNorm = n}) : F i.val = ((n : ℝ) ^ 2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ 2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_re, Real.rpow_two]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv, Nat.card_eq_fintype_card]
  exact hId.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

lemma boundedSums_mul_three {B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : ∀ S : Finset ℕ, ∑ n ∈ S, |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B)
    (hg : ∀ S : Finset ℕ, ∑ n ∈ S, |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ D) :
    ∀ S : Finset ℕ, ∑ n ∈ S, |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B * D := by
  classical
  intro S
  let wf : ℕ → ℝ := fun n ↦ |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let wg : ℕ → ℝ := fun n ↦ |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let H : ℕ × ℕ → ℝ := fun p ↦ wf p.1 * wg p.2
  have hterm (n : ℕ) : |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, mul_pow, Int.cast_mul, abs_mul]
        dsimp [H, wf, wg]
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) :=
    fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by dsimp [H, wf, wg]; positivity
    _ = (∑ i ∈ pairs.image Prod.fst, wf i) * ∑ j ∈ pairs.image Prod.snd, wg j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by dsimp [wg]; positivity)
      (by simpa using hf ∅)

lemma lFunction_summable_three (K : Type*) [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3) := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  letI : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have hfin_res : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    intro v
    obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv
  have hq2 : ∀ v, 1 < q v := by
    intro v
    letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (hfin_res v)
    letI : Field (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := inferInstance
    dsimp [q]
    rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  have hloc : ∀ v, ∀ S : Finset ℕ, ∑ n ∈ S, |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤
      1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
    intro v S
    let w : ℕ → ℝ := fun n ↦ |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3
    let r : ℝ := 2 * ((q v : ℝ) ^ 2)⁻¹
    have hqv2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq2 v
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp [r]
      have hsq : (4 : ℝ) ≤ (q v : ℝ) ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hgeom := hasSum_geometric_of_lt_one hr_nonneg (hr_half.trans_lt (by norm_num))
    have hcoeff (m : ℕ) : w (q v ^ m) ≤ r ^ m := by
      letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := hfin_res v
      have hb := localPowerSeries_coeff_bound (R := v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K)) m
      rw [local_card_eq_norm v] at hb
      dsimp [w, F, q]
      rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow, ← pow_mul, mul_comm m 3, pow_mul]
      calc
        |(((G v).coeff m : ℤ) : ℝ)| / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m
            ≤ (2 * (v.asIdeal.absNorm : ℝ)) ^ m / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m :=
          div_le_div_of_nonneg_right hb (by positivity)
        _ = r ^ m := by
          rw [← div_pow]
          congr 1
          dsimp [r, q]
          field_simp
    have hoff (n : ℕ) (hn : n ∉ Set.range (q v ^ ·)) : w n = 0 := by
      simp [w, F, ofPowerSeries_apply (hq2 v), Function.extend_apply' _ _ _ hn]
    have hinj := Nat.pow_right_injective (hq2 v)
    have hsub : Function.support w ⊆ Set.range (q v ^ ·) := fun n hn ↦ by
      by_contra he; exact hn (hoff n he)
    have hcomp : Summable (w ∘ (q v ^ ·)) :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; positivity) hcoeff
    have hw := (hinj.summable_iff hoff).mp hcomp
    calc
      ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ by dsimp [w]; positivity)
      _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
      _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
      _ ≤ 1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
        have h1mr : 1 / 2 ≤ 1 - r := by linarith
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        dsimp [r] at h1mr ⊢
        nlinarith [show 0 ≤ ((q v : ℝ) ^ 2)⁻¹ by positivity]
  let b : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ 4 * ((q v : ℝ) ^ 2)⁻¹
  have hb0 : ∀ v, 0 ≤ b v := fun v ↦ by dsimp [b]; positivity
  have hbsu : Summable b := (prime_norm_sq_summable K).mul_left 4
  have hprod (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∀ S : Finset ℕ, ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, (1 + b v) := by
    induction T using Finset.induction_on with
    | empty =>
      intro S
      have he (n : ℕ) : |(((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 =
          if n = 1 then 1 else 0 := by
        by_cases h : n = 1 <;> simp [h]
      simp_rw [Finset.prod_empty, he]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | insert v T hv ih =>
      intro S
      rw [prod_insert hv, prod_insert hv]
      exact boundedSums_mul_three (hloc v) ih S
  have hstab := tendsTo_eulerProduct_ofPowerSeries q G h0
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, local_card_eq_norm]
  have hB : ∀ S : Finset ℕ, ∑ n ∈ S, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 ≤
      Real.exp (∑' v, b v) := by
    intro S
    rw [heqF]
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ hstab n).exists
    calc
      ∑ n ∈ S, ‖((eulerProduct F n : ℤ) : ℂ)‖ / (n : ℝ) ^ 3
          = ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Complex.norm_intCast, ← hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
      _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb0
      _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hbsu.sum_le_tsum T (fun v _ ↦ hb0 v))
  exact summable_of_sum_le (fun n ↦ by positivity) hB
end SummableThree

section NonvanishingAndResidue
open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology

lemma lFunction_apply_one {K : Type*} [Field K] [NumberField K]
    (hloc_card : ∀ v : HeightOneSpectrum (𝓞 K),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm)
    (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  have : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  have hprod1 : ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∏ v ∈ S, F v) 1 = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton]
      dsimp only [F]
      rw [ofPowerSeries_apply_one, h0 v, one_mul, ih]
  obtain ⟨T, hT⟩ := (tendsTo_eulerProduct_ofPowerSeries q G h0 1).exists
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, hloc_card]
  rw [heqF, ← hT]
  exact hprod1 T

lemma meromorphicOrderAt_one_ne_top_of_summable {K : Type*} [Field K] [NumberField K]
    (hloc_card : ∀ v : HeightOneSpectrum (𝓞 K),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm)
    (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 3))
    (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  let fL : ℕ → ℂ := (Int.cast : ℤ → ℂ) ∘ E.LFunction
  have hLS : LSeriesSummable fL 3 := by
    rw [LSeriesSummable, ← summable_norm_iff]
    refine hsum.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, fL, Complex.norm_intCast]
  have habsc : LSeries.abscissaOfAbsConv fL ≤ 3 :=
    LSeriesSummable.abscissaOfAbsConv_le hLS
  have habsc_lt : LSeries.abscissaOfAbsConv fL < ⊤ :=
    lt_of_le_of_lt habsc (EReal.coe_lt_top 3)
  have hfL1 : fL 1 = 1 := by
    change ((E.LFunction 1 : ℤ) : ℂ) = 1
    rw [lFunction_apply_one hloc_card E, Int.cast_one]
  have htend : Tendsto (fun x : ℝ ↦ LSeries fL x) atTop (𝓝 (1 : ℂ)) := by
    rw [← hfL1]
    exact LSeries.tendsto_atTop habsc_lt
  obtain ⟨x₀, hx₀_ne, hx₀_gt⟩ :=
    ((htend.eventually_ne one_ne_zero).and (Ioi_mem_atTop (3 : ℝ))).exists
  have hx₀_re : (3 : EReal) < ((x₀ : ℂ).re : EReal) := by
    rw [Complex.ofReal_re]
    exact EReal.coe_lt_coe_iff.mpr hx₀_gt
  have hAn_LS : AnalyticAt ℂ (LSeries fL) (x₀ : ℂ) :=
    LSeries_analyticOnNhd fL (x₀ : ℂ) (lt_of_le_of_lt habsc hx₀_re)
  have hx₀_mem : (x₀ : ℂ) ∈ {z : ℂ | 3 / 2 < z.re} := by
    rw [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hcongr_nhds : L =ᶠ[𝓝 (x₀ : ℂ)] LSeries fL := by
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds hx₀_mem] with s hs
    exact hL.2 s hs
  have hcont : ContinuousAt L (x₀ : ℂ) :=
    (hAn_LS.congr hcongr_nhds.symm).continuousAt
  have hLx₀_ne : L (x₀ : ℂ) ≠ 0 := by
    rw [hL.2 (x₀ : ℂ) hx₀_mem]
    exact hx₀_ne
  have hx₀_ord : meromorphicOrderAt L (x₀ : ℂ) ≠ ⊤ := by
    intro htop
    have hz0 : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), L z = 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hzne : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), L z ≠ 0 :=
      (hcont.eventually_ne hLx₀_ne).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz_eq, hz_ne⟩ := (hz0.and hzne).exists
    exact hz_ne hz_eq
  exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨(x₀ : ℂ), hx₀_ord⟩) 1

end NonvanishingAndResidue

section ShaVariableChangeAndPrimitiveModel
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine CategoryTheory ContinuousCohomology TopRep

lemma shaRestrictionNaturality_aux.{u} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n) =
      CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n)
        (ContinuousCohomology.map (X := res (φ : H →* G) X) (Y := res (φ : H →* G) Y)
          (ContinuousMonoidHom.id H) ((resFunctor (φ : H →* G)).map f) n) := by
  have h₁ := ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := res φ.toMonoidHom Y)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := X) (Y := res φ.toMonoidHom X)
    (Z := res φ.toMonoidHom Y) φ (ContinuousMonoidHom.id H) (𝟙 _)
      ((resFunctor φ.toMonoidHom).map f) n
  exact h₁.symm.trans h₂

lemma shaCoefficientComp_aux.{u} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X Y Z : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) n :=
  (ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := Z)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n).symm

lemma shaMapsLocalZero_aux.{u} {K : Type u} [Field K] {V : Type u}
    (k : V → Type u) [∀ v, Field (k v)] [∀ v, Algebra K (k v)]
    {A B : TopRep ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B)
    {n : ℕ} {x : continuousCohomology n A} (hx : x ∈ ContinuousCohomology.tateShafarevich k A n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) f n).hom x ∈
      ContinuousCohomology.tateShafarevich k B n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (k v))
  have h := congrArg (fun g => TopModuleCat.Hom.hom g x) (shaRestrictionNaturality_aux φ f n)
  let L := (ContinuousCohomology.map (X := res φ.toMonoidHom A) (Y := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id _) ((resFunctor φ.toMonoidHom).map f) n).hom
  exact h.trans ((congrArg L (hx v)).trans L.map_zero)

lemma shaEquivNonempty_aux.{u} {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K} (e : E.galoisRepresentation ≅ F.galoisRepresentation) :
    Nonempty (E.tateShafarevich ≃+ F.tateShafarevich) := by
  let shaMap {E F : WeierstrassCurve.Affine K}
      (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
      E.tateShafarevich →+ F.tateShafarevich :=
    ((ContinuousCohomology.map (X := E.galoisRepresentation) (Y := F.galoisRepresentation)
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom.toAddMonoidHom.comp
        E.tateShafarevich.subtype).codRestrict _ fun x =>
      ⟨shaMapsLocalZero_aux (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val) (fun v : NumberField.InfinitePlace K ↦ v.Completion) f x.property.1,
       shaMapsLocalZero_aux (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val)
         (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦
           v.adicCompletion K) f x.property.2⟩
  refine ⟨{
    __ := shaMap (E := E) (F := F) e.hom
    invFun := shaMap (E := F) (F := E) e.inv
    left_inv x := by
      apply Subtype.ext
      let R := E.galoisRepresentation
      have eq := (shaCoefficientComp_aux e.hom e.inv 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.hom_inv_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq
    right_inv x := by
      apply Subtype.ext
      let R := F.galoisRepresentation
      have eq := (shaCoefficientComp_aux e.inv e.hom 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.inv_hom_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq }⟩

lemma galois_iso_of_galoisRep_equiv
    (D : VariableChange ℚ) (E : WeierstrassCurve ℚ)
    (e : (D • E).toAffine.galoisRepresentation.V ≃+ E.toAffine.galoisRepresentation.V)
    (he : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : (D • E).toAffine.galoisRepresentation.V),
      e ((D • E).toAffine.galoisRepresentation.ρ σ P) =
        E.toAffine.galoisRepresentation.ρ σ (e P)) :
    Nonempty ((D • E).toAffine.galoisRepresentation ≅ E.toAffine.galoisRepresentation) := by
  let A := (D • E).toAffine.galoisRepresentation
  let B := E.toAffine.galoisRepresentation
  have he_symm (σ : Field.absoluteGaloisGroup ℚ) (Q : B) :
      e.symm (B.ρ σ Q) = A.ρ σ (e.symm Q) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f : A ⟶ B := ConcreteCategory.ofHom
    (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := A) (Y := B)
    { toContinuousLinearMap := ⟨e.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => ContinuousLinearMap.ext (he σ) }
  let g : B ⟶ A := ConcreteCategory.ofHom
    (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := B) (Y := A)
    { toContinuousLinearMap := ⟨e.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => ContinuousLinearMap.ext (he_symm σ) }
  exact ⟨{ hom := f
           inv := g
           hom_inv_id := by ext x; exact e.symm_apply_apply x
           inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma card_quotient_nsmul_equiv_aux {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) k).range) =
      Nat.card (B ⧸ (nsmulAddMonoidHom (α := B) k).range) := by
  change (nsmulAddMonoidHom (α := A) k).range.index = (nsmulAddMonoidHom (α := B) k).range.index
  simpa only [AddEquiv.map_range_nsmulAddMonoidHom] using
    (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := A) k).range e).symm

lemma card_killed_nsmul_equiv_aux {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) :
    Nat.card {x : A // k • x = 0} = Nat.card {y : B // k • y = 0} := by
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro x
  change k • x = 0 ↔ k • e x = 0
  rw [← map_nsmul, ← e.map_zero]
  exact e.injective.eq_iff.symm

lemma weighted_integral_pair_aux (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A B : ℤ) (u : ℚˣ), a = (u : ℚ) ^ 4 * A ∧ b = (u : ℚ) ^ 6 * B ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B) := by
  classical
  let P (n : ℕ) := ∃ (A B : ℤ) (u : ℚˣ), A.natAbs + B.natAbs = n ∧
    a = (u : ℚ) ^ 4 * A ∧ b = (u : ℚ) ^ 6 * B
  have hda : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hdb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  let A := a.num * (a.den : ℤ) ^ 3 * (b.den : ℤ) ^ 4
  let B := b.num * (b.den : ℤ) ^ 5 * (a.den : ℤ) ^ 6
  let v := (Units.mk0 ((a.den : ℚ) * b.den) (mul_ne_zero hda hdb))⁻¹
  have hP : ∃ n, P n := by
    refine ⟨_, A, B, v, rfl, ?_, ?_⟩
    · calc a = (a.num : ℚ) / a.den := a.num_div_den.symm
           _ = _ := by dsimp [v, A]; push_cast; field_simp; simp only [Units.val_mk0]; ring
    · calc b = (b.num : ℚ) / b.den := b.num_div_den.symm
           _ = _ := by dsimp [v, B]; push_cast; field_simp; simp only [Units.val_mk0]; ring
  obtain ⟨A₀, B₀, u, hs, ha, hb⟩ := Nat.find_spec hP
  refine ⟨A₀, B₀, u, ha, hb, ?_⟩
  rintro m hm ⟨⟨A', hA⟩, ⟨B', hB⟩⟩
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let w := u * Units.mk0 (m : ℚ) hm0
  have hP' : P (A'.natAbs + B'.natAbs) := by
    refine ⟨A', B', w, rfl, ?_, ?_⟩
    · simp [ha, hA, w, mul_pow, mul_assoc]
    · simp [hb, hB, w, mul_pow, mul_assoc]
  have hmin := Nat.find_min' hP hP'
  rw [← hs, hA, hB, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast] at hmin
  have hpos : 0 < A'.natAbs + B'.natAbs := by
    by_contra! H
    have hA' : A' = 0 := Int.natAbs_eq_zero.1 (by omega)
    have hB' : B' = 0 := Int.natAbs_eq_zero.1 (by omega)
    simp [hA, hB, hA', hB'] at ha hb
    exact hab.elim (fun H => H ha) (fun H => H hb)
  have hm4 : 1 < m ^ 4 := one_lt_pow₀ (show 1 < m by omega) (by decide)
  have HA := Nat.mul_le_mul_right A'.natAbs hm4
  have hm6 : 1 < m ^ 6 := one_lt_pow₀ (show 1 < m by omega) (by decide)
  have HB := Nat.mul_le_mul_right B'.natAbs hm6
  omega

lemma reduced_integral_short_model_aux (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (v : WeierstrassCurve.VariableChange ℚ),
      W = (v • WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine ∧
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B) := by
  obtain ⟨t, ht⟩ := W.exists_variableChange_isShortNF
  let V : WeierstrassCurve ℚ := t • (W : WeierstrassCurve ℚ)
  have : V.IsShortNF := ht
  have hv : V = WeierstrassCurve.mk 0 0 0 V.a₄ V.a₆ :=
    WeierstrassCurve.ext V.a₁_of_isShortNF V.a₂_of_isShortNF V.a₃_of_isShortNF rfl rfl
  have hdisc : V.Δ ≠ 0 := V.isUnit_Δ.ne_zero
  rw [V.Δ_of_isShortNF] at hdisc
  have hpair : V.a₄ ≠ 0 ∨ V.a₆ ≠ 0 := by
    by_contra! H
    simp [H.1, H.2] at hdisc
  obtain ⟨A, B, u, hA, hB, hr⟩ := weighted_integral_pair_aux V.a₄ V.a₆ hpair
  let s : WeierstrassCurve.VariableChange ℚ := ⟨u⁻¹, 0, 0, 0⟩
  have hs : V = s • WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ) := by
    calc V = WeierstrassCurve.mk 0 0 0 V.a₄ V.a₆ := hv
         _ = s • WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ) := by
           ext <;> simp [s, WeierstrassCurve.variableChange_def, hA, hB]
  refine ⟨A, B, t⁻¹ * s, ?_, ?_, hr⟩
  · rw [mul_smul, ← hs]
    change W = (t⁻¹ • (t • (W : WeierstrassCurve ℚ))).toAffine
    rw [inv_smul_smul]
  · intro hz
    have hz' : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hz
    apply hdisc
    rw [hA, hB]
    linear_combination -16 * (u : ℚ) ^ 12 * hz'

end ShaVariableChangeAndPrimitiveModel

section ExplicitDyadicCorank
open Filter Asymptotics
open scoped Topology Classical

lemma divisible_two_torsion_growth {B : Type*} [AddCommGroup B]
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    let T_div := {x : B // (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : B, (2 ^ m : ℕ) • y = x}
    let t₂ : ℕ := Nat.log 2 (Nat.card T_div)
    Nat.card T_div = 2 ^ t₂ ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Nat.card {x : B // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} =
          2 ^ t₂ * Nat.card {x : B // (2 ^ n : ℕ) • x = 0} := by
  intro T_div t₂
  let S_div : AddSubgroup B :=
    { carrier := {x : B | (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : B, (2 ^ m : ℕ) • y = x}
      zero_mem' := ⟨smul_zero 2, fun m ↦ ⟨0, smul_zero (2 ^ m)⟩⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by rw [smul_add, ha.1, hb.1, add_zero],
         fun m ↦ by
           obtain ⟨ya, hya⟩ := ha.2 m
           obtain ⟨yb, hyb⟩ := hb.2 m
           exact ⟨ya + yb, by rw [smul_add, hya, hyb]⟩⟩
      neg_mem' := fun {a} ha ↦
        ⟨by rw [smul_neg, ha.1, neg_zero],
         fun m ↦ by
           obtain ⟨ya, hya⟩ := ha.2 m
           exact ⟨-ya, by rw [smul_neg, hya]⟩⟩ }
  have hS_fin : Finite S_div :=
    Finite.of_injective
      (fun x : S_div ↦ (⟨x.1, x.2.1⟩ : {b : B // (2 : ℕ) • b = 0}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {b : B // (2 : ℕ) • b = 0} ↦ (y : B)) h))
  obtain ⟨d, hd_S⟩ := OMA.BSDLayerArithmetic.card_eq_two_pow_of_two_nsmul
    (V := S_div) (fun v ↦ Subtype.ext v.2.1)
  have hcard_eq : Nat.card T_div = Nat.card S_div := rfl
  have hd_T : Nat.card T_div = 2 ^ d := hcard_eq.trans hd_S
  have ht₂_eq : t₂ = d := by
    dsimp only [t₂]
    rw [hd_T]
    exact Nat.log_pow (by decide : 1 < 2) d
  rw [ht₂_eq]
  refine ⟨hd_T, ?_⟩
  let K : ℕ → AddSubgroup B := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).ker
  let f : ∀ n : ℕ, K (n + 1) →+ B :=
    fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).comp (K (n + 1)).subtype
  have hstep : ∀ n : ℕ, K n ≤ K (n + 1) := by
    intro n x hx
    change (2 ^ n : ℕ) • x = 0 at hx
    change (2 ^ (n + 1) : ℕ) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo : ∀ (n : ℕ) (x : (f n).range), (2 : ℕ) • (x : B) = 0 := by
    intro n x
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    change (2 : ℕ) • ((2 ^ n : ℕ) • (y : B)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.2
  have hfin : ∀ n : ℕ, Finite (f n).range := fun n ↦
    Finite.of_injective
      (fun x : (f n).range ↦ (⟨x.1, htwo n x⟩ : {b : B // (2 : ℕ) • b = 0}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {b : B // (2 : ℕ) • b = 0} ↦ (y : B)) h))
  have hdown : ∀ n : ℕ, (f (n + 1)).range ≤ (f n).range := by
    rintro n x ⟨y, rfl⟩
    refine ⟨⟨(2 : ℕ) • (y : B), ?_⟩, ?_⟩
    · change (2 ^ (n + 1) : ℕ) • ((2 : ℕ) • (y : B)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.2
    · change (2 ^ n : ℕ) • ((2 : ℕ) • (y : B)) = (2 ^ (n + 1) : ℕ) • (y : B)
      rw [← mul_smul, ← pow_succ]
  have hdown_le : ∀ {m n : ℕ}, m ≤ n → (f n).range ≤ (f m).range := by
    intro m n hmn
    exact antitone_nat_of_succ_le (f := fun k ↦ (f k).range) hdown hmn
  let sz : ℕ → ℕ := fun n ↦ Nat.card (f n).range
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦
    @Nat.card_le_card_of_injective _ _ (hfin n)
      (Set.inclusion (hdown n)) (Set.inclusion_injective (hdown n))
  have hrec : ∀ n : ℕ, Nat.card (K (n + 1)) = sz n * Nat.card (K n) := by
    intro n
    have hk : (f n).ker = (K n).addSubgroupOf (K (n + 1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos : ∀ n : ℕ, Nat.card (K n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (K 0) := ⟨fun x y ↦ by
        have hx : (2 ^ 0 : ℕ) • (x : B) = 0 := x.2
        have hy : (2 ^ 0 : ℕ) • (y : B) = 0 := y.2
        apply Subtype.ext
        simpa using hx.trans hy.symm⟩
      simp
    | succ n ih =>
      let : Finite (f n).range := hfin n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  have hsz_eq : ∀ m : ℕ, N ≤ m → sz m = sz N := fun m hm ↦
    le_antisymm (hanti hm) (hN ▸ Nat.sInf_le (Set.mem_range_self m))
  have hrange_eq : (f N).range = S_div := by
    apply le_antisymm
    · intro x hxN
      refine ⟨htwo N ⟨x, hxN⟩, fun m ↦ ?_⟩
      by_cases hmN : m ≤ N
      · obtain ⟨y, rfl⟩ := hxN
        refine ⟨(2 ^ (N - m) : ℕ) • (y : B), ?_⟩
        change (2 ^ m : ℕ) • ((2 ^ (N - m) : ℕ) • (y : B)) = (2 ^ N : ℕ) • (y : B)
        rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hmN]
      · have hNm : N ≤ m := Nat.le_of_not_ge hmN
        have hsub : (f m).range ≤ (f N).range := hdown_le hNm
        let : Fintype (f m).range := @Fintype.ofFinite _ (hfin m)
        let : Fintype (f N).range := @Fintype.ofFinite _ (hfin N)
        have hfc : Fintype.card (f m).range = Fintype.card (f N).range := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          exact hsz_eq m hNm
        have hbij : Function.Bijective (Set.inclusion hsub) :=
          (Fintype.bijective_iff_injective_and_card (Set.inclusion hsub)).mpr
            ⟨Set.inclusion_injective hsub, hfc⟩
        obtain ⟨⟨z, hz⟩, hzx⟩ := hbij.2 ⟨x, hxN⟩
        have hz_eq : z = x := congrArg Subtype.val hzx
        subst hz_eq
        obtain ⟨y, hy⟩ := hz
        exact ⟨y.1, hy⟩
    · intro x hxS
      obtain ⟨y, hy⟩ := hxS.2 N
      have hyK : y ∈ K (N + 1) := by
        change (2 ^ (N + 1) : ℕ) • y = 0
        rw [pow_succ', mul_smul, hy, hxS.1]
      exact ⟨⟨y, hyK⟩, hy⟩
  have hszN : sz N = 2 ^ d := by
    change Nat.card (f N).range = 2 ^ d
    rw [hrange_eq, hd_S]
  refine ⟨N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  change Nat.card (K (n + 1)) = 2 ^ d * Nat.card (K n)
  rw [hrec n, hsz_eq n hn, hszN]

lemma summable_at_dyadic_scale_iff_aux {X : ℕ → ℕ} {q : ℕ} {c : ℝ}
    (hc : 0 < c) (hX : Tendsto (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ q) ^ n) atTop (𝓝 c))
    (b : ℕ) : Summable (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ b) ^ n) ↔ q < b := by
  let r : ℝ := (2 : ℝ) ^ q / 2 ^ b
  have hr : 0 < r := by dsimp [r]; positivity
  have hratio : Tendsto (fun n : ℕ => ((X n : ℝ) / ((2 : ℝ) ^ b) ^ n) / r ^ n) atTop (𝓝 c) := by
    convert hX using 1
    funext n
    dsimp [r]
    rw [div_pow]
    field_simp
  have htheta : (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ b) ^ n) =Θ[atTop] (fun n : ℕ => r ^ n) :=
    (isTheta_of_div_tendsto_nhds_ne_zero hratio hc.ne').symm
  rw [htheta.summable_iff_nat, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hr.le]
  dsimp [r]
  rw [div_lt_one (by positivity), pow_lt_pow_iff_right₀ (by norm_num)]

lemma explicit_dyadic_descent_non_summable_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    let q : ℕ := Module.finrank ℤ A +
      Nat.log 2 (Nat.card {x : B // (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : B, (2 ^ m : ℕ) • y = x})
    let X : ℕ → ℕ := fun n ↦
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
        Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∀ k : ℕ, ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ) ^ k) ^ n) ↔ k ≤ q := by
  intro q X
  have hA_ne : ∀ n : ℕ, Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) ≠ 0 := by
    intro n
    change (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index ≠ 0
    rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.index_range_nsmul_eq (A := A) (2 ^ n)]
    exact mul_ne_zero
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.relIndex_torsion_bound _).1
      (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))
  obtain ⟨N₁, hA_step⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.card_quotient_range_nsmul_pow_succ (A := A)
  obtain ⟨_, N₂, hB_step⟩ := divisible_two_torsion_growth hB
  obtain ⟨c, hc, hlim⟩ :=
    OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence (B := (2 : ℝ) ^ q) (by positivity)
      (X := fun n : ℕ ↦ (X n : ℝ)) ⟨max N₁ N₂, fun n hn ↦ by
        have h₁ := hA_step n ((le_max_left _ _).trans hn)
        obtain ⟨hB_ne, h₂⟩ := hB_step n ((le_max_right _ _).trans hn)
        refine ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero (hA_ne n) hB_ne)), ?_⟩
        have hrec : X (n + 1) = 2 ^ q * X n := by
          dsimp only [X, q]
          rw [h₁, h₂, pow_add]
          ring
        exact_mod_cast hrec⟩
  intro k
  rw [summable_at_dyadic_scale_iff_aux hc hlim k, not_lt]

lemma exists_nat_analyticOrderAt_and_jet_iff {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hord_ne_top : meromorphicOrderAt L 1 ≠ ⊤) :
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      ∀ k : ℕ, (∀ j < k, iteratedDeriv j L 1 = 0) ↔ k ≤ a := by
  have han : AnalyticAt ℂ L 1 := hL.1 1
  have han_ne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    apply hord_ne_top
    rw [han.meromorphicOrderAt_eq, htop]
    rfl
  let a : ℕ := (analyticOrderAt L 1).toNat
  have ha_eq : analyticOrderAt L 1 = (a : ℕ∞) := (ENat.natCast_toNat han_ne_top).symm
  refine ⟨a, ha_eq, fun k ↦ ?_⟩
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han, ha_eq, Nat.cast_le]

lemma scale_le_corank_of_parity_converse_and_high_order {a q k : ℕ}
    (hparity : a % 2 = q % 2)
    (hconverse : q ≤ 1 → a = q)
    (hhigh : 2 ≤ q → 4 ≤ a → a ≤ q)
    (hk : k ≤ a) : k ≤ q := by
  by_cases hq1 : q ≤ 1
  · have := hconverse hq1; omega
  · have hq2 : 2 ≤ q := by omega
    by_cases ha4 : 4 ≤ a
    · exact le_trans hk (hhigh hq2 ha4)
    · omega

end ExplicitDyadicCorank

section MainGlue

lemma descent_count_variableChange_eq {E Wc : WeierstrassCurve ℚ} [Wc.IsElliptic]
    (v : WeierstrassCurve.VariableChange ℚ) (hEv : E = v • Wc) (n : ℕ) :
    Nat.card (E.toAffine.Point ⧸
        (nsmulAddMonoidHom (2 ^ n) : E.toAffine.Point →+ E.toAffine.Point).range) *
      Nat.card {x : E.toAffine.tateShafarevich // (2 ^ n : ℕ) • x = 0} =
    Nat.card (Wc.toAffine.Point ⧸
        (nsmulAddMonoidHom (2 ^ n) : Wc.toAffine.Point →+ Wc.toAffine.Point).range) *
      Nat.card {x : Wc.toAffine.tateShafarevich // (2 ^ n : ℕ) • x = 0} := by
  subst hEv
  obtain ⟨ePt⟩ := points_variableChange_addEquiv v Wc
  obtain ⟨eGal, heGal⟩ := galoisRep_variableChange_addEquiv v Wc
  obtain ⟨iGal⟩ := galois_iso_of_galoisRep_equiv v Wc eGal heGal
  obtain ⟨eSha⟩ := shaEquivNonempty_aux iGal
  rw [card_quotient_nsmul_equiv_aux ePt (2 ^ n), card_killed_nsmul_equiv_aux eSha (2 ^ n)]

end MainGlue

/-- **Hypothesis H1 (Mordell--Weil & First-Layer `Sha[2]` Finiteness on Primitive Short Models)**:
For every primitive short integral elliptic curve `W : y^2 = x^3 + A x + B` (`A, B : ℤ`, no `m ≥ 2`
with `m^4 ∣ A` and `m^6 ∣ B`), `W(ℚ)` is a finitely generated `ℤ`-module and `Sha(W/ℚ)[2]` is finite. -/
def H1 : Prop :=
  ∀ (A B : ℤ),
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      Module.Finite ℤ W.Point ∧ Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

/-- **Hypothesis H2 (`2`-Parity Theorem: Analytic Order vs. `2`-Primary Selmer Corank)**:
For every primitive short integral elliptic curve `W : y^2 = x^3 + A x + B` over `ℚ` and analytic
continuation `L` of `W.LSeries` with `analyticOrderAt L 1 = (a : ℕ∞)`, `a` has the same parity as
`q = rk W(ℚ) + log_2 #{x ∈ Sha(W/ℚ)[2] | ∀ m, x ∈ 2^m Sha(W/ℚ)}`. -/
def H2 : Prop :=
  ∀ (A B : ℤ),
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation W L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
        let q : ℕ := Module.finrank ℤ W.Point +
          Nat.log 2 (Nat.card {x : W.tateShafarevich //
            (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : W.tateShafarevich, (2 ^ m : ℕ) • y = x})
        a % 2 = q % 2

/-- **Hypothesis H3 (Low-Corank `2`-Converse Theorem)**:
For every primitive short integral elliptic curve `W : y^2 = x^3 + A x + B` over `ℚ` and analytic
continuation `L` of `W.LSeries` with `analyticOrderAt L 1 = (a : ℕ∞)`, if the `2`-primary Selmer
corank `q = rk W(ℚ) + log_2 #{x ∈ Sha(W/ℚ)[2] | ∀ m, x ∈ 2^m Sha(W/ℚ)}` satisfies `q ≤ 1`,
then `a = q`. -/
def H3 : Prop :=
  ∀ (A B : ℤ),
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation W L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
        let q : ℕ := Module.finrank ℤ W.Point +
          Nat.log 2 (Nat.card {x : W.tateShafarevich //
            (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : W.tateShafarevich, (2 ^ m : ℕ) • y = x})
        q ≤ 1 → a = q

/-- **Hypothesis H4 (Higher-Order BSD `2`-Selmer Corank Lower Bound)**:
For every primitive short integral elliptic curve `W : y^2 = x^3 + A x + B` over `ℚ` and analytic
continuation `L` of `W.LSeries` with `analyticOrderAt L 1 = (a : ℕ∞)`, if `2 ≤ q` and `4 ≤ a`,
then `a ≤ q`. -/
def H4 : Prop :=
  ∀ (A B : ℤ),
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation W L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
        let q : ℕ := Module.finrank ℤ W.Point +
          Nat.log 2 (Nat.card {x : W.tateShafarevich //
            (2 : ℕ) • x = 0 ∧ ∀ m : ℕ, ∃ y : W.tateShafarevich, (2 ^ m : ℕ) • y = x})
        2 ≤ q → 4 ≤ a → a ≤ q

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H2 := by
  intro h1 h2 h3 h4 E hE L hL X_E k hvan
  obtain ⟨A, B, v, hEv, _, hprim⟩ := reduced_integral_short_model_aux E
  let Wc : WeierstrassCurve ℚ := WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)
  let W : WeierstrassCurve.Affine ℚ := Wc.toAffine
  have hEv_curve : (E : WeierstrassCurve ℚ) = v • Wc := hEv
  have hWc_back : v⁻¹ • (E : WeierstrassCurve ℚ) = Wc := by
    rw [hEv_curve, inv_smul_smul]
  have hWc_ell : Wc.IsElliptic := by
    rw [← hWc_back]
    exact inferInstanceAs (v⁻¹ • (E : WeierstrassCurve ℚ)).IsElliptic
  have : Wc.IsElliptic := hWc_ell
  have : W.IsElliptic := hWc_ell
  have hLF : (E : WeierstrassCurve ℚ).LFunction = Wc.LFunction := by
    rw [hEv_curve]
    exact LFunction_variableChange Wc v
  have hLW : HasseWeil.HasAnalyticContinuation W L :=
    ⟨hL.1, fun s hs ↦ by
      rw [hL.2 s hs]
      simp only [WeierstrassCurve.LSeries]
      change LSeries ((Int.cast : ℤ → ℂ) ∘ (E : WeierstrassCurve ℚ).LFunction) s =
        LSeries ((Int.cast : ℤ → ℂ) ∘ Wc.LFunction) s
      rw [hLF]⟩
  have hord_ne_top : meromorphicOrderAt L 1 ≠ ⊤ :=
    meromorphicOrderAt_one_ne_top_of_summable local_card_eq_norm Wc
      (lFunction_summable_three ℚ Wc) hLW.hasMeromorphicContinuation
  obtain ⟨a, ha_ord, hjet_iff⟩ := exists_nat_analyticOrderAt_and_jet_iff hLW hord_ne_top
  have hka : k ≤ a := (hjet_iff k).mp hvan
  obtain ⟨hMW_W, hSha2_W⟩ := h1 A B hprim
  have : Module.Finite ℤ W.Point := hMW_W
  have hparity := h2 A B hprim L hLW a ha_ord
  have hconverse := h3 A B hprim L hLW a ha_ord
  have hhigh := h4 A B hprim L hLW a ha_ord
  have hkq := scale_le_corank_of_parity_converse_and_high_order hparity hconverse hhigh hka
  have hnon_W := (explicit_dyadic_descent_non_summable_iff (A := W.Point) hSha2_W k).mpr hkq
  have hX_eq : ∀ n : ℕ, X_E n =
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0} := fun n ↦
    descent_count_variableChange_eq (E := (E : WeierstrassCurve ℚ)) (Wc := Wc) v hEv_curve n
  intro hsum_E
  apply hnon_W
  refine hsum_E.congr fun n ↦ ?_
  rw [hX_eq n]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R2
