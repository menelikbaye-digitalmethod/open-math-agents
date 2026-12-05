import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4

/-!
# Reduction of Exceptional 3--5 Residual Modularity via `15a1` Fiber Elimination, Decoupled Level-3/Level-5 Moduli, and Canonical Squarefree Short Twists

This file reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4` (Conrad--Diamond--Taylor
1999, Lemma 7.2.3: modularity of elliptic curves over `ℚ` that are not good at `3` and have a
Galois-stable order-`5` subgroup) to four orthogonal, cleaner hypotheses:

1. **`H1` (`15a1` Rational Abscissas — pure elementary Diophantine statement)**:
   Every rational solution `(X, Y)` to `Y^2 + X Y + Y = X^3 + X^2 - 10 X - 10` (`X_0(15)`) has
   `X ∈ {-2, 3, -1, 8, -13/4}` (zero elliptic-curve, Galois, or modular-form API; proved via
   2-descent in `anthropics/fermats-last-theorem`, `S_ModularCurve_FifteenA1_coords_of_equation`).
2. **`H2` (Decoupled Level-3 Moduli / `Ψ_3` Factorization on Short Integral Models `A, B : ℤ`)**:
   On `W = ⟨0, 0, 0, A, B⟩`: a Galois-stable order-`3` subgroup yields the `X_0(3)` Hauptmodul
   `(u + 27)(u + 3)^3 / u = W.j`, while irreducibility at `3` with commuting `G_{ℚ(√-3)}`-action
   on `W[3]` yields the rational quadratic factorization `Ψ_3(T) = 3(T^2 + p T + q)(T^2 - p T + r)`
   (`q + r - p^2 = 2A`, `p(r - q) = 4B`, `3qr = -A^2`).
3. **`H3` (Decoupled Level-5 Moduli on Short Integral Models `A, B : ℤ`)**:
   On `W = ⟨0, 0, 0, A, B⟩`: a Galois-stable order-`5` subgroup yields the `X_0(5)` Hauptmodul
   `(v^2 + 10 v + 5)^3 / v = W.j`.
4. **`H4` (Canonical Squarefree Quadratic Twists of the 6 Minimal Short Integral Base Curves)**:
   Weight-`2` `Γ_0(N)` cusp-form modularity for `y^2 = x^3 + m^2 A_1 x + m^3 B_1` with `m : ℤ`
   nonzero and `Squarefree m`, over the six minimal short models of `50a1..50a4` and `338d1..338d2`.

All fiber intersections (`X_0(3) ×_{X(1)} X_0(5) = X_0(15)` giving `-349938025/8, -121945/32,
-25/2, 46969655/32768`, adapted from `anthropics/fermats-last-theorem`, Apache-2.0; and
`X_split(3) ×_{X(1)} X_0(5) = X_0(45)/w_9` giving `-1680914269/32768, 1331/8`, building on
Daniels Prop. 6.6 and notes by @brennanmceachran #696907, @MechaNuggan #633563, and @coulterj
#739842/#742914), `G_ℚ`-equivariant `VariableChange` transport on `E.galoisRepresentation.V`,
`LFunction_variableChange` across all primes (including `2` and `3`), and squarefree twist
normalization are proved unconditionally in-file.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3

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

lemma hasStableSubgroup_iff_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    {G : Type*} (ρ₁ : G → V₁ →+ V₁) (ρ₂ : G → V₂ →+ V₂)
    (e : V₁ ≃+ V₂) (he : ∀ σ x, e (ρ₁ σ x) = ρ₂ σ (e x)) (p : ℕ) :
    (∃ H : AddSubgroup V₁, Nat.card H = p ∧ ∀ σ, ∀ x ∈ H, ρ₁ σ x ∈ H) ↔
      (∃ H : AddSubgroup V₂, Nat.card H = p ∧ ∀ σ, ∀ x ∈ H, ρ₂ σ x ∈ H) := by
  constructor
  · rintro ⟨H, hcard, hstab⟩
    refine ⟨H.map e.toAddMonoidHom, ?_, ?_⟩
    · have heq : H ≃ (H.map e.toAddMonoidHom) :=
        e.toEquiv.subtypeEquiv fun x ↦
          ⟨fun hx ↦ ⟨x, hx, rfl⟩, by rintro ⟨y, hy, hyx⟩; rwa [← e.injective hyx]⟩
      rwa [← Nat.card_congr heq]
    · rintro σ _ ⟨x, hx, rfl⟩
      exact ⟨ρ₁ σ x, hstab σ x hx, he σ x⟩
  · rintro ⟨H, hcard, hstab⟩
    refine ⟨H.map e.symm.toAddMonoidHom, ?_, ?_⟩
    · have heq : H ≃ (H.map e.symm.toAddMonoidHom) :=
        e.symm.toEquiv.subtypeEquiv fun x ↦
          ⟨fun hx ↦ ⟨x, hx, rfl⟩, by rintro ⟨y, hy, hyx⟩; rwa [← e.symm.injective hyx]⟩
      rwa [← Nat.card_congr heq]
    · rintro σ _ ⟨x, hx, rfl⟩
      have he' : e.symm (ρ₂ σ x) = ρ₁ σ (e.symm x) :=
        e.injective (by simp [he])
      exact ⟨ρ₂ σ x, hstab σ x hx, he'⟩

lemma noncommutingAtThree_iff_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    (ρ₁ : Field.absoluteGaloisGroup ℚ → V₁ →+ V₁)
    (ρ₂ : Field.absoluteGaloisGroup ℚ → V₂ →+ V₂)
    (e : V₁ ≃+ V₂) (he : ∀ σ x, e (ρ₁ σ x) = ρ₂ σ (e x)) :
    (∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
      ∃ x : V₁, 3 • x = 0 ∧ ρ₁ σ (ρ₁ τ x) ≠ ρ₁ τ (ρ₁ σ x)) ↔
    (∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
      ∃ y : V₂, 3 • y = 0 ∧ ρ₂ σ (ρ₂ τ y) ≠ ρ₂ τ (ρ₂ σ y)) := by
  constructor
  · rintro ⟨σ, τ, hw, x, hx3, hne⟩
    refine ⟨σ, τ, hw, e x, by rw [← map_nsmul, hx3, map_zero], ?_⟩
    intro heq
    apply hne
    apply e.injective
    rwa [he, he, he, he]
  · rintro ⟨σ, τ, hw, y, hy3, hne⟩
    refine ⟨σ, τ, hw, e.symm y, by rw [← map_nsmul, hy3, map_zero], ?_⟩
    intro heq
    apply hne
    have h1 := congrArg e heq
    simpa [he] using h1

end GaloisEquivariantVariableChange

section ModularCurveFibers

/-
Both level-15 exceptional modular curve fibers (`X_0(3) ×_{X(1)} X_0(5) = X_0(15)` and
`X_split(3) ×_{X(1)} X_0(5) = X_0(45)/w_9`) reduce in pure rational polynomial algebra to the
5 rational abscissas `{-2, 3, -1, 8, -13/4}` of `15a1 : Y^2 + X Y + Y = X^3 + X^2 - 10 X - 10`.
The `X_0(15)` resultant elimination is adapted from `anthropics/fermats-last-theorem`
(`P2M/Sol/S_ModularCurve_fifteenIsogenyJ_of_hauptmodul_memberships.lean` and
`S_ModularCurve_psiFifteen_birational_identity.lean`, Apache-2.0); the `X_0(45)/w_9` fiber
computation builds on Harris Daniels, Prop. 6.6 and @coulterj's notes #739842 and #742914.
-/

lemma not_seven_dvd_num_den (q : ℚ) (ha : ((q.num : ℤ) : ZMod 7) = 0)
    (hb : (((q.den : ℕ) : ℤ) : ZMod 7) = 0) : False := by
  have ha' : (7 : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ha
  have hb' : (7 : ℤ) ∣ (q.den : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hb
  have ha'' : (7 : ℕ) ∣ q.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ha'
  have hb'' : (7 : ℕ) ∣ q.den := by exact_mod_cast hb'
  have hg : (7 : ℕ) ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ha'' hb''
  rw [Nat.Coprime.gcd_eq_one q.reduced] at hg
  exact absurd (Nat.dvd_one.mp hg) (by norm_num)

lemma mul_den_eq_num_aux (q : ℚ) : q * ((q.den : ℕ) : ℚ) = (q.num : ℚ) :=
  (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm

lemma sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have hnum := mul_den_eq_num_aux q
  have hQ : (q.num : ℚ) ^ 2 - 5 * ((q.den : ℕ) : ℚ) ^ 2 = 0 := by
    rw [← hnum]
    calc (q * ((q.den : ℕ) : ℚ)) ^ 2 - 5 * ((q.den : ℕ) : ℚ) ^ 2
        = ((q.den : ℕ) : ℚ) ^ 2 * (q ^ 2 - 5) := by ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  have key : q.num ^ 2 - 5 * (q.den : ℤ) ^ 2 = 0 := by exact_mod_cast hQ
  have hdec : ∀ a b : ZMod 7, a ^ 2 - 5 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have key7 : (q.num : ZMod 7) ^ 2 - 5 * ((q.den : ℤ) : ZMod 7) ^ 2 = 0 := by
    have h0 := congrArg (fun z : ℤ ↦ (z : ZMod 7)) key
    push_cast at h0 ⊢
    linear_combination h0
  obtain ⟨ha, hb⟩ := hdec _ _ key7
  exact not_seven_dvd_num_den q ha hb

lemma fiberQuadA_ne_zero (v : ℚ) : v ^ 2 + 4 * v - 1 ≠ 0 := fun h ↦
  sq_ne_five (v + 2) (by linear_combination h)

lemma fiberQuadB_ne_zero (v : ℚ) : v ^ 2 + 10 * v + 5 ≠ 0 := fun h ↦
  sq_ne_five ((v + 5) / 2) (by linear_combination h / 4)

lemma fiberCubic_ne_zero (q : ℚ) : 2 * q ^ 3 + 7 * q ^ 2 + 32 * q + 135 ≠ 0 := by
  intro h
  have hnum := mul_den_eq_num_aux q
  have hQ : 2 * (q.num : ℚ) ^ 3 + 7 * (q.num : ℚ) ^ 2 * ((q.den : ℕ) : ℚ)
      + 32 * (q.num : ℚ) * ((q.den : ℕ) : ℚ) ^ 2 + 135 * ((q.den : ℕ) : ℚ) ^ 3 = 0 := by
    rw [← hnum]
    calc 2 * (q * ((q.den : ℕ) : ℚ)) ^ 3 + 7 * (q * ((q.den : ℕ) : ℚ)) ^ 2 * ((q.den : ℕ) : ℚ)
          + 32 * (q * ((q.den : ℕ) : ℚ)) * ((q.den : ℕ) : ℚ) ^ 2 + 135 * ((q.den : ℕ) : ℚ) ^ 3
        = ((q.den : ℕ) : ℚ) ^ 3 * (2 * q ^ 3 + 7 * q ^ 2 + 32 * q + 135) := by ring
      _ = 0 := by rw [h, mul_zero]
  have key : 2 * q.num ^ 3 + 7 * q.num ^ 2 * (q.den : ℤ) + 32 * q.num * (q.den : ℤ) ^ 2
      + 135 * (q.den : ℤ) ^ 3 = 0 := by exact_mod_cast hQ
  have hdec : ∀ a b : ZMod 7,
      2 * a ^ 3 + 7 * a ^ 2 * b + 32 * a * b ^ 2 + 135 * b ^ 3 = 0 → a = 0 ∧ b = 0 := by
    decide
  have key7 : 2 * (q.num : ZMod 7) ^ 3 + 7 * (q.num : ZMod 7) ^ 2 * ((q.den : ℤ) : ZMod 7)
      + 32 * (q.num : ZMod 7) * ((q.den : ℤ) : ZMod 7) ^ 2
      + 135 * ((q.den : ℤ) : ZMod 7) ^ 3 = 0 := by
    have h0 := congrArg (fun z : ℤ ↦ (z : ZMod 7)) key
    push_cast at h0 ⊢
    linear_combination h0
  obtain ⟨ha, hb⟩ := hdec _ _ key7
  exact not_seven_dvd_num_den q ha hb

lemma fiberSeptic_ne_zero (q : ℚ) :
    107 * q ^ 7 + 3840 * q ^ 6 + 82505 * q ^ 5 + 1249955 * q ^ 4 + 8194730 * q ^ 3
      - 18328530 * q ^ 2 - 319467500 * q - 216421875 ≠ 0 := by
  intro h
  have hnum := mul_den_eq_num_aux q
  have hQ : 107 * (q.num : ℚ) ^ 7 + 3840 * (q.num : ℚ) ^ 6 * ((q.den : ℕ) : ℚ)
      + 82505 * (q.num : ℚ) ^ 5 * ((q.den : ℕ) : ℚ) ^ 2
      + 1249955 * (q.num : ℚ) ^ 4 * ((q.den : ℕ) : ℚ) ^ 3
      + 8194730 * (q.num : ℚ) ^ 3 * ((q.den : ℕ) : ℚ) ^ 4
      - 18328530 * (q.num : ℚ) ^ 2 * ((q.den : ℕ) : ℚ) ^ 5
      - 319467500 * (q.num : ℚ) * ((q.den : ℕ) : ℚ) ^ 6
      - 216421875 * ((q.den : ℕ) : ℚ) ^ 7 = 0 := by
    rw [← hnum]
    calc 107 * (q * ((q.den : ℕ) : ℚ)) ^ 7 + 3840 * (q * ((q.den : ℕ) : ℚ)) ^ 6 * ((q.den : ℕ) : ℚ)
          + 82505 * (q * ((q.den : ℕ) : ℚ)) ^ 5 * ((q.den : ℕ) : ℚ) ^ 2
          + 1249955 * (q * ((q.den : ℕ) : ℚ)) ^ 4 * ((q.den : ℕ) : ℚ) ^ 3
          + 8194730 * (q * ((q.den : ℕ) : ℚ)) ^ 3 * ((q.den : ℕ) : ℚ) ^ 4
          - 18328530 * (q * ((q.den : ℕ) : ℚ)) ^ 2 * ((q.den : ℕ) : ℚ) ^ 5
          - 319467500 * (q * ((q.den : ℕ) : ℚ)) * ((q.den : ℕ) : ℚ) ^ 6
          - 216421875 * ((q.den : ℕ) : ℚ) ^ 7
        = ((q.den : ℕ) : ℚ) ^ 7 * (107 * q ^ 7 + 3840 * q ^ 6 + 82505 * q ^ 5
            + 1249955 * q ^ 4 + 8194730 * q ^ 3 - 18328530 * q ^ 2 - 319467500 * q
            - 216421875) := by ring
      _ = 0 := by rw [h, mul_zero]
  have key : 107 * q.num ^ 7 + 3840 * q.num ^ 6 * (q.den : ℤ)
      + 82505 * q.num ^ 5 * (q.den : ℤ) ^ 2 + 1249955 * q.num ^ 4 * (q.den : ℤ) ^ 3
      + 8194730 * q.num ^ 3 * (q.den : ℤ) ^ 4 - 18328530 * q.num ^ 2 * (q.den : ℤ) ^ 5
      - 319467500 * q.num * (q.den : ℤ) ^ 6 - 216421875 * (q.den : ℤ) ^ 7 = 0 := by
    exact_mod_cast hQ
  have hdec : ∀ a b : ZMod 7,
      107 * a ^ 7 + 3840 * a ^ 6 * b + 82505 * a ^ 5 * b ^ 2 + 1249955 * a ^ 4 * b ^ 3
        + 8194730 * a ^ 3 * b ^ 4 - 18328530 * a ^ 2 * b ^ 5 - 319467500 * a * b ^ 6
        - 216421875 * b ^ 7 = 0 → a = 0 ∧ b = 0 := by
    decide
  have key7 : 107 * (q.num : ZMod 7) ^ 7 + 3840 * (q.num : ZMod 7) ^ 6 * ((q.den : ℤ) : ZMod 7)
      + 82505 * (q.num : ZMod 7) ^ 5 * ((q.den : ℤ) : ZMod 7) ^ 2
      + 1249955 * (q.num : ZMod 7) ^ 4 * ((q.den : ℤ) : ZMod 7) ^ 3
      + 8194730 * (q.num : ZMod 7) ^ 3 * ((q.den : ℤ) : ZMod 7) ^ 4
      - 18328530 * (q.num : ZMod 7) ^ 2 * ((q.den : ℤ) : ZMod 7) ^ 5
      - 319467500 * (q.num : ZMod 7) * ((q.den : ℤ) : ZMod 7) ^ 6
      - 216421875 * ((q.den : ℤ) : ZMod 7) ^ 7 = 0 := by
    have h0 := congrArg (fun z : ℤ ↦ (z : ZMod 7)) key
    push_cast at h0 ⊢
    linear_combination h0
  obtain ⟨ha, hb⟩ := hdec _ _ key7
  exact not_seven_dvd_num_den q ha hb

lemma fiberQuad87_ne_zero (q : ℚ) : 87 * q ^ 2 - 1267 * q - 6350 ≠ 0 := by
  intro h
  have hnum := mul_den_eq_num_aux q
  have hQ : 87 * (q.num : ℚ) ^ 2 - 1267 * (q.num : ℚ) * ((q.den : ℕ) : ℚ)
      - 6350 * ((q.den : ℕ) : ℚ) ^ 2 = 0 := by
    rw [← hnum]
    calc 87 * (q * ((q.den : ℕ) : ℚ)) ^ 2 - 1267 * (q * ((q.den : ℕ) : ℚ)) * ((q.den : ℕ) : ℚ)
          - 6350 * ((q.den : ℕ) : ℚ) ^ 2
        = ((q.den : ℕ) : ℚ) ^ 2 * (87 * q ^ 2 - 1267 * q - 6350) := by ring
      _ = 0 := by rw [h, mul_zero]
  have key : 87 * q.num ^ 2 - 1267 * q.num * (q.den : ℤ) - 6350 * (q.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hQ
  have hdec : ∀ a b : ZMod 7,
      87 * a ^ 2 - 1267 * a * b - 6350 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by
    decide
  have key7 : 87 * (q.num : ZMod 7) ^ 2 - 1267 * (q.num : ZMod 7) * ((q.den : ℤ) : ZMod 7)
      - 6350 * ((q.den : ℤ) : ZMod 7) ^ 2 = 0 := by
    have h0 := congrArg (fun z : ℤ ↦ (z : ZMod 7)) key
    push_cast at h0 ⊢
    linear_combination h0
  obtain ⟨ha, hb⟩ := hdec _ _ key7
  exact not_seven_dvd_num_den q ha hb

lemma fiberEliminationKernel_ne_zero (v : ℚ) :
    (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)) ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with h | h
  · exact fiberQuadA_ne_zero v ((pow_eq_zero_iff two_ne_zero).mp h)
  · rcases mul_eq_zero.mp h with h | h
    · exact fiberQuadB_ne_zero v ((pow_eq_zero_iff three_ne_zero).mp h)
    · exact fiberCubic_ne_zero v h

set_option maxHeartbeats 6400000 in
lemma psiFifteen_birational_identity (u v : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (Nx Dx Ny Dy : ℚ)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hNy : Ny = 64125 - 196047 * v - 86022 * v ^ 2 - 5778 * v ^ 3 + 10125 * u - 79605 * u * v
      - 10035 * u * v ^ 2 + 225 * u * v ^ 3 - 432 * u ^ 2 * v + 63 * u ^ 2 * v ^ 2
      + 27 * u ^ 2 * v ^ 3 + 90 * u ^ 3 * v)
    (hDy : Dy = 134136 * v + 43011 * v ^ 2 + 2889 * v ^ 3 - 23000 * u + 290 * u * v
      + 2930 * u * v ^ 2 + 225 * u * v ^ 3 - 1125 * u ^ 2 - 484 * u ^ 2 * v - 44 * u ^ 2 * v ^ 2
      - u ^ 2 * v ^ 3 + 5 * u ^ 3 * v) :
    Ny ^ 2 * Dx ^ 3 + Nx * Ny * Dx ^ 2 * Dy + Ny * Dx ^ 3 * Dy - Nx ^ 3 * Dy ^ 2
      - Nx ^ 2 * Dx * Dy ^ 2 + 10 * Nx * Dx ^ 2 * Dy ^ 2 + 10 * Dx ^ 3 * Dy ^ 2 = 0 := by
  subst hNx hDx hNy hDy
  linear_combination
    (455625 * u ^ 8 * v ^ 4 + (-5163750) * u ^ 8 * v ^ 3 + 20503125 * u ^ 8 * v ^ 2
      + (-27337500) * u ^ 8 * v + (-50625) * u ^ 7 * v ^ 6 + (-7269750) * u ^ 7 * v ^ 5
      + 41340375 * u ^ 7 * v ^ 4 + 7219125 * u ^ 7 * v ^ 3 + (-374979375) * u ^ 7 * v ^ 2
      + 289777500 * u ^ 7 * v + (-10125) * u ^ 6 * v ^ 8 + (-121500) * u ^ 6 * v ^ 7
      + 64060875 * u ^ 6 * v ^ 6 + (-66683250) * u ^ 6 * v ^ 5 + (-1317029625) * u ^ 6 * v ^ 4
      + 4345184250 * u ^ 6 * v ^ 3 + (-18026529750) * u ^ 6 * v ^ 2 + 57277347750 * u ^ 6 * v
      + (-29216953125) * u ^ 6 + 162000 * u ^ 5 * v ^ 9 + 2693250 * u ^ 5 * v ^ 8
      + (-289585125) * u ^ 5 * v ^ 7 + (-904972500) * u ^ 5 * v ^ 6 + 5415852375 * u ^ 5 * v ^ 5
      + 10143326250 * u ^ 5 * v ^ 4 + 125216816625 * u ^ 5 * v ^ 3 + 89430976125 * u ^ 5 * v ^ 2
      + 36295067250 * u ^ 5 * v + (-1355803312500) * u ^ 5 + (-9669375) * u ^ 4 * v ^ 9
      + 843382125 * u ^ 4 * v ^ 8 + 6600558375 * u ^ 4 * v ^ 7 + 7209263250 * u ^ 4 * v ^ 6
      + 95751335250 * u ^ 4 * v ^ 5 + 161145176625 * u ^ 4 * v ^ 4
      + (-2178993129750) * u ^ 4 * v ^ 3 + 2566783019250 * u ^ 4 * v ^ 2
      + (-31041632511000) * u ^ 4 * v + (-18503090718750) * u ^ 4 + (-1880485875) * u ^ 3 * v ^ 9
      + (-17137058625) * u ^ 3 * v ^ 8 + (-69982116750) * u ^ 3 * v ^ 7
      + (-423925862625) * u ^ 3 * v ^ 6 + (-1788424899750) * u ^ 3 * v ^ 5
      + (-11657034799875) * u ^ 3 * v ^ 4 + 3123733561875 * u ^ 3 * v ^ 3
      + 224150850277875 * u ^ 3 * v ^ 2 + (-342138628272375) * u ^ 3 * v
      + (-27884367703125) * u ^ 3 + (-40499777250) * u ^ 2 * v ^ 9
      + (-714619108125) * u ^ 2 * v ^ 8 + (-4818084109875) * u ^ 2 * v ^ 7
      + (-5017444924500) * u ^ 2 * v ^ 6 + 69208184804625 * u ^ 2 * v ^ 5
      + 295506716285250 * u ^ 2 * v ^ 4 + 1733318899185375 * u ^ 2 * v ^ 3
      + 4615054775249625 * u ^ 2 * v ^ 2 + (-831262028954625) * u ^ 2 * v
      + 653138710875000 * u ^ 2 + (-149088883500) * u * v ^ 9 + (-1807047022500) * u * v ^ 8
      + (-10350898500375) * u * v ^ 7 + (-167172226407000) * u * v ^ 6
      + (-1905090616591875) * u * v ^ 5 + (-6967415655083250) * u * v ^ 4
      + (-3252841378689375) * u * v ^ 3 + 12061409666266125 * u * v ^ 2
      + (-7662318266934000) * u * v + 10412307000000 * u + 1535333049000 * v ^ 9
      + 30904091311500 * v ^ 8 + 61952867435250 * v ^ 7 + (-2241536761096875) * v ^ 6
      + (-17898277945397625) * v ^ 5 + (-48643432658490375) * v ^ 4
      + (-36525564931944375) * v ^ 3 + 22469025215835000 * v ^ 2
      + (-60724574424000) * v) * hpsi

set_option maxHeartbeats 1600000 in
lemma birationalXDen_resultant (u v Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hD : Dx = 0) :
    27 * v ^ 2 * Kker = 0 := by
  subst hDx hKker
  linear_combination
    (4 * u * v ^ 7 + (-15) * u * v ^ 6 + 988 * u * v ^ 5 + 16335 * u * v ^ 4 +
      30950 * u * v ^ 3 + (-78875) * u * v ^ 2 + 491250 * u * v + (-6328125) * u +
      (-1) * v ^ 9 + (-24) * v ^ 8 + (-38) * v ^ 7 + (-874) * v ^ 6 + (-45273) * v ^ 5 +
      (-654680) * v ^ 4 + (-4073750) * v ^ 3 + (-16221000) * v ^ 2 + (-59796250) * v +
      (-105468750)) * hpsi +
    ((-1) * u ^ 3 * v ^ 7 + (-247) * u ^ 3 * v ^ 5 + (-5010) * u ^ 3 * v ^ 4 +
      (-26525) * u ^ 3 * v ^ 3 + (-79750) * u ^ 3 * v ^ 2 + (-421875) * u ^ 3 * v +
      (-90) * u ^ 2 * v ^ 7 + (-2781) * u ^ 2 * v ^ 6 + (-45126) * u ^ 2 * v ^ 5 +
      (-355860) * u ^ 2 * v ^ 4 + (-1538100) * u ^ 2 * v ^ 3 + (-5331375) * u ^ 2 * v ^ 2 +
      (-15187500) * u ^ 2 * v + (-864) * u * v ^ 8 + (-27594) * u * v ^ 7 +
      (-358830) * u * v ^ 6 + (-2551392) * u * v ^ 5 + (-11762010) * u * v ^ 4 +
      (-42506100) * u * v ^ 3 + (-110106000) * u * v ^ 2 + (-113906250) * u * v + 1 * v ^ 12 +
      30 * v ^ 11 + 346 * v ^ 10 + 2110 * v ^ 9 + 9020 * v ^ 8 + 31004 * v ^ 7 +
      64034 * v ^ 6 + 45344 * v ^ 5 + 10440 * v ^ 4 + 481500 * v ^ 3 + 2989000 * v ^ 2 +
      7437500 * v + 52734375) * hD

set_option maxHeartbeats 1600000 in
lemma birationalY_resultant (u v Ny Dy : ℚ)
    (hNy : Ny = 64125 - 196047 * v - 86022 * v ^ 2 - 5778 * v ^ 3 + 10125 * u - 79605 * u * v
      - 10035 * u * v ^ 2 + 225 * u * v ^ 3 - 432 * u ^ 2 * v + 63 * u ^ 2 * v ^ 2
      + 27 * u ^ 2 * v ^ 3 + 90 * u ^ 3 * v)
    (hDy : Dy = 134136 * v + 43011 * v ^ 2 + 2889 * v ^ 3 - 23000 * u + 290 * u * v
      + 2930 * u * v ^ 2 + 225 * u * v ^ 3 - 1125 * u ^ 2 - 484 * u ^ 2 * v - 44 * u ^ 2 * v ^ 2
      - u ^ 2 * v ^ 3 + 5 * u ^ 3 * v)
    (hN : Ny = 0) (hD5 : Dy = 0) :
    3375 * (v ^ 2 + 4 * v - 1) * (v ^ 2 + 10 * v + 5) *
      (87 * v ^ 2 - 1267 * v - 6350) *
      (107 * v ^ 7 + 3840 * v ^ 6 + 82505 * v ^ 5 + 1249955 * v ^ 4 + 8194730 * v ^ 3
        - 18328530 * v ^ 2 - 319467500 * v - 216421875) = 0 := by
  subst hNy hDy
  linear_combination
    ((-140) * u ^ 2 * v ^ 8 + (-4170) * u ^ 2 * v ^ 7 + (-84050) * u ^ 2 * v ^ 6 +
      (-1159865) * u ^ 2 * v ^ 5 + (-4360025) * u ^ 2 * v ^ 4 + 39102675 * u ^ 2 * v ^ 3 +
      195955625 * u ^ 2 * v ^ 2 + 113906250 * u ^ 2 * v + 28 * u * v ^ 10 +
      2066 * u * v ^ 9 + 68663 * u * v ^ 8 + 1453134 * u * v ^ 7 + 21196132 * u * v ^ 6 +
      177311547 * u * v ^ 5 + 377951055 * u * v ^ 4 + (-4723569290) * u * v ^ 3 +
      (-30121570750) * u * v ^ 2 + (-55837546875) * u * v + (-25628906250) * u +
      (-6621) * v ^ 10 + (-293087) * v ^ 9 + (-7049306) * v ^ 8 + (-119215653) * v ^ 7 +
      (-1137604729) * v ^ 6 + (-2924136524) * v ^ 5 + 28425787890 * v ^ 4 +
      164825873005 * v ^ 3 + 107616636500 * v ^ 2 + (-505875828125) * v +
      (-361652343750)) * hN +
    (2520 * u ^ 2 * v ^ 8 + 75060 * u ^ 2 * v ^ 7 + 1512900 * u ^ 2 * v ^ 6 +
      20877570 * u ^ 2 * v ^ 5 + 78480450 * u ^ 2 * v ^ 4 + (-703848150) * u ^ 2 * v ^ 3 +
      (-3527201250) * u ^ 2 * v ^ 2 + (-2050312500) * u ^ 2 * v + 756 * u * v ^ 10 +
      24282 * u * v ^ 9 + 465426 * u * v ^ 8 + 6127443 * u * v ^ 7 + 12122064 * u * v ^ 6 +
      (-536828706) * u * v ^ 5 + (-3335622390) * u * v ^ 4 + 3394750545 * u * v ^ 3 +
      39841956000 * u * v ^ 2 + 22826812500 * u * v + (-2367) * v ^ 10 +
      (-363924) * v ^ 9 + (-12113712) * v ^ 8 + (-257368356) * v ^ 7 +
      (-3775669083) * v ^ 6 + (-26586951273) * v ^ 5 + 2589596280 * v ^ 4 +
      819920989260 * v ^ 3 + 2561337918000 * v ^ 2 + 1088884265625 * v +
      (-230660156250)) * hD5

set_option maxHeartbeats 1600000 in
lemma fiber_x_neg_two_resultant (u v Nx Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hg : Nx + 2 * Dx = 0) :
    135 * (8 * v + 25) * Kker = 0 := by
  subst hNx hDx hKker
  linear_combination
    ((-40) * u * v ^ 7 + (-525) * u * v ^ 6 + (-3130) * u * v ^ 5 + (-13095) * u * v ^ 4 +
      (-42740) * u * v ^ 3 + (-92395) * u * v ^ 2 + (-107850) * u * v + (-50625) * u +
      (-80) * v ^ 9 + (-1290) * v ^ 8 + (-9970) * v ^ 7 + (-53720) * v ^ 6 +
      (-223530) * v ^ 5 + (-691720) * v ^ 4 + (-1536310) * v ^ 3 + (-2361840) * v ^ 2 +
      (-2193950) * v + (-843750)) * hpsi +
    ((-8) * u ^ 3 * v ^ 7 + (-81) * u ^ 3 * v ^ 6 + (-383) * u ^ 3 * v ^ 5 +
      (-1470) * u ^ 3 * v ^ 4 + (-4138) * u ^ 3 * v ^ 3 + (-6065) * u ^ 3 * v ^ 2 +
      (-3375) * u ^ 3 * v + (-288) * u ^ 2 * v ^ 7 + (-3132) * u ^ 2 * v ^ 6 +
      (-15624) * u ^ 2 * v ^ 5 + (-57780) * u ^ 2 * v ^ 4 + (-156204) * u ^ 2 * v ^ 3 +
      (-227520) * u ^ 2 * v ^ 2 + (-121500) * u ^ 2 * v + (-2214) * u * v ^ 7 +
      (-31401) * u * v ^ 6 + (-196533) * u * v ^ 5 + (-729270) * u * v ^ 4 +
      (-1693548) * u * v ^ 3 + (-2132865) * u * v ^ 2 + (-941625) * u * v + 8 * v ^ 12 +
      321 * v ^ 11 + 5333 * v ^ 10 + 48983 * v ^ 9 + 290617 * v ^ 8 + 1270414 * v ^ 7 +
      4267378 * v ^ 6 + 9848176 * v ^ 5 + 12603420 * v ^ 4 + 6170841 * v ^ 3 +
      203705 * v ^ 2 + 150625 * v + 421875) * hg

set_option maxHeartbeats 1600000 in
lemma fiber_x_three_resultant (u v Nx Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hg : Nx - 3 * Dx = 0) :
    135 * (v + 40) ^ 2 * Kker = 0 := by
  subst hNx hDx hKker
  linear_combination
    (25 * u * v ^ 7 + 1965 * u * v ^ 6 + 44515 * u * v ^ 5 + (-110025) * u * v ^ 4 +
      (-271840) * u * v ^ 3 + 1753600 * u * v ^ 2 + (-8160000) * u * v + 12960000 * u +
      5 * v ^ 9 + 345 * v ^ 8 + 3790 * v ^ 7 + (-75415) * v ^ 6 + 467700 * v ^ 5 +
      (-952550) * v ^ 4 + (-12104555) * v ^ 3 + 1030200 * v ^ 2 + 15290000 * v +
      216000000) * hpsi +
    (1 * u ^ 3 * v ^ 7 + 81 * u ^ 3 * v ^ 6 + 1975 * u ^ 3 * v ^ 5 + 339 * u ^ 3 * v ^ 4 +
      (-10060) * u ^ 3 * v ^ 3 + 46000 * u ^ 3 * v ^ 2 + (-216000) * u ^ 3 * v +
      (-18) * u ^ 2 * v ^ 7 + 4077 * u ^ 2 * v ^ 6 + 88785 * u ^ 2 * v ^ 5 +
      60507 * u ^ 2 * v ^ 4 + (-512955) * u ^ 2 * v ^ 3 + 184500 * u ^ 2 * v ^ 2 +
      (-7776000) * u ^ 2 * v + (-1350) * u * v ^ 8 + (-36153) * u * v ^ 7 +
      (-241569) * u * v ^ 6 + 132165 * u * v ^ 5 + 310419 * u * v ^ 4 +
      (-13075560) * u * v ^ 3 + (-37800000) * u * v ^ 2 + (-57834000) * u * v +
      (-1) * v ^ 12 + (-111) * v ^ 11 + (-4450) * v ^ 10 + (-81517) * v ^ 9 +
      (-787349) * v ^ 8 + (-4541165) * v ^ 7 + (-18844478) * v ^ 6 + (-61767020) * v ^ 5 +
      (-123708753) * v ^ 4 + (-89923455) * v ^ 3 + (-1379125) * v ^ 2 + 2350000 * v +
      27000000) * hg

set_option maxHeartbeats 1600000 in
lemma fiber_x_neg_one_resultant (u v Nx Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hg : Nx + Dx = 0) :
    (27 : ℚ) * Kker = 0 := by
  subst hNx hDx hKker
  linear_combination
    (9 * u * v ^ 5 + 45 * u * v ^ 4 + 243 * u * v ^ 3 + 855 * u * v ^ 2 + 9 * v ^ 7 +
      81 * v ^ 6 + 522 * v ^ 5 + 2241 * v ^ 4 + 7632 * v ^ 3 + 16290 * v ^ 2 +
      2025 * v) * hpsi +
    (1 * u ^ 3 * v ^ 5 + 5 * u ^ 3 * v ^ 4 + 27 * u ^ 3 * v ^ 3 + 95 * u ^ 3 * v ^ 2 +
      30 * u ^ 2 * v ^ 5 + 141 * u ^ 2 * v ^ 4 + 981 * u ^ 2 * v ^ 3 + 3615 * u ^ 2 * v ^ 2 +
      225 * u ^ 2 * v + (-6) * u * v ^ 6 + (-81) * u * v ^ 5 + (-1365) * u * v ^ 4 +
      2097 * u * v ^ 3 + 26295 * u * v ^ 2 + 5700 * u * v + (-1) * v ^ 10 + (-35) * v ^ 9 +
      (-486) * v ^ 8 + (-3585) * v ^ 7 + (-17225) * v ^ 6 + (-64689) * v ^ 5 +
      (-173674) * v ^ 4 + (-234364) * v ^ 3 + (-75585) * v ^ 2 + 125 * v + 3375) * hg

set_option maxHeartbeats 1600000 in
lemma fiber_x_eight_resultant (u v Nx Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hg : Nx - 8 * Dx = 0) :
    135 * (2 * v + 25) * Kker = 0 := by
  subst hNx hDx hKker
  linear_combination
    (45 * u * v ^ 6 + 450 * u * v ^ 5 + (-2385) * u * v ^ 4 + (-4500) * u * v ^ 3 +
      17595 * u * v ^ 2 + (-147150) * u * v + 455625 * u + (-180) * v ^ 7 + (-2250) * v ^ 6 +
      (-720) * v ^ 5 + (-22230) * v ^ 4 + (-72180) * v ^ 3 + 478890 * v ^ 2 + 2626200 * v +
      7593750) * hpsi +
    (1 * u ^ 3 * v ^ 6 + 13 * u ^ 3 * v ^ 5 + (-14) * u ^ 3 * v ^ 4 +
      (-142) * u ^ 3 * v ^ 3 + (-35) * u ^ 3 * v ^ 2 + (-3375) * u ^ 3 * v +
      36 * u ^ 2 * v ^ 6 + 420 * u ^ 2 * v ^ 5 + (-1032) * u ^ 2 * v ^ 4 +
      (-8856) * u ^ 2 * v ^ 3 + (-22380) * u ^ 2 * v ^ 2 + (-121500) * u ^ 2 * v +
      (-12) * u * v ^ 8 + (-324) * u * v ^ 7 + (-2739) * u * v ^ 6 + (-9567) * u * v ^ 5 +
      (-49794) * u * v ^ 4 + (-270282) * u * v ^ 3 + (-750735) * u * v ^ 2 +
      (-907875) * u * v + (-1) * v ^ 11 + (-43) * v ^ 10 + (-739) * v ^ 9 + (-6681) * v ^ 8 +
      (-37094) * v ^ 7 + (-151324) * v ^ 6 + (-479200) * v ^ 5 + (-911622) * v ^ 4 +
      (-628901) * v ^ 3 + 3395 * v ^ 2 + 49375 * v + 421875) * hg

set_option maxHeartbeats 1600000 in
lemma fiber_x_neg_thirteen_quarters_resultant (u v Nx Dx Kker : ℚ)
    (hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hNx : Nx = 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
      - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v)
    (hDx : Dx = 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
      - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v)
    (hKker : Kker = (v ^ 2 + 4 * v - 1) ^ 2 *
      ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)))
    (hg : 4 * Nx + 13 * Dx = 0) :
    135 * (v + 10) ^ 2 * Kker = 0 := by
  subst hNx hDx hKker
  linear_combination
    ((-135) * u * v ^ 6 + (-2160) * u * v ^ 5 + (-12825) * u * v ^ 4 + (-45090) * u * v ^ 3 +
      (-165375) * u * v ^ 2 + (-411750) * u * v + (-455625) * u + (-45) * v ^ 9 +
      (-1080) * v ^ 8 + (-10710) * v ^ 7 + (-63090) * v ^ 6 + (-294525) * v ^ 5 +
      (-1167300) * v ^ 4 + (-3336930) * v ^ 3 + (-6961500) * v ^ 2 + (-11094750) * v +
      (-7593750)) * hpsi +
    ((-1) * u ^ 3 * v ^ 7 + (-16) * u ^ 3 * v ^ 6 + (-95) * u ^ 3 * v ^ 5 +
      (-334) * u ^ 3 * v ^ 4 + (-1225) * u ^ 3 * v ^ 3 + (-3050) * u ^ 3 * v ^ 2 +
      (-3375) * u ^ 3 * v + (-42) * u ^ 2 * v ^ 7 + (-717) * u ^ 2 * v ^ 6 +
      (-4530) * u ^ 2 * v ^ 5 + (-15792) * u ^ 2 * v ^ 4 + (-51000) * u ^ 2 * v ^ 3 +
      (-124275) * u ^ 2 * v ^ 2 + (-121500) * u ^ 2 * v + (-522) * u * v ^ 7 +
      (-10566) * u * v ^ 6 + (-79560) * u * v ^ 5 + (-302814) * u * v ^ 4 +
      (-775800) * u * v ^ 3 + (-1419300) * u * v ^ 2 + (-924750) * u * v + 1 * v ^ 12 +
      46 * v ^ 11 + 890 * v ^ 10 + 9542 * v ^ 9 + 64364 * v ^ 8 + 305440 * v ^ 7 +
      1113438 * v ^ 6 + 2960400 * v ^ 5 + 4563768 * v ^ 4 + 2639900 * v ^ 3 +
      107600 * v ^ 2 + 100000 * v + 421875) * hg

lemma fifteenIsogenyJ_of_fifteenA1
    (h15 : ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
      X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4)
    {u v J : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h3 : (u + 27) * (u + 3) ^ 3 / u = J)
    (h5 : (v ^ 2 + 10 * v + 5) ^ 3 / v = J) :
    J = -349938025 / 8 ∨ J = -121945 / 32 ∨ J = -25 / 2 ∨ J = 46969655 / 32768 := by
  have h3' : (u + 27) * (u + 3) ^ 3 = J * u := (div_eq_iff hu).mp h3
  have h5' : (v ^ 2 + 10 * v + 5) ^ 3 = J * v := (div_eq_iff hv).mp h5
  have hpsi : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0 := by
    linear_combination v * h3' - u * h5'
  let Nx : ℚ := 135 - 1701 * v - 972 * v ^ 2 - 108 * v ^ 3 + 250 * u - 146 * u * v
    - 12 * u * v ^ 2 - 8 * u * v ^ 3 + 15 * u ^ 2 - 13 * u ^ 2 * v
  let Dx : ℚ := 1458 * v + 621 * v ^ 2 + 54 * v ^ 3 - 250 * u - 7 * u * v - 24 * u * v ^ 2
    - u * v ^ 3 - 15 * u ^ 2 + 4 * u ^ 2 * v
  let Ny : ℚ := 64125 - 196047 * v - 86022 * v ^ 2 - 5778 * v ^ 3 + 10125 * u - 79605 * u * v
    - 10035 * u * v ^ 2 + 225 * u * v ^ 3 - 432 * u ^ 2 * v + 63 * u ^ 2 * v ^ 2
    + 27 * u ^ 2 * v ^ 3 + 90 * u ^ 3 * v
  let Dy : ℚ := 134136 * v + 43011 * v ^ 2 + 2889 * v ^ 3 - 23000 * u + 290 * u * v
    + 2930 * u * v ^ 2 + 225 * u * v ^ 3 - 1125 * u ^ 2 - 484 * u ^ 2 * v - 44 * u ^ 2 * v ^ 2
    - u ^ 2 * v ^ 3 + 5 * u ^ 3 * v
  let Kker : ℚ := (v ^ 2 + 4 * v - 1) ^ 2 *
    ((v ^ 2 + 10 * v + 5) ^ 3 * (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135))
  have hKker : Kker ≠ 0 := fiberEliminationKernel_ne_zero v
  have hW_id : Ny ^ 2 * Dx ^ 3 + Nx * Ny * Dx ^ 2 * Dy + Ny * Dx ^ 3 * Dy - Nx ^ 3 * Dy ^ 2
      - Nx ^ 2 * Dx * Dy ^ 2 + 10 * Nx * Dx ^ 2 * Dy ^ 2 + 10 * Dx ^ 3 * Dy ^ 2 = 0 :=
    psiFifteen_birational_identity u v hpsi Nx Dx Ny Dy rfl rfl rfl rfl
  have hDx : Dx ≠ 0 := fun hD ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)) hKker
      (birationalXDen_resultant u v Dx Kker hpsi rfl rfl hD)
  have hDy : Dy ≠ 0 := by
    intro hD5
    have hW0 := hW_id
    rw [hD5] at hW0
    have h2 : Ny ^ 2 * Dx ^ 3 = 0 := by linear_combination hW0
    rcases mul_eq_zero.mp h2 with hNy0 | hDx0
    · have hN : Ny = 0 := (pow_eq_zero_iff two_ne_zero).mp hNy0
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (fiberQuadA_ne_zero v)) (fiberQuadB_ne_zero v))
          (fiberQuad87_ne_zero v))
        (fiberSeptic_ne_zero v)
        (birationalY_resultant u v Ny Dy rfl rfl hN hD5)
    · exact hDx ((pow_eq_zero_iff three_ne_zero).mp hDx0)
  have heq15 : (Ny / Dy) ^ 2 + (Nx / Dx) * (Ny / Dy) + (Ny / Dy) =
      (Nx / Dx) ^ 3 + (Nx / Dx) ^ 2 - 10 * (Nx / Dx) - 10 := by
    have hdiv : (Ny / Dy) ^ 2 + (Nx / Dx) * (Ny / Dy) + (Ny / Dy) -
        ((Nx / Dx) ^ 3 + (Nx / Dx) ^ 2 - 10 * (Nx / Dx) - 10) =
        (Ny ^ 2 * Dx ^ 3 + Nx * Ny * Dx ^ 2 * Dy + Ny * Dx ^ 3 * Dy - Nx ^ 3 * Dy ^ 2
          - Nx ^ 2 * Dx * Dy ^ 2 + 10 * Nx * Dx ^ 2 * Dy ^ 2 + 10 * Dx ^ 3 * Dy ^ 2) /
        (Dx ^ 3 * Dy ^ 2) := by
      field_simp; ring
    rw [hW_id, zero_div] at hdiv
    linear_combination hdiv
  rcases h15 (Nx / Dx) (Ny / Dy) heq15 with hx | hx | hx | hx | hx
  · have hg : Nx + 2 * Dx = 0 := by linear_combination (div_eq_iff hDx).mp hx
    have hR := fiber_x_neg_two_resultant u v Nx Dx Kker hpsi rfl rfl rfl hg
    have hv_eq : v = -25 / 8 := by
      rcases mul_eq_zero.mp hR with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · linarith
      · exact (hKker h).elim
    right; right; right
    rw [← h5, hv_eq]; norm_num
  · have hg : Nx - 3 * Dx = 0 := by linear_combination (div_eq_iff hDx).mp hx
    have hR := fiber_x_three_resultant u v Nx Dx Kker hpsi rfl rfl rfl hg
    have hv_eq : v = -40 := by
      rcases mul_eq_zero.mp hR with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · have := (pow_eq_zero_iff two_ne_zero).mp h; linarith
      · exact (hKker h).elim
    left
    rw [← h5, hv_eq]; norm_num
  · have hg : Nx + Dx = 0 := by linear_combination (div_eq_iff hDx).mp hx
    exact (mul_ne_zero (by norm_num) hKker
      (fiber_x_neg_one_resultant u v Nx Dx Kker hpsi rfl rfl rfl hg)).elim
  · have hg : Nx - 8 * Dx = 0 := by linear_combination (div_eq_iff hDx).mp hx
    have hR := fiber_x_eight_resultant u v Nx Dx Kker hpsi rfl rfl rfl hg
    have hv_eq : v = -25 / 2 := by
      rcases mul_eq_zero.mp hR with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · linarith
      · exact (hKker h).elim
    right; left
    rw [← h5, hv_eq]; norm_num
  · have hg : 4 * Nx + 13 * Dx = 0 := by linear_combination 4 * (div_eq_iff hDx).mp hx
    have hR := fiber_x_neg_thirteen_quarters_resultant u v Nx Dx Kker hpsi rfl rfl rfl hg
    have hv_eq : v = -10 := by
      rcases mul_eq_zero.mp hR with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · have := (pow_eq_zero_iff two_ne_zero).mp h; linarith
      · exact (hKker h).elim
    right; right; left
    rw [← h5, hv_eq]; norm_num

lemma parameter_of_coefficients {A B p q r : ℚ} (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (h2 : q + r - p ^ 2 = 2 * A) (h1 : p * (r - q) = 4 * B) (h0 : 3 * q * r = -A ^ 2) :
    ∃ x : ℚ, x ≠ 0 ∧ 6912 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2) =
      27 * ((x + 1) * (x - 3) / x) ^ 3 := by
  by_cases hA : A = 0
  · exact ⟨3, by norm_num, by simp [hA]⟩
  have hq : q ≠ 0 := by
    intro hz; rw [hz] at h0; simp [hA] at h0
  have deq : 16 * q ^ 3 * (4 * A ^ 3 + 27 * B ^ 2) = (q - A) ^ 3 * (A + 3 * q) ^ 3 := by
    linear_combination
      -27 * q ^ 3 * (4 * B + p * (r - q)) * h1 - 27 * q ^ 3 * (r - q) ^ 2 * h2 +
      (A ^ 4 + 6 * A ^ 3 * q + 3 * A ^ 2 * q ^ 2 - 3 * A ^ 2 * q * r + 36 * A * q ^ 3 -
        18 * A * q ^ 2 * r - 9 * q ^ 4 - 9 * q ^ 3 * r + 9 * q ^ 2 * r ^ 2) * h0
  have hn : (q - A) ^ 3 * (A + 3 * q) ^ 3 ≠ 0 :=
    deq ▸ mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hq)) hd
  have hqa : q - A ≠ 0 := fun h ↦ hn (by rw [h]; ring)
  have haq : A + 3 * q ≠ 0 := fun h ↦ hn (by rw [h]; ring)
  have hdiff : A - q ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hqa).symm
  let x : ℚ := 3 * (A - q) / (A + 3 * q)
  refine ⟨x, div_ne_zero (mul_ne_zero (by norm_num) hdiff) haq, ?_⟩
  have hm : (x + 1) * (x - 3) / x = 16 * A * q / ((q - A) * (A + 3 * q)) := by
    dsimp [x]; field_simp; ring
  rw [hm, div_pow, mul_div_assoc', div_eq_div_iff hd (pow_ne_zero _ (mul_ne_zero hqa haq))]
  linear_combination -6912 * A ^ 3 * deq

lemma two_isogeny_15a4_to_15a1
    (h15 : ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
      X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4)
    {a b : ℚ} (ha0 : a ≠ 0) (hab_curve : b ^ 2 = a * (a ^ 2 + 17 * a + 16)) :
    a = 4 ∨ a = -4 ∨ a = -1 ∨ a = -16 := by
  obtain ⟨X, hX_def⟩ : ∃ X : ℚ, X = (a + 4 + 16 / a) / 4 := ⟨_, rfl⟩
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℚ,
      Y = (b * (1 - 16 / a ^ 2) - (a + 8 + 16 / a)) / 8 := ⟨_, rfl⟩
  have h4X : 4 * a * X = a ^ 2 + 4 * a + 16 := by
    rw [hX_def]; field_simp [ha0]
  have h8Y : 8 * a ^ 2 * Y = (a ^ 2 - 16) * b - a ^ 3 - 8 * a ^ 2 - 16 * a := by
    rw [hY_def]; field_simp [ha0]; ring
  have hXY : Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 := by
    have h64 : 64 * a ^ 6 * (Y ^ 2 + X * Y + Y - (X ^ 3 + X ^ 2 - 10 * X - 10)) = 0 := by
      calc 64 * a ^ 6 * (Y ^ 2 + X * Y + Y - (X ^ 3 + X ^ 2 - 10 * X - 10))
          = a ^ 2 * (8 * a ^ 2 * Y) ^ 2 + 2 * a ^ 3 * (4 * a * X) * (8 * a ^ 2 * Y) +
            8 * a ^ 4 * (8 * a ^ 2 * Y) - (4 * a * X) ^ 3 * a ^ 3 -
            4 * a ^ 4 * (4 * a * X) ^ 2 + 160 * a ^ 5 * (4 * a * X) + 640 * a ^ 6 := by ring
        _ = a ^ 2 * ((a ^ 2 - 16) * b - a ^ 3 - 8 * a ^ 2 - 16 * a) ^ 2 +
            2 * a ^ 3 * (a ^ 2 + 4 * a + 16) * ((a ^ 2 - 16) * b - a ^ 3 - 8 * a ^ 2 - 16 * a) +
            8 * a ^ 4 * ((a ^ 2 - 16) * b - a ^ 3 - 8 * a ^ 2 - 16 * a) -
            (a ^ 2 + 4 * a + 16) ^ 3 * a ^ 3 -
            4 * a ^ 4 * (a ^ 2 + 4 * a + 16) ^ 2 +
            160 * a ^ 5 * (a ^ 2 + 4 * a + 16) + 640 * a ^ 6 := by rw [h4X, h8Y]
        _ = 0 := by linear_combination a ^ 2 * (a - 4) ^ 2 * (a + 4) ^ 2 * hab_curve
    have h64_ne : 64 * a ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 ha0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h64).resolve_left h64_ne)
  rcases h15 X Y hXY with hX | hX | hX | hX | hX
  · have ha_q : a ^ 2 + 12 * a + 16 = 0 := by rw [hX] at h4X; linear_combination -h4X
    exact (sq_ne_five ((a + 6) / 2) (by linear_combination ha_q / 4)).elim
  · have ha_q : (a - 4) ^ 2 = 0 := by rw [hX] at h4X; linear_combination -h4X
    exact Or.inl (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ha_q))
  · have ha_q : (a + 4) ^ 2 = 0 := by rw [hX] at h4X; linear_combination -h4X
    have ha_neg4 : a = -4 := by have := (pow_eq_zero_iff two_ne_zero).mp ha_q; linarith
    exact Or.inr (Or.inl ha_neg4)
  · have ha_q : a ^ 2 - 28 * a + 16 = 0 := by rw [hX] at h4X; linear_combination -h4X
    exact (sq_ne_five ((a - 14) / 6) (by linear_combination ha_q / 36)).elim
  · have ha_q : (a + 1) * (a + 16) = 0 := by rw [hX] at h4X; linear_combination -h4X
    rcases mul_eq_zero.mp ha_q with ha1 | ha16
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

lemma quartic_to_15a4
    (h15 : ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
      X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4)
    {t z : ℚ} (ht_ne : t ≠ 0)
    (hz_sq : z ^ 2 = t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25) :
    t = -2 ∨ t = -5 / 2 := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℚ, u = (z + 5 + t) / t ^ 2 := ⟨_, rfl⟩
  have hz_u : z = u * t ^ 2 - t - 5 := by
    rw [hu_def]; field_simp [ht_ne]; ring
  have heq_ut : (u ^ 2 - 1) * t ^ 2 - (2 * u + 2) * t - 10 * u + 2 = 0 := by
    have h1 : t ^ 2 * ((u ^ 2 - 1) * t ^ 2 - (2 * u + 2) * t - 10 * u + 2) = 0 := by
      have hz_sq' := hz_sq
      rw [hz_u] at hz_sq'
      linear_combination hz_sq'
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ht_ne)
  obtain ⟨a, ha_def⟩ : ∃ a : ℚ, a = 10 * u - 6 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℚ, b = 10 * ((u ^ 2 - 1) * t - u - 1) := ⟨_, rfl⟩
  have hab_curve : b ^ 2 = a * (a ^ 2 + 17 * a + 16) := by
    rw [ha_def, hb_def]
    linear_combination (100 * u ^ 2 - 100) * heq_ut
  by_cases ha0 : a = 0
  · have hu_val : u = 3 / 5 := by rw [ha0] at ha_def; linarith
    rw [hu_val] at heq_ut
    have hsq : (2 * t + 5) ^ 2 = 0 := by linear_combination (-25 / 4 : ℚ) * heq_ut
    right; have := (pow_eq_zero_iff two_ne_zero).mp hsq; linarith
  · rcases two_isogeny_15a4_to_15a1 h15 ha0 hab_curve with ha_eq | ha_eq | ha_eq | ha_eq
    · have hu1 : u = 1 := by rw [ha_eq] at ha_def; linarith
      rw [hu1] at heq_ut; left; linarith
    · have hu_val : u = 1 / 5 := by rw [ha_eq] at ha_def; linarith
      rw [hu_val] at heq_ut
      have ht_fac : t * (2 * t + 5) = 0 := by linear_combination (-25 / 12 : ℚ) * heq_ut
      right; have := (mul_eq_zero.mp ht_fac).resolve_left ht_ne; linarith
    · have hu_val : u = 1 / 2 := by rw [ha_eq] at ha_def; linarith
      rw [hu_val] at heq_ut
      have hsq : (t + 2) ^ 2 = 0 := by linear_combination (-4 / 3 : ℚ) * heq_ut
      left; have := (pow_eq_zero_iff two_ne_zero).mp hsq; linarith
    · have hu_val : u = -1 := by rw [ha_eq] at ha_def; linarith
      rw [hu_val] at heq_ut; norm_num at heq_ut

lemma splitCartanFiveJ_of_fifteenA1
    (h15 : ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
      X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4)
    {x v J : ℚ} (hx : x ≠ 0) (hv : v ≠ 0)
    (h3 : 27 * ((x + 1) * (x - 3) / x) ^ 3 = J)
    (h5 : (v ^ 2 + 10 * v + 5) ^ 3 / v = J) :
    J = -1680914269 / 32768 ∨ J = 1331 / 8 := by
  obtain ⟨y, hy_def⟩ : ∃ y : ℚ, y = 5 / v := ⟨5 / v, rfl⟩
  have hy : y ≠ 0 := by rw [hy_def]; exact div_ne_zero (by norm_num) hv
  have hy5 : 25 * (y ^ 2 + 10 * y + 5) ^ 3 / y ^ 5 = J := by
    rw [← h5, hy_def]; field_simp [hv]; ring
  have hy_quad : y ^ 2 + 10 * y + 5 ≠ 0 := fun h ↦
    sq_ne_five ((y + 5) / 2) (by linear_combination h / 4)
  have h35 : 27 * (x + 1) ^ 3 * (x - 3) ^ 3 * y ^ 5 = 25 * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3 := by
    have heq : 27 * ((x + 1) * (x - 3) / x) ^ 3 = 25 * (y ^ 2 + 10 * y + 5) ^ 3 / y ^ 5 :=
      h3.trans hy5.symm
    field_simp [hx, hy] at heq
    linear_combination heq
  obtain ⟨t, ht_def⟩ : ∃ t : ℚ,
      t = 3 * ((x + 1) * (x - 3) / x) * y ^ 2 / (y ^ 2 + 10 * y + 5) := ⟨_, rfl⟩
  have ht_rel : t * x * (y ^ 2 + 10 * y + 5) = 3 * (x + 1) * (x - 3) * y ^ 2 := by
    calc t * x * (y ^ 2 + 10 * y + 5)
        = (3 * ((x + 1) * (x - 3) / x) * y ^ 2 / (y ^ 2 + 10 * y + 5) * (y ^ 2 + 10 * y + 5)) * x := by
            rw [ht_def]; ring
      _ = 3 * ((x + 1) * (x - 3) / x) * y ^ 2 * x := by rw [div_mul_cancel₀ _ hy_quad]
      _ = 3 * (x + 1) * (x - 3) * y ^ 2 := by field_simp [hx]
  have ht3 : t ^ 3 = 25 * y := by
    have hcube : (t ^ 3 - 25 * y) * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3 = 0 := by
      calc (t ^ 3 - 25 * y) * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3
          = (t * x * (y ^ 2 + 10 * y + 5)) ^ 3 - 25 * y * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3 := by ring
        _ = (3 * (x + 1) * (x - 3) * y ^ 2) ^ 3 - 25 * y * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3 := by
            rw [ht_rel]
        _ = y * (27 * (x + 1) ^ 3 * (x - 3) ^ 3 * y ^ 5 -
              25 * x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3) := by ring
        _ = 0 := by rw [sub_eq_zero.mpr h35, mul_zero]
    have hne : x ^ 3 * (y ^ 2 + 10 * y + 5) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 3 hy_quad)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rwa [mul_assoc] at hcube)).resolve_right hne)
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow three_ne_zero] at ht3
    exact hy (by linarith)
  have hx_rel : 3 * t ^ 5 * (x ^ 2 - 3) = x * (t ^ 6 + 6 * t ^ 5 + 250 * t ^ 3 + 3125) := by
    have hy_t : y = t ^ 3 / 25 := by linarith
    have ht_rel' := ht_rel
    rw [hy_t] at ht_rel'
    have hmul : t * (3 * t ^ 5 * (x ^ 2 - 3) - x * (t ^ 6 + 6 * t ^ 5 + 250 * t ^ 3 + 3125)) = 0 := by
      linear_combination -625 * ht_rel'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht_ne)
  obtain ⟨D, hD_def⟩ : ∃ D : ℚ, D = t ^ 4 + 5 * t ^ 3 + 50 * t ^ 2 - 125 * t + 625 := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    have hD_sos : D = (t ^ 2 + 5 / 2 * t) ^ 2 + 175 / 4 * (t - 10 / 7) ^ 2 + 3750 / 7 := by
      rw [hD_def]; ring
    rw [hD_sos]
    nlinarith [sq_nonneg (t ^ 2 + 5 / 2 * t), sq_nonneg (t - 10 / 7)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  obtain ⟨z, hz_def₀⟩ : ∃ z : ℚ, z = 3 * t ^ 5 * (x + 3 / x) / D := ⟨_, rfl⟩
  have hz_sq : z ^ 2 = t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25 := by
    have hnum_id : (3 * t ^ 5 * (x ^ 2 + 3)) ^ 2 -
        x ^ 2 * (t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25) * D ^ 2 = 0 := by
      rw [hD_def]
      linear_combination
        (3 * t ^ 5 * x ^ 2 - 9 * t ^ 5 + x * (t ^ 6 + 6 * t ^ 5 + 250 * t ^ 3 + 3125)) *
          (sub_eq_zero.mpr hx_rel)
    have hz_def : z * x * D = 3 * t ^ 5 * (x ^ 2 + 3) := by
      rw [hz_def₀]; field_simp [hx, hD_ne]
    have hsq_eq : (z ^ 2 - (t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25)) * (x * D) ^ 2 = 0 := by
      calc (z ^ 2 - (t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25)) * (x * D) ^ 2
          = (z * x * D) ^ 2 - x ^ 2 * (t ^ 4 + 2 * t ^ 3 - t ^ 2 + 10 * t + 25) * D ^ 2 := by ring
        _ = 0 := by rw [hz_def]; exact hnum_id
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq_eq).resolve_right
      (pow_ne_zero 2 (mul_ne_zero hx hD_ne)))
  rcases quartic_to_15a4 h15 ht_ne hz_sq with ht_eq | ht_eq
  · left
    have hy_eq : y = -8 / 25 := by rw [ht_eq] at ht3; linarith
    rw [← hy5, hy_eq]; norm_num
  · right
    have hy_eq : y = -5 / 8 := by rw [ht_eq] at ht3; linarith
    rw [← hy5, hy_eq]; norm_num

end ModularCurveFibers

section SquarefreeTwist
open WeierstrassCurve

lemma rat_eq_squarefree_mul_sq {d : ℚ} (hd : d ≠ 0) :
    ∃ (m : ℤ) (u : ℚ), m ≠ 0 ∧ Squarefree m ∧ u ≠ 0 ∧ d = (m : ℚ) * u ^ 2 := by
  let nQ : ℕ := d.den
  let k : ℤ := d.num * (nQ : ℤ)
  have hnum : d.num ≠ 0 := Rat.num_ne_zero.mpr hd
  have hden_pos : 0 < nQ := d.den_pos
  have hden_ne : (nQ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hk_ne : k ≠ 0 := mul_ne_zero hnum (Nat.cast_ne_zero.mpr hden_pos.ne')
  have hd_num : (d.num : ℚ) = d * (nQ : ℚ) := (mul_den_eq_num_aux d).symm
  have hd_eq : d = (k : ℚ) / (nQ : ℚ) ^ 2 := by
    dsimp [k]; push_cast; rw [hd_num]; field_simp [hden_ne]
  obtain ⟨a, b, hab, ha_sf⟩ := Nat.sq_mul_squarefree k.natAbs
  have hn_ne : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk_ne
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hab; exact hn_ne hab.symm
  have hb_ne : b ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hab; exact hn_ne hab.symm
  have ha_int_sf : Squarefree (a : ℤ) := Int.squarefree_natCast.mpr ha_sf
  by_cases hk0 : 0 ≤ k
  · refine ⟨(a : ℤ), (b : ℚ) / (nQ : ℚ), Nat.cast_ne_zero.mpr ha_ne, ha_int_sf,
      div_ne_zero (Nat.cast_ne_zero.mpr hb_ne) hden_ne, ?_⟩
    have hk_val : k = (b : ℤ) ^ 2 * (a : ℤ) := by
      have h1 : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
      rw [← h1, ← hab]; push_cast; ring
    calc d = (k : ℚ) / (nQ : ℚ) ^ 2 := hd_eq
      _ = (a : ℚ) * ((b : ℚ) / (nQ : ℚ)) ^ 2 := by
          rw [hk_val]; push_cast; field_simp [hden_ne]
  · refine ⟨-(a : ℤ), (b : ℚ) / (nQ : ℚ), neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha_ne),
      fun y hy ↦ ha_int_sf y (dvd_neg.mp hy), div_ne_zero (Nat.cast_ne_zero.mpr hb_ne) hden_ne, ?_⟩
    have hk_val : k = -((b : ℤ) ^ 2 * (a : ℤ)) := by
      have h1 : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk0)
      have h2 : k = -(k.natAbs : ℤ) := by omega
      rw [h2, ← hab]; push_cast; ring
    calc d = (k : ℚ) / (nQ : ℚ) ^ 2 := hd_eq
      _ = ((-(a : ℤ) : ℤ) : ℚ) * ((b : ℚ) / (nQ : ℚ)) ^ 2 := by
          rw [hk_val]; push_cast; field_simp [hden_ne]

lemma exists_weighted_scale_aux {a b x y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (h : x ^ 3 * b ^ 2 = a ^ 3 * y ^ 2) :
    ∃ d : ℚ, d ≠ 0 ∧ x = a * d ^ 2 ∧ y = b * d ^ 3 := by
  have hy : y ≠ 0 := by
    rintro rfl; simp [hx, hb] at h
  let d := a * y / (b * x)
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero ha hy) (mul_ne_zero hb hx)
  have h₂ : x = a * d ^ 2 := by
    dsimp [d]; field_simp; linear_combination h
  have h₁ : d * b * x = a * y := by dsimp [d]; field_simp
  refine ⟨d, hd, h₂, ?_⟩
  apply mul_left_cancel₀ ha
  linear_combination -h₁ + d * b * h₂

lemma canonical_squarefree_short_twist (A₀ B₀ : ℤ)
    [(WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).IsElliptic]
    (hj : ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = -349938025 / 8) ∨
      ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = -121945 / 32) ∨
      ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = -25 / 2) ∨
      ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = 46969655 / 32768) ∨
      ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = -1680914269 / 32768) ∨
      ((WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)).j = 1331 / 8)) :
    ∃ (A₁ B₁ m : ℤ) (C : VariableChange ℚ),
      (A₁, B₁) ∈ [(-18075, -935350), (-435, 4210), (-75, -2950),
        (3165, -31070), (-46371, 3907618), (429, -10478)] ∧
      m ≠ 0 ∧ Squarefree m ∧
      C • WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ) =
        WeierstrassCurve.mk 0 0 0 ((m ^ 2 * A₁ : ℤ) : ℚ) ((m ^ 3 * B₁ : ℤ) : ℚ) := by
  let E := WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)
  have hsingle (A₁ B₁ : ℤ) (hA₁ : (A₁ : ℚ) ≠ 0) (hB₁ : (B₁ : ℚ) ≠ 0)
      (hΔ₁ : -16 * (4 * (A₁ : ℚ) ^ 3 + 27 * (B₁ : ℚ) ^ 2) ≠ 0)
      (hjeq : E.j = (-48 * (A₁ : ℚ)) ^ 3 / (-16 * (4 * (A₁ : ℚ) ^ 3 + 27 * (B₁ : ℚ) ^ 2))) :
      ∃ (m : ℤ) (C : VariableChange ℚ),
        m ≠ 0 ∧ Squarefree m ∧
        C • E = WeierstrassCurve.mk 0 0 0 ((m ^ 2 * A₁ : ℤ) : ℚ) ((m ^ 3 * B₁ : ℤ) : ℚ) := by
    let W : WeierstrassCurve ℚ := WeierstrassCurve.mk 0 0 0 (A₁ : ℚ) (B₁ : ℚ)
    have hWc₄ : W.c₄ = -48 * (A₁ : ℚ) := by
      simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hWc₆ : W.c₆ = -864 * (B₁ : ℚ) := by
      simp [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]; ring
    have hWΔ : W.Δ = -16 * (4 * (A₁ : ℚ) ^ 3 + 27 * (B₁ : ℚ) ^ 2) := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring
    have hEc₄ : E.c₄ = -48 * (A₀ : ℚ) := by
      simp [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hEc₆ : E.c₆ = -864 * (B₀ : ℚ) := by
      simp [E, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]; ring
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, inv_mul_eq_div, WeierstrassCurve.coe_Δ',
      ← hWc₄, ← hWΔ] at hjeq
    have he := (div_eq_div_iff E.isUnit_Δ.ne_zero (hWΔ ▸ hΔ₁)).mp hjeq
    have hWc₄_ne : W.c₄ ≠ 0 := by rw [hWc₄]; exact mul_ne_zero (by norm_num) hA₁
    have hWc₆_ne : W.c₆ ≠ 0 := by rw [hWc₆]; exact mul_ne_zero (by norm_num) hB₁
    have hEc₄_ne : E.c₄ ≠ 0 := by
      intro hz; simp [hz, hWc₄_ne, E.isUnit_Δ.ne_zero] at he
    have hWrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
    have hErel : 1728 * E.Δ = E.c₄ ^ 3 - E.c₆ ^ 2 := E.c_relation
    obtain ⟨d, hd, hc₄_eq, hc₆_eq⟩ :=
      exists_weighted_scale_aux (a := W.c₄) (b := W.c₆) (x := E.c₄) (y := E.c₆)
        hWc₄_ne hWc₆_ne hEc₄_ne
        (by linear_combination E.c₄ ^ 3 * hWrel - W.c₄ ^ 3 * hErel - 1728 * he)
    have hA₀_eq : (A₀ : ℚ) = (A₁ : ℚ) * d ^ 2 := by
      rw [hEc₄, hWc₄] at hc₄_eq; linarith
    have hB₀_eq : (B₀ : ℚ) = (B₁ : ℚ) * d ^ 3 := by
      rw [hEc₆, hWc₆] at hc₆_eq; linarith
    obtain ⟨m, u, hm_ne, hm_sf, hu_ne, hd_mu⟩ := rat_eq_squarefree_mul_sq hd
    let C : VariableChange ℚ := ⟨Units.mk0 u hu_ne, 0, 0, 0⟩
    refine ⟨m, C, hm_ne, hm_sf, ?_⟩
    ext
    · simp [C, E, variableChange_a₁]
    · simp [C, E, variableChange_a₂]
    · simp [C, E, variableChange_a₃]
    · simp only [C, E, variableChange_a₄, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero,
        sub_zero, add_zero, zero_pow two_ne_zero, hA₀_eq, hd_mu]
      push_cast; field_simp [hu_ne]
    · simp only [C, E, variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero,
        sub_zero, add_zero, zero_pow two_ne_zero, zero_pow three_ne_zero, hB₀_eq, hd_mu]
      push_cast; field_simp [hu_ne]; ring
  rcases hj with h | h | h | h | h | h
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle (-18075) (-935350) (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨-18075, -935350, m, C, by simp, hm0, hmsf, hC⟩
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle (-435) 4210 (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨-435, 4210, m, C, by simp, hm0, hmsf, hC⟩
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle (-75) (-2950) (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨-75, -2950, m, C, by simp, hm0, hmsf, hC⟩
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle 3165 (-31070) (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨3165, -31070, m, C, by simp, hm0, hmsf, hC⟩
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle (-46371) 3907618 (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨-46371, 3907618, m, C, by simp, hm0, hmsf, hC⟩
  · obtain ⟨m, C, hm0, hmsf, hC⟩ := hsingle 429 (-10478) (by norm_num) (by norm_num)
      (by norm_num) (by rw [h]; norm_num)
    exact ⟨429, -10478, m, C, by simp, hm0, hmsf, hC⟩

end SquarefreeTwist

section ShortRatModelGalois
open WeierstrassCurve

private lemma exists_short_int_rat_model_with_galois (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (C : VariableChange ℚ),
      C • W = WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ) := by
  let s₁ : ℚ := -W.a₁ / 2
  let r₁ : ℚ := -(W.a₁ ^ 2 + 4 * W.a₂) / 12
  let t₁ : ℚ := -(W.a₁ * r₁ + W.a₃) / 2
  let C₁ : VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha₁ : W₁.a₁ = 0 := by dsimp [W₁, C₁, s₁]; rw [variableChange_a₁]; simp; field_simp; ring
  have ha₂ : W₁.a₂ = 0 := by dsimp [W₁, C₁, s₁, r₁]; rw [variableChange_a₂]; simp; field_simp; ring
  have ha₃ : W₁.a₃ = 0 := by dsimp [W₁, C₁, r₁, t₁]; rw [variableChange_a₃]; simp; field_simp; ring
  obtain ⟨n₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := ℤ) W₁.a₄
  obtain ⟨n₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := ℤ) W₁.a₆
  have hd₄_ne : ((d₄ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd₄)
  have hd₆_ne : ((d₆ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd₆)
  let mQ : ℚ := (d₄ : ℚ) * (d₆ : ℚ)
  have hmQ : mQ ≠ 0 := mul_ne_zero hd₄_ne hd₆_ne
  let C₂ : VariableChange ℚ := ⟨Units.mk0 mQ⁻¹ (inv_ne_zero hmQ), 0, 0, 0⟩
  let A : ℤ := d₄ ^ 3 * d₆ ^ 4 * n₄
  let B : ℤ := d₄ ^ 6 * d₆ ^ 5 * n₆
  refine ⟨A, B, C₂ * C₁, ?_⟩
  rw [mul_smul]
  change C₂ • W₁ = WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)
  ext
  · simp [C₂, variableChange_a₁, ha₁]
  · simp [C₂, variableChange_a₂, ha₁, ha₂]
  · simp [C₂, variableChange_a₃, ha₁, ha₃]
  · simp only [C₂, variableChange_a₄, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
      zero_pow two_ne_zero, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    have h₄' : W₁.a₄ = (n₄ : ℚ) / (d₄ : ℚ) := by simpa using h₄.symm
    rw [h₄']; dsimp [A, mQ]; push_cast; field_simp [hd₄_ne]
  · simp only [C₂, variableChange_a₆, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
      zero_pow two_ne_zero, zero_pow three_ne_zero, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_inv]
    have h₆' : W₁.a₆ = (n₆ : ℚ) / (d₆ : ℚ) := by simpa using h₆.symm
    rw [h₆']; dsimp [B, mQ]; push_cast; field_simp [hd₆_ne]; ring

end ShortRatModelGalois

/-- **Hypothesis H1 (Rational Abscissas of `15a1` / `X_0(15)`)**:
Every rational solution `(X, Y)` to `Y^2 + X Y + Y = X^3 + X^2 - 10 X - 10` satisfies
`X ∈ {-2, 3, -1, 8, -13/4}`. -/
def H1 : Prop :=
  ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
    X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4

/-- **Hypothesis H2 (Level-3 Moduli & `Ψ_3` Quadratic Factorization on Short Integral Models)**:
For every short integral elliptic curve `W : y^2 = x^3 + A x + B` (`A, B : ℤ`) over `ℚ`:
1. If `W` has a Galois-stable subgroup of order `3`, then `W.j = (u + 27)(u + 3)^3 / u` for some
   `u ∈ ℚ \ {0}`.
2. If `W` has no Galois-stable subgroup of order `3` and `G_{ℚ(√-3)}` acts commutatively on `W[3]`,
   then the `3`-division polynomial factors into two rational quadratics
   `3(T^2 + p T + q)(T^2 - p T + r)` (`q + r - p^2 = 2A`, `p(r - q) = 4B`, `3qr = -A^2`). -/
def H2 : Prop :=
  ∀ (A B : ℤ),
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      ((∃ H : AddSubgroup W.galoisRepresentation.V, Nat.card H = 3 ∧
          ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W.galoisRepresentation.ρ σ x ∈ H) →
        ∃ u : ℚ, u ≠ 0 ∧ (u + 27) * (u + 3) ^ 3 / u = W.j) ∧
      ((¬∃ H : AddSubgroup W.galoisRepresentation.V, Nat.card H = 3 ∧
          ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W.galoisRepresentation.ρ σ x ∈ H) →
        (∀ σ τ : Field.absoluteGaloisGroup ℚ,
          (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) →
          ∀ x : W.galoisRepresentation.V, 3 • x = 0 →
            W.galoisRepresentation.ρ σ (W.galoisRepresentation.ρ τ x) =
              W.galoisRepresentation.ρ τ (W.galoisRepresentation.ρ σ x)) →
        ∃ p q r : ℚ,
          q + r - p ^ 2 = 2 * (A : ℚ) ∧ p * (r - q) = 4 * (B : ℚ) ∧ 3 * q * r = -(A : ℚ) ^ 2)

/-- **Hypothesis H3 (Level-5 Moduli Hauptmodul on Short Integral Models)**:
For every short integral elliptic curve `W : y^2 = x^3 + A x + B` (`A, B : ℤ`) over `ℚ` with a
Galois-stable subgroup of order `5`, `W.j = (v^2 + 10 v + 5)^3 / v` for some `v ∈ ℚ \ {0}`. -/
def H3 : Prop :=
  ∀ (A B : ℤ),
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      (∃ H : AddSubgroup W.galoisRepresentation.V, Nat.card H = 5 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W.galoisRepresentation.ρ σ x ∈ H) →
      ∃ v : ℚ, v ≠ 0 ∧ (v ^ 2 + 10 * v + 5) ^ 3 / v = W.j

/-- **Hypothesis H4 (Modularity of Canonical Squarefree Twists of the 6 Exceptional Base Curves)**:
For every nonzero squarefree integer `m : ℤ` (`Squarefree m`) and each of the six twist-minimal
short integral models `(A_1, B_1)` representing `50a1..50a4` and `338d1..338d2`, the curve
`y^2 = x^3 + m^2 A_1 x + m^3 B_1` has a matching weight-`2` `Γ_0(N)` cusp form. -/
def H4 : Prop :=
  ∀ (A₁ B₁ m : ℤ),
    (A₁, B₁) ∈ [(-18075, -935350), (-435, 4210), (-75, -2950),
      (3165, -31070), (-46371, 3907618), (429, -10478)] →
    m ≠ 0 → Squarefree m →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 ((m ^ 2 * A₁ : ℤ) : ℚ) ((m ^ 3 * B₁ : ℤ) : ℚ)).toAffine
    ∀ [W.IsElliptic],
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

lemma galois_transport_aux {E W' : WeierstrassCurve ℚ} [E.IsElliptic]
    (C₀ : WeierstrassCurve.VariableChange ℚ) (hC₀ : C₀ • E = W') :
    (∀ p : ℕ,
      (∃ H : AddSubgroup W'.toAffine.galoisRepresentation.V, Nat.card H = p ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W'.toAffine.galoisRepresentation.ρ σ x ∈ H) ↔
      (∃ H : AddSubgroup E.toAffine.galoisRepresentation.V, Nat.card H = p ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.toAffine.galoisRepresentation.ρ σ x ∈ H)) ∧
    ((∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : W'.toAffine.galoisRepresentation.V, 3 • x = 0 ∧
          W'.toAffine.galoisRepresentation.ρ σ (W'.toAffine.galoisRepresentation.ρ τ x) ≠
            W'.toAffine.galoisRepresentation.ρ τ (W'.toAffine.galoisRepresentation.ρ σ x)) ↔
      (∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E.toAffine.galoisRepresentation.V, 3 • x = 0 ∧
          E.toAffine.galoisRepresentation.ρ σ (E.toAffine.galoisRepresentation.ρ τ x) ≠
            E.toAffine.galoisRepresentation.ρ τ (E.toAffine.galoisRepresentation.ρ σ x))) := by
  subst hC₀
  obtain ⟨eGal_raw, heGal_raw⟩ := galoisRep_variableChange_addEquiv C₀ E
  exact ⟨fun p ↦ hasStableSubgroup_iff_of_equiv
      (fun σ ↦ ((C₀ • E).toAffine.galoisRepresentation.ρ σ).toLinearMap.toAddMonoidHom)
      (fun σ ↦ (E.toAffine.galoisRepresentation.ρ σ).toLinearMap.toAddMonoidHom)
      eGal_raw heGal_raw p,
    noncommutingAtThree_iff_of_equiv
      (fun σ ↦ ((C₀ • E).toAffine.galoisRepresentation.ρ σ).toLinearMap.toAddMonoidHom)
      (fun σ ↦ (E.toAffine.galoisRepresentation.ρ σ).toLinearMap.toAddMonoidHom)
      eGal_raw heGal_raw⟩

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H4 := by
  intro h1 h2 h3 h4 E hE hnot_good3 h5_E
  obtain ⟨A₀, B₀, C₀, hC₀⟩ := exists_short_int_rat_model_with_galois E
  let W₀c : WeierstrassCurve ℚ := WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) (B₀ : ℚ)
  let W₀ : WeierstrassCurve.Affine ℚ := W₀c.toAffine
  have hW₀c_ell : W₀c.IsElliptic := by dsimp only [W₀c]; rw [← hC₀]; infer_instance
  have : W₀c.IsElliptic := hW₀c_ell
  have : W₀.IsElliptic := hW₀c_ell
  have hLF_W₀ : W₀c.LFunction = E.LFunction := by
    dsimp only [W₀c]; rw [← hC₀]; exact LFunction_variableChange E C₀
  obtain ⟨hstab_iff, hnoncomm_iff⟩ := galois_transport_aux (W' := W₀c) C₀ hC₀
  have h5_W₀ := (hstab_iff 5).mpr h5_E
  obtain ⟨v, hv, hv_j⟩ := h3 A₀ B₀ h5_W₀
  have hj6 : W₀c.j = -349938025 / 8 ∨ W₀c.j = -121945 / 32 ∨ W₀c.j = -25 / 2 ∨
      W₀c.j = 46969655 / 32768 ∨ W₀c.j = -1680914269 / 32768 ∨ W₀c.j = 1331 / 8 := by
    by_cases h3_W₀ : ∃ H : AddSubgroup W₀.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W₀.galoisRepresentation.ρ σ x ∈ H
    · obtain ⟨u, hu, hu_j⟩ := (h2 A₀ B₀).1 h3_W₀
      rcases fifteenIsogenyJ_of_fifteenA1 h1 hu hv hu_j hv_j with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hcomm_W₀ : ∀ σ τ : Field.absoluteGaloisGroup ℚ,
          (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) →
          ∀ x : W₀.galoisRepresentation.V, 3 • x = 0 →
            W₀.galoisRepresentation.ρ σ (W₀.galoisRepresentation.ρ τ x) =
              W₀.galoisRepresentation.ρ τ (W₀.galoisRepresentation.ρ σ x) := by
        intro σ τ hw x hx3
        by_contra hne
        have h3_E : ¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
            ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H :=
          mt (hstab_iff 3).mpr h3_W₀
        exact hnot_good3 ⟨h3_E, hnoncomm_iff.mp ⟨σ, τ, hw, x, hx3, hne⟩⟩
      obtain ⟨p, q, r, hpqr2, hpqr1, hpqr0⟩ := (h2 A₀ B₀).2 h3_W₀ hcomm_W₀
      have hΔ_W₀ : W₀c.Δ = -16 * (4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2) := by
        simp [W₀c, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      have hd_ne : 4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2 ≠ 0 := by
        intro h0
        have hΔ0 : W₀c.Δ = 0 := by rw [hΔ_W₀, h0, mul_zero]
        exact W₀c.isUnit_Δ.ne_zero hΔ0
      have hj_formula : 6912 * (A₀ : ℚ) ^ 3 / (4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2) = W₀c.j := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, inv_mul_eq_div, WeierstrassCurve.coe_Δ',
          hΔ_W₀]
        have hc₄ : W₀c.c₄ = -48 * (A₀ : ℚ) := by
          simp [W₀c, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
        rw [hc₄]
        field_simp [hd_ne]; ring
      obtain ⟨x, hx, hx_j⟩ := parameter_of_coefficients hd_ne hpqr2 hpqr1 hpqr0
      have hx_j' : 27 * ((x + 1) * (x - 3) / x) ^ 3 = W₀c.j := hx_j.symm.trans hj_formula
      rcases splitCartanFiveJ_of_fifteenA1 h1 hx hv hx_j' hv_j with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨A₁, B₁, m, C₁, hmem, hm0, hmsf, hC₁⟩ := canonical_squarefree_short_twist A₀ B₀ hj6
  let Wm_c : WeierstrassCurve ℚ :=
    WeierstrassCurve.mk 0 0 0 ((m ^ 2 * A₁ : ℤ) : ℚ) ((m ^ 3 * B₁ : ℤ) : ℚ)
  have hWm_ell : Wm_c.IsElliptic := by
    dsimp only [Wm_c]
    rw [← hC₁]
    exact inferInstanceAs (C₁ • W₀c).IsElliptic
  have : Wm_c.toAffine.IsElliptic := hWm_ell
  have hLF_Wm : Wm_c.LFunction = E.LFunction := by
    calc Wm_c.LFunction = (C₁ • W₀c).LFunction := by dsimp only [Wm_c, W₀c]; rw [← hC₁]
      _ = W₀c.LFunction := LFunction_variableChange W₀c C₁
      _ = E.LFunction := hLF_W₀
  obtain ⟨N, hN, f, hf⟩ := h4 A₁ B₁ m hmem hm0 hmsf
  refine ⟨N, hN, f, fun n hn ↦ ?_⟩
  rw [hf n hn]
  change ((Wm_c.LFunction n : ℤ) : ℂ) = ((E.LFunction n : ℤ) : ℂ)
  rw [hLF_Wm]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
