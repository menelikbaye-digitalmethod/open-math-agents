import FormalConjectures.Wikipedia.HasseWeil
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R3 of The Hasse--Weil conjecture for elliptic curves — exists hasAnalyticContinuation
-- Credit: @tanaeem-moosa
-- Universal-descent and Silverman Prop. VII.1.3(b) minimal-model invariance build on
-- @strickvl / @samuelkahessay (WeierstrassCurve.Affine.NumberField.weakBSD.R1, PR #116765).

/-!
Splits the universe-polymorphic Hasse-Weil conjecture over arbitrary number fields into four
clear, non-overlapping components:
  H1: Absolute convergence of E.LSeries on Re s > 3/2 over Type 0 number fields (proved in
      proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean for all number fields).
  H2: Prime-power modularity over Q for semistable integral models (Wiles / Taylor-Wiles 1995).
  H3: Prime-power modularity over Q for non-semistable short integral models (BCDT 2001).
  H4: Entire analytic continuation on C agreeing with E.LSeries on Re s > 2 for Type 0 number
      fields of degree [K : Q] >= 2 (the open Hasse-Weil conjecture beyond Q).

In main, we prove unconditionally:
- LFunction_variableChange: WeierstrassCurve.LFunction is invariant under admissible
  VariableChange over every number field (via Silverman Prop. VII.1.3(b) minimal models);
- LFunction_map_eq: ring isomorphisms preserve LFunction via HeightOneSpectrum, adicCompletion,
  and localEulerFactor invariance, enabling universe descent K : Type u -> Shrink.{0} K : Type;
- when [K : Q] = 1, canonical identification Q ≃+* Shrink.{0} K, reduction to a short integral
  model y^2 = x^3 + A x + B, prime-power reconstruction via multiplicativity of E.LFunction,
  and construction of the entire continuation ModularForm.L via CuspForm.differentiable_L and
  CuspForm.hasSum_L;
- AnalyticOnNhd on Re s > 3/2 from H1 and analytic continuation from Re s > 2 to Re s > 3/2
  via the identity theorem on the convex half-plane Re s > 3/2.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3

open scoped Topology

/-- Absolute convergence of the Hasse-Weil L-series on `Re s > 3/2` over `Type 0` number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Semistable modularity over `ℚ` (Wiles / Taylor-Wiles): every semistable integral Weierstrass
model over `ℤ` matches at prime powers a normalized multiplicative weight-2 cusp form on `Γ₀(N)`. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) =
            ((W.baseChange ℚ).LFunction (p ^ k) : ℂ))

/-- Non-semistable modularity over `ℚ` (BCDT): every integral short Weierstrass model admitting no
semistable integral model matches at prime powers a normalized multiplicative weight-2 cusp form
on `Γ₀(N)`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Entire analytic continuation matching `E.LSeries` on `Re s > 2` for `Type 0` number fields
of degree `2 ≤ [K : ℚ]` (the open Hasse-Weil conjecture beyond `ℚ`). -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) < 1 :=
        calc v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1)
            ≤ v (algebraMap R K (u : R)) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
          _ = v (algebraMap R K (u : R)) := mul_one _
          _ < 1 := hlt
      exact this.ne hmul)

lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v b < v a) :
    v (a + b) = v a :=
  v.map_add_eq_of_lt_left h

lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W)) (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]

open Classical in
lemma localPolynomial_eq_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    letI q : ℤ := Nat.card (ResidueField R)
    letI a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    letI a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W))⁄K = (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).c₄ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs
        (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

open Classical in
lemma localPolynomial_eq_of_isMinimal_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) [hE : W₁.IsElliptic] [hW₁ : IsMinimal R W₁] [hW₂ : IsMinimal R W₂]
    (C : WeierstrassCurve.VariableChange K) (hEq : W₂ = C • W₁) :
    (if W₁.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₁.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if W₂.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₂.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₂.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  subst hEq
  exact localPolynomial_eq_of_isMinimal (W := W₁) (C := C) (hE := hE) (hW := hW₁) (hCW := hW₂)

end MinimalInvariance

section EquivInvariance

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

lemma intValuation_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    (e : R₁ ≃+* R₂) (v₁ : IsDedekindDomain.HeightOneSpectrum R₁)
    (v₂ : IsDedekindDomain.HeightOneSpectrum R₂)
    (hv : Ideal.map e.toRingHom v₁.asIdeal = v₂.asIdeal) (r : R₁) :
    v₂.intValuation (e r) = v₁.intValuation r := by
  by_cases hr : r = 0
  · simp [hr]
  have hr2 : e r ≠ 0 := by simpa using e.injective.ne hr
  have hmem : ∀ n : ℕ, e r ∈ v₂.asIdeal ^ n ↔ r ∈ v₁.asIdeal ^ n := by
    intro n
    rw [← hv, ← Ideal.map_pow]
    exact ⟨fun h => by
      have h' : e.symm (e r) ∈ Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom (v₁.asIdeal ^ n)) :=
        Ideal.mem_map_of_mem _ h
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R₁ := by ext x; simp
      rw [Ideal.map_map, hcomp, Ideal.map_id] at h'
      simpa using h', fun h => Ideal.mem_map_of_mem _ h⟩
  have hle : ∀ n : ℕ, v₂.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v₁.intValuation r ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [intValuation_le_pow_iff_mem, intValuation_le_pow_iff_mem, hmem]
  have hne1 : v₁.intValuation r ≠ 0 := intValuation_ne_zero v₁ r hr
  have hne2 : v₂.intValuation (e r) ≠ 0 := intValuation_ne_zero v₂ (e r) hr2
  have h1le : v₁.intValuation r ≤ 1 := intValuation_le_one v₁ r
  have h2le : v₂.intValuation (e r) ≤ 1 := intValuation_le_one v₂ (e r)
  obtain ⟨m₁, hm₁⟩ := WithZero.ne_zero_iff_exists.mp hne1
  obtain ⟨m₂, hm₂⟩ := WithZero.ne_zero_iff_exists.mp hne2
  have hm₁_le : Multiplicative.toAdd m₁ ≤ 0 := by
    have : (m₁ : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 0 := by simpa [hm₁] using h1le
    exact WithZero.coe_le_coe.mp this
  have hm₂_le : Multiplicative.toAdd m₂ ≤ 0 := by
    have : (m₂ : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 0 := by simpa [hm₂] using h2le
    exact WithZero.coe_le_coe.mp this
  set n₁ : ℕ := (-Multiplicative.toAdd m₁).toNat
  set n₂ : ℕ := (-Multiplicative.toAdd m₂).toNat
  have heq₁ : v₁.intValuation r = WithZero.exp (-(n₁ : ℤ)) := by
    rw [← hm₁]; congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, n₁]
    omega
  have heq₂ : v₂.intValuation (e r) = WithZero.exp (-(n₂ : ℤ)) := by
    rw [← hm₂]; congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, n₂]
    omega
  have h12 : v₂.intValuation (e r) ≤ v₁.intValuation r := by
    rw [heq₁]; exact (hle n₁).mpr heq₁.le
  have h21 : v₁.intValuation r ≤ v₂.intValuation (e r) := by
    rw [heq₂]; exact (hle n₂).mp heq₂.le
  exact le_antisymm h12 h21

lemma valuation_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (v₁ : IsDedekindDomain.HeightOneSpectrum R₁)
    (v₂ : IsDedekindDomain.HeightOneSpectrum R₂)
    (hv : Ideal.map eR.toRingHom v₁.asIdeal = v₂.asIdeal) (x : K₁) :
    v₂.valuation K₂ (eK x) = v₁.valuation K₁ x := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R₁) x
  rw [map_div₀, hcomm r, hcomm s, map_div₀, map_div₀,
    valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_map_eq eR v₁ v₂ hv r, intValuation_map_eq eR v₁ v₂ hv s]

lemma localEulerFactor_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  classical
  have hcomm_symm : ∀ r : R₂, eK.symm (algebraMap R₂ K₂ r) = algebraMap R₁ K₁ (eR.symm r) := by
    intro r
    apply eK.injective
    rw [eK.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have hmax : Ideal.map eR.toRingHom (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal =
      (IsDiscreteValuationRing.maximalIdeal R₂).asIdeal := by
    have hmax2 : (Ideal.map eR.toRingHom (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal).IsMaximal :=
      Ideal.map_isMaximal_of_equiv eR
    exact IsLocalRing.eq_maximalIdeal hmax2
  have hval : ∀ x : K₁,
      valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (eK.toRingHom x) =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) x :=
    valuation_map_eq eR eK hcomm _ _ hmax
  have hint_iff : ∀ E : WeierstrassCurve K₁, IsIntegral R₁ E ↔ IsIntegral R₂ (E.map eK.toRingHom) := by
    intro E
    constructor
    · intro hI
      refine ⟨(integralModel R₁ E).map eR.toRingHom, ?_⟩
      change E.map eK.toRingHom = ((integralModel R₁ E).map eR.toRingHom).map (algebraMap R₂ K₂)
      rw [WeierstrassCurve.map_map]
      conv_lhs => rw [← WeierstrassCurve.baseChange_integralModel_eq R₁ E]
      change ((integralModel R₁ E).map (algebraMap R₁ K₁)).map eK.toRingHom = _
      rw [WeierstrassCurve.map_map]
      congr 1
      ext r
      exact hcomm r
    · intro hI
      refine ⟨(integralModel R₂ (E.map eK.toRingHom)).map eR.symm.toRingHom, ?_⟩
      change E = ((integralModel R₂ (E.map eK.toRingHom)).map eR.symm.toRingHom).map (algebraMap R₁ K₁)
      rw [WeierstrassCurve.map_map]
      have h1 : (E.map eK.toRingHom).map eK.symm.toRingHom = E := by
        rw [WeierstrassCurve.map_map]
        have hcomp : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K₁ := by ext x; simp
        rw [hcomp, WeierstrassCurve.map_id]
      conv_lhs => rw [← h1, ← WeierstrassCurve.baseChange_integralModel_eq R₂ (E.map eK.toRingHom)]
      change ((integralModel R₂ (E.map eK.toRingHom)).map (algebraMap R₂ K₂)).map eK.symm.toRingHom = _
      rw [WeierstrassCurve.map_map]
      congr 1
      ext r
      exact hcomm_symm r
  set W₁ := W.minimal R₁ with hW₁_def
  have hW₁_min : IsMinimal R₁ W₁ := inferInstance
  have hW₁_int : IsIntegral R₁ W₁ := inferInstance
  have hW₁_map_int : IsIntegral R₂ (W₁.map eK.toRingHom) := (hint_iff W₁).mp hW₁_int
  have hW₁_map_min : IsMinimal R₂ (W₁.map eK.toRingHom) := by
    refine ⟨⟨by simpa [one_smul] using hW₁_map_int, ?_⟩⟩
    intro C₂ hC₂ hle
    have hC₁_int : IsIntegral R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      rw [hint_iff, ← WeierstrassCurve.map_variableChange]
      have : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
        ext <;> simp [VariableChange.map]
      rw [this]
      exact hC₂
    have hval_C : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (C₂ • W₁.map eK.toRingHom).Δ =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (C₂.map eK.symm.toRingHom • W₁).Δ := by
      have : (C₂.map eK.symm.toRingHom • W₁).map eK.toRingHom = C₂ • W₁.map eK.toRingHom := by
        rw [← WeierstrassCurve.map_variableChange]
        congr 1
        ext <;> simp [VariableChange.map]
      rw [← this, WeierstrassCurve.map_Δ, hval]
    have hval_1 : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) ((1 : VariableChange K₂) • W₁.map eK.toRingHom).Δ =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) ((1 : VariableChange K₁) • W₁).Δ := by
      simp only [one_smul, WeierstrassCurve.map_Δ, hval]
    have hle1 : valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) ≤ valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      change (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) ≤ _
      have hle' : (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) := hle
      have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by simpa [one_smul] using hW₁_map_int
      have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C] at hle'
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)]
      exact hle'
    have hge1 := hW₁_min.val_Δ_maximal.2 hC₁_int hle1
    change (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) ≤ _
    have hge1' : (valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) := hge1
    have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by simpa [one_smul] using hW₁_map_int
    have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)] at hge1'
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C]
    exact hge1'
  set C₁ := (W.exists_isMinimal R₁).choose
  set C₂ := ((W.map eK.toRingHom).exists_isMinimal R₂).choose
  set W₂ := (W.map eK.toRingHom).minimal R₂
  have hW₁_ell : (W₁.map eK.toRingHom).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, hW₁_def, WeierstrassCurve.minimal,
      WeierstrassCurve.variableChange_Δ]
    exact (((Units.isUnit _).pow 12).mul (W.isElliptic_iff.mp hE)).map eK.toRingHom
  have hW₂_eq : W₂ = (C₂ * (C₁.map eK.toRingHom)⁻¹) • (W₁.map eK.toRingHom) := by
    change C₂ • (W.map eK.toRingHom) = (C₂ * (C₁.map eK.toRingHom)⁻¹) • ((C₁ • W).map eK.toRingHom)
    rw [← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul]
  have hpoly_min := localPolynomial_eq_of_isMinimal_eq (R := R₂)
    (W₁ := W₁.map eK.toRingHom) (W₂ := W₂) (C := C₂ * (C₁.map eK.toRingHom)⁻¹)
    (hE := hW₁_ell) (hW₁ := hW₁_map_min) hW₂_eq
  have : IsLocalHom eR.toRingHom :=
    ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      exact isUnit_iff_exists_inv.mpr ⟨eR.symm (u⁻¹ : R₂ˣ),
        eR.injective (by simp [hu])⟩⟩
  set eκ : ResidueField R₁ ≃+* ResidueField R₂ := ResidueField.mapEquiv eR
  have hq : Nat.card (ResidueField R₂) = Nat.card (ResidueField R₁) :=
    Nat.card_congr eκ.symm.toEquiv
  have hIM : integralModel R₂ (W₁.map eK.toRingHom) = (integralModel R₁ W₁).map eR.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
    change (integralModel R₂ (W₁.map eK.toRingHom))⁄K₂ =
      ((integralModel R₁ W₁).map eR.toRingHom).map (algebraMap R₂ K₂)
    rw [baseChange_integralModel_eq, WeierstrassCurve.map_map]
    conv_lhs => rw [← baseChange_integralModel_eq R₁ W₁]
    change ((integralModel R₁ W₁).map (algebraMap R₁ K₁)).map eK.toRingHom = _
    rw [WeierstrassCurve.map_map]
    congr 1
    ext r
    exact hcomm r
  have hred : (W₁.map eK.toRingHom).reduction R₂ = (W₁.reduction R₁).map eκ.toRingHom := by
    simp only [reduction, hIM, WeierstrassCurve.map_map]
    rfl
  have hcard : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
      Nat.card (W₁.reduction R₁).toAffine.Point := by
    rw [hred]
    refine Nat.card_congr
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ.symm x) (eκ.symm y) <| by
              have hx : eκ.toRingHom (eκ.symm x) = x := eκ.apply_symm_apply x
              have hy : eκ.toRingHom (eκ.symm y) = y := eκ.apply_symm_apply y
              rw [← hx, ← hy] at h
              exact (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective (eκ.symm x) (eκ.symm y)).mp h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ x) (eκ y) <|
              (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective x y).mpr h
        left_inv := fun P => by cases P <;> simp [eκ.apply_symm_apply]
        right_inv := fun P => by cases P <;> simp [eκ.symm_apply_apply] }
  have hgood : (W₁.map eK.toRingHom).HasGoodReduction R₂ ↔ W₁.HasGoodReduction R₁ := by
    simp only [hasGoodReduction_iff, hW₁_map_min, hW₁_min, true_and, WeierstrassCurve.map_Δ, hval]
  have hmult : (W₁.map eK.toRingHom).HasMultiplicativeReduction R₂ ↔
      W₁.HasMultiplicativeReduction R₁ := by
    simp only [hasMultiplicativeReduction_iff, hW₁_map_min, hW₁_min, true_and,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, hval]
  have hsplit : (W₁.map eK.toRingHom).HasSplitMultiplicativeReduction R₂ ↔
      W₁.HasSplitMultiplicativeReduction R₁ := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : Polynomial.map (algebraMap R₂ (ResidueField R₂))
        (Polynomial.C (integralModel R₂ (W₁.map eK.toRingHom)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((integralModel R₂ (W₁.map eK.toRingHom)).a₁ *
            (integralModel R₂ (W₁.map eK.toRingHom)).c₄) * Polynomial.X -
          Polynomial.C (54 * (integralModel R₂ (W₁.map eK.toRingHom)).b₆ -
            3 * (integralModel R₂ (W₁.map eK.toRingHom)).b₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).b₄ +
            (integralModel R₂ (W₁.map eK.toRingHom)).a₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).c₄)) =
        Polynomial.map eκ.toRingHom (Polynomial.map (algebraMap R₁ (ResidueField R₁))
          (Polynomial.C (integralModel R₁ W₁).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((integralModel R₁ W₁).a₁ * (integralModel R₁ W₁).c₄) * Polynomial.X -
            Polynomial.C (54 * (integralModel R₁ W₁).b₆ -
              3 * (integralModel R₁ W₁).b₂ * (integralModel R₁ W₁).b₄ +
              (integralModel R₁ W₁).a₂ * (integralModel R₁ W₁).c₄))) := by
      have hres1 : algebraMap R₁ (ResidueField R₁) = residue R₁ := rfl
      have hres2 : algebraMap R₂ (ResidueField R₂) = residue R₂ := rfl
      rw [hres1, hres2, Polynomial.map_map, hIM]
      have hcomp : eκ.toRingHom.comp (residue R₁) = (residue R₂).comp eR.toRingHom := by
        ext r; exact ResidueField.map_residue eR.toRingHom r
      rw [hcomp, ← Polynomial.map_map]
      congr 1
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap]
    exact ⟨fun hs => by
      have := hs.map eκ.symm.toRingHom
      have hcomp : eκ.symm.toRingHom.comp eκ.toRingHom = RingHom.id _ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at this,
      fun hs => hs.map eκ.toRingHom⟩
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    unfold WeierstrassCurve.localPolynomial
    rw [← hpoly_min]
    simp only [hgood, hsplit, hmult, hq, hcard]
    rfl
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hq, hpoly]

end EquivInvariance

section NumberFieldAndRat

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum NumberField UniformSpace

/-- A ring isomorphism `e : K₁ ≃+* K₂` of number fields preserves `LFunction`. -/
lemma LFunction_map_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  set eO : 𝓞 K₁ ≃+* 𝓞 K₂ := RingOfIntegers.mapRingEquiv e
  have hcommO : ∀ r : 𝓞 K₁, e (algebraMap (𝓞 K₁) K₁ r) = algebraMap (𝓞 K₂) K₂ (eO r) :=
    fun _ => rfl
  have hcomp_symm : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id (𝓞 K₁) := by ext x; simp
  let eP : IsDedekindDomain.HeightOneSpectrum (𝓞 K₁) ≃
      IsDedekindDomain.HeightOneSpectrum (𝓞 K₂) :=
    { toFun := fun v => IsDedekindDomain.HeightOneSpectrum.comap eO.symm.toRingHom eO.symm.surjective v
      invFun := fun v => IsDedekindDomain.HeightOneSpectrum.comap eO.toRingHom eO.surjective v
      left_inv := fun v => by
        ext x
        change eO.symm (eO x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
        simp
      right_inv := fun v => by
        ext x
        change eO (eO.symm x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
        simp }
  have hv_map : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K₁),
      Ideal.map eO.toRingHom v.asIdeal = (eP v).asIdeal := by
    intro v
    ext y
    constructor
    · intro hy
      have h' : eO.symm y ∈ Ideal.map eO.symm.toRingHom (Ideal.map eO.toRingHom v.asIdeal) :=
        Ideal.mem_map_of_mem _ hy
      rw [Ideal.map_map, hcomp_symm, Ideal.map_id] at h'
      exact h'
    · intro hy
      have hmem : eO.symm y ∈ v.asIdeal := hy
      have := Ideal.mem_map_of_mem eO.toRingHom hmem
      simpa using this
  have hlocal : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K₁),
      ((W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂)).localEulerFactor
          ((eP v).adicCompletionIntegers K₂) =
        (W.baseChange (v.adicCompletion K₁)).localEulerFactor (v.adicCompletionIntegers K₁) := by
    intro v
    set v' := eP v
    have hval : ∀ x : K₁, v'.valuation K₂ (e x) = v.valuation K₁ x :=
      valuation_map_eq eO e hcommO v v' (hv_map v)
    have hval_symm : ∀ y : K₂, v.valuation K₁ (e.symm y) = v'.valuation K₂ y := fun y => by
      have := hval (e.symm y)
      simpa using this.symm
    let f : WithVal (v.valuation K₁) ≃+* WithVal (v'.valuation K₂) :=
      ((WithVal.equiv (v.valuation K₁)).trans e).trans (WithVal.equiv (v'.valuation K₂)).symm
    have hf_val : ∀ x : WithVal (v.valuation K₁), Valued.v (f x) = Valued.v x := fun x =>
      hval (WithVal.equiv (v.valuation K₁) x)
    have hf'_val : ∀ y : WithVal (v'.valuation K₂), Valued.v (f.symm y) = Valued.v y := fun y =>
      hval_symm (WithVal.equiv (v'.valuation K₂) y)
    have hf_cont : Continuous f := by
      refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero,
        (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
      intro γ _
      obtain ⟨r, hr⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
        (.ofClass (Valued.v : Valuation (WithVal (v'.valuation K₂)) _)) γ.1
      have hvr_ne : (Valued.v (f.symm r) : WithZero (Multiplicative ℤ)) ≠ 0 := by
        rw [hf'_val]
        intro h0
        have h0' : (Valued.v : Valuation (WithVal (v'.valuation K₂)) _).restrict r = 0 := by
          rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
          exact h0
        exact γ.ne_zero (hr.symm.trans h0')
      let γ₁ : (MonoidWithZeroHom.ValueGroup₀
          (.ofClass (Valued.v : Valuation (WithVal (v.valuation K₁)) _)))ˣ :=
        Units.mk0 ((Valued.v : Valuation (WithVal (v.valuation K₁)) _).restrict (f.symm r))
          (by simpa [Valuation.restrict_def] using hvr_ne)
      refine ⟨γ₁, trivial, fun x hx => ?_⟩
      change (Valued.v : Valuation (WithVal (v'.valuation K₂)) _).restrict (f x) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding, ← hr,
        MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀, hf_val]
      have hx' : (Valued.v : Valuation (WithVal (v.valuation K₁)) _).restrict x < γ₁.1 := hx
      rw [Valuation.restrict_lt_iff_lt_embedding] at hx'
      simpa [γ₁, Valuation.restrict_def, hf'_val] using hx'
    have hf'_cont : Continuous f.symm := by
      refine continuous_of_continuousAt_zero f.symm.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero,
        (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
      intro γ _
      obtain ⟨r, hr⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
        (.ofClass (Valued.v : Valuation (WithVal (v.valuation K₁)) _)) γ.1
      have hvr_ne : (Valued.v (f r) : WithZero (Multiplicative ℤ)) ≠ 0 := by
        rw [hf_val]
        intro h0
        have h0' : (Valued.v : Valuation (WithVal (v.valuation K₁)) _).restrict r = 0 := by
          rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
          exact h0
        exact γ.ne_zero (hr.symm.trans h0')
      let γ₂ : (MonoidWithZeroHom.ValueGroup₀
          (.ofClass (Valued.v : Valuation (WithVal (v'.valuation K₂)) _)))ˣ :=
        Units.mk0 ((Valued.v : Valuation (WithVal (v'.valuation K₂)) _).restrict (f r))
          (by simpa [Valuation.restrict_def] using hvr_ne)
      refine ⟨γ₂, trivial, fun y hy => ?_⟩
      change (Valued.v : Valuation (WithVal (v.valuation K₁)) _).restrict (f.symm y) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding, ← hr,
        MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀, hf'_val]
      have hy' : (Valued.v : Valuation (WithVal (v'.valuation K₂)) _).restrict y < γ₂.1 := hy
      rw [Valuation.restrict_lt_iff_lt_embedding] at hy'
      simpa [γ₂, Valuation.restrict_def, hf_val] using hy'
    let ec : (v.valuation K₁).Completion ≃+* (v'.valuation K₂).Completion :=
      Completion.mapRingEquiv f hf_cont hf'_cont
    let c₁ := Completion.mapRingHom f.toRingHom hf_cont
    let c₂ := Completion.mapRingHom f.symm.toRingHom hf'_cont
    let ev : v.adicCompletion K₁ ≃+* v'.adicCompletion K₂ :=
      ((adicCompletion.equiv K₁ v).trans ec).trans (adicCompletion.equiv K₂ v').symm
    have hc₁_le : ∀ z : (v.valuation K₁).Completion, Valued.v z ≤ 1 → Valued.v (c₁ z) ≤ 1 := by
      intro z hz
      have hopen : IsOpen {w : (v.valuation K₁).Completion | Valued.v w ≤ 1} :=
        Valued.isOpen_integer ((v.valuation K₁).Completion)
      have hclosed : IsClosed {w : (v'.valuation K₂).Completion | Valued.v w ≤ 1} :=
        Valued.isClosed_integer ((v'.valuation K₂).Completion)
      have hc₁_cont : Continuous c₁ := Completion.continuous_map
      have hmem_cl : z ∈ closure ((↑) '' {x : WithVal (v.valuation K₁) | Valued.v x ≤ 1}) := by
        rw [mem_closure_iff]
        intro U hU hzU
        have hopen' : IsOpen (U ∩ {w : (v.valuation K₁).Completion | Valued.v w ≤ 1}) :=
          hU.inter hopen
        obtain ⟨x, hxU, hxv⟩ := Completion.denseRange_coe.exists_mem_open hopen' ⟨z, hzU, hz⟩
        refine ⟨(x : (v.valuation K₁).Completion), hxU, x, ?_, rfl⟩
        simpa [Valued.valuedCompletion_apply] using hxv
      have hsub : (↑) '' {x : WithVal (v.valuation K₁) | Valued.v x ≤ 1} ⊆
          c₁ ⁻¹' {w : (v'.valuation K₂).Completion | Valued.v w ≤ 1} := by
        rintro _ ⟨x, hx, rfl⟩
        show Valued.v (c₁ (x : (v.valuation K₁).Completion)) ≤ 1
        rw [show c₁ (x : (v.valuation K₁).Completion) = (f x : (v'.valuation K₂).Completion) from
          Completion.mapRingHom_coe hf_cont x, Valued.valuedCompletion_apply, hf_val]
        exact hx
      exact (hclosed.preimage hc₁_cont).closure_subset_iff.mpr hsub hmem_cl
    have hc₂_le : ∀ z : (v'.valuation K₂).Completion, Valued.v z ≤ 1 → Valued.v (c₂ z) ≤ 1 := by
      intro z hz
      have hopen : IsOpen {w : (v'.valuation K₂).Completion | Valued.v w ≤ 1} :=
        Valued.isOpen_integer ((v'.valuation K₂).Completion)
      have hclosed : IsClosed {w : (v.valuation K₁).Completion | Valued.v w ≤ 1} :=
        Valued.isClosed_integer ((v.valuation K₁).Completion)
      have hc₂_cont : Continuous c₂ := Completion.continuous_map
      have hmem_cl : z ∈ closure ((↑) '' {y : WithVal (v'.valuation K₂) | Valued.v y ≤ 1}) := by
        rw [mem_closure_iff]
        intro U hU hzU
        have hopen' : IsOpen (U ∩ {w : (v'.valuation K₂).Completion | Valued.v w ≤ 1}) :=
          hU.inter hopen
        obtain ⟨y, hyU, hyv⟩ := Completion.denseRange_coe.exists_mem_open hopen' ⟨z, hzU, hz⟩
        refine ⟨(y : (v'.valuation K₂).Completion), hyU, y, ?_, rfl⟩
        simpa [Valued.valuedCompletion_apply] using hyv
      have hsub : (↑) '' {y : WithVal (v'.valuation K₂) | Valued.v y ≤ 1} ⊆
          c₂ ⁻¹' {w : (v.valuation K₁).Completion | Valued.v w ≤ 1} := by
        rintro _ ⟨y, hy, rfl⟩
        show Valued.v (c₂ (y : (v'.valuation K₂).Completion)) ≤ 1
        rw [show c₂ (y : (v'.valuation K₂).Completion) = (f.symm y : (v.valuation K₁).Completion) from
          Completion.mapRingHom_coe hf'_cont y, Valued.valuedCompletion_apply, hf'_val]
        exact hy
      exact (hclosed.preimage hc₂_cont).closure_subset_iff.mpr hsub hmem_cl
    let eR : v.adicCompletionIntegers K₁ ≃+* v'.adicCompletionIntegers K₂ :=
      { toFun := fun x => ⟨ev x.1, hc₁_le x.1.toCompletion x.2⟩
        invFun := fun y => ⟨ev.symm y.1, hc₂_le y.1.toCompletion y.2⟩
        left_inv := fun x => Subtype.ext (ev.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (ev.apply_symm_apply y.1)
        map_mul' := fun a b => Subtype.ext (map_mul ev a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add ev a.1 b.1) }
    have hcomm_v : ∀ r : v.adicCompletionIntegers K₁,
        ev (algebraMap (v.adicCompletionIntegers K₁) (v.adicCompletion K₁) r) =
          algebraMap (v'.adicCompletionIntegers K₂) (v'.adicCompletion K₂) (eR r) :=
      fun _ => rfl
    have hbc_eq : (W.map e.toRingHom).baseChange (v'.adicCompletion K₂) =
        (W.baseChange (v.adicCompletion K₁)).map ev.toRingHom := by
      change (W.map e.toRingHom).map (algebraMap K₂ (v'.adicCompletion K₂)) =
        (W.map (algebraMap K₁ (v.adicCompletion K₁))).map ev.toRingHom
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1
      apply RingHom.ext
      intro x
      change algebraMap K₂ (v'.adicCompletion K₂) (e x) =
        ev (algebraMap K₁ (v.adicCompletion K₁) x)
      apply (adicCompletion.equiv K₂ v').injective
      change (((WithVal.equiv (v'.valuation K₂)).symm (e x)) : (v'.valuation K₂).Completion) =
        c₁ (((WithVal.equiv (v.valuation K₁)).symm x) : (v.valuation K₁).Completion)
      exact (Completion.mapRingHom_coe (f := f.toRingHom) hf_cont
        ((WithVal.equiv (v.valuation K₁)).symm x)).symm
    have hEll_v : (W.baseChange (v.adicCompletion K₁)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (W.isElliptic_iff.mp hE).map _
    rw [hbc_eq]
    exact localEulerFactor_map_eq eR ev hcomm_v (W.baseChange (v.adicCompletion K₁)) (hE := hEll_v)
  let _ : UniformSpace (ArithmeticFunction ℤ) :=
    let _ : UniformSpace ℤ := ⊥
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  rw [← eP.tprod_eq]
  congr 1
  funext v
  exact hlocal v

/-- `WeierstrassCurve.LFunction` is invariant under admissible `VariableChange` over any number field. -/
lemma LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [hW : W.IsElliptic] (C : WeierstrassCurve.VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  set R := p.adicCompletionIntegers K
  set L := p.adicCompletion K
  set Wp := W.baseChange L
  set Cp := C.map (algebraMap K L)
  have hWp_ell : Wp.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, show Wp = W.map (algebraMap K L) from rfl,
      WeierstrassCurve.map_Δ]
    exact (W.isElliptic_iff.mp hW).map _
  have hCWp : (C • W).baseChange L = Cp • Wp := by
    change (C • W).map (algebraMap K L) = Cp • (W.map (algebraMap K L))
    rw [← WeierstrassCurve.map_variableChange]
  set C₁ := (Wp.exists_isMinimal R).choose
  set C₂ := ((Cp • Wp).exists_isMinimal R).choose
  set W₁ := Wp.minimal R
  set W₂ := (Cp • Wp).minimal R
  have hW₁_ell : W₁.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, show W₁ = C₁ • Wp from rfl,
      WeierstrassCurve.variableChange_Δ]
    exact ((Units.isUnit _).pow 12).mul (Wp.isElliptic_iff.mp hWp_ell)
  have hW₂_eq : W₂ = (C₂ * Cp * C₁⁻¹) • W₁ := by
    change C₂ • (Cp • Wp) = (C₂ * Cp * C₁⁻¹) • (C₁ • Wp)
    rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul]
  have hpoly_min := localPolynomial_eq_of_isMinimal_eq (R := R) (K := L)
    (W₁ := W₁) (W₂ := W₂) (C := C₂ * Cp * C₁⁻¹) (hE := hW₁_ell) hW₂_eq
  have hpoly : (Cp • Wp).localPolynomial R = Wp.localPolynomial R := by
    unfold WeierstrassCurve.localPolynomial
    exact hpoly_min.symm
  rw [hCWp]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hpoly]

lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) = Fintype.card (IsLocalRing.ResidueField R) :=
      Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun _ ↦
    isMultiplicative_localEulerFactor _

lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

lemma eq_of_multiplicative_of_prime_pow {c g : ℕ → ℂ}
    (hc1 : c 1 = 1) (hg1 : g 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → c (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = g n := by
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa using hc1.trans hg1.symm
    | succ k => exact hpow p hp (k + 1) (Nat.succ_pos k)
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmul a b hcop, iha (by omega), ihb (by omega)]

lemma hasAnalyticContinuation_of_qExpansion (E : WeierstrassCurve ℚ)
    (N : ℕ) (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨ModularForm.L (two_pos : (0 : ℤ) < 2) f,
    fun z ↦ (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt z, fun s hs ↦ ?_⟩
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term (fun n : ℕ ↦ (E.LFunction n : ℂ)) s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← he] at h
  exact h.tsum_eq.symm

lemma cuspForm_of_model (E E' : WeierstrassCurve ℚ) (hL_eq : E'.LFunction = E.LFunction)
    (N : ℕ) (_hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (hfmul : ∀ m n : ℕ, m.Coprime n →
      (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
        (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (hfpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E'.LFunction (p ^ k) : ℂ)) :
    ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  have hEmul : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  refine eq_of_multiplicative_of_prime_pow hf1
    (by exact_mod_cast hEmul.map_one)
    hfmul
    (fun m n hmn ↦ by
      have hm := hEmul.map_mul_of_coprime hmn
      exact_mod_cast hm)
    (fun p hp k hk ↦ ?_)
  have hpk := hfpow p hp k hk
  rwa [hL_eq] at hpk

lemma rat_continuation_of_modularity (hsemi : H2) (hnonsemi : H3)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s := by
  by_cases hs : ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)
  · obtain ⟨C, W, hCE, hss⟩ := hs
    have hΔQ : (W.baseChange ℚ).Δ ≠ 0 := by
      rw [← hCE]
      exact (C • E).isUnit_Δ.ne_zero
    have hΔZ : W.Δ ≠ 0 := by
      intro hz
      apply hΔQ
      change (W.map (algebraMap ℤ ℚ)).Δ ≠ 0 at hΔQ
      rw [WeierstrassCurve.map_Δ, hz, map_zero] at hΔQ
      exact False.elim (hΔQ rfl)
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hsemi W hΔZ hss
    have hL_eq : (W.baseChange ℚ).LFunction = E.LFunction := by
      rw [← hCE]
      exact LFunction_variableChange E C
    exact hasAnalyticContinuation_of_qExpansion E N hN f
      (cuspForm_of_model E (W.baseChange ℚ) hL_eq N hN f hf1 hfmul hfpow)
  · obtain ⟨C₁, A, B, hAB, hmodel⟩ := exists_short_integral_model E
    let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    have hns : ¬ ∃ (C₂ : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
        C₂ • E' = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ) := by
      rintro ⟨C₂, W, hC₂, hss⟩
      refine hs ⟨C₂ * C₁, W, ?_, hss⟩
      rw [mul_smul, hmodel]
      exact hC₂
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hnonsemi A B hAB hns
    have hL_eq : E'.LFunction = E.LFunction := by
      have h1 : (C₁ • E).LFunction = E.LFunction := LFunction_variableChange E C₁
      rwa [hmodel] at h1
    exact hasAnalyticContinuation_of_qExpansion E N hN f
      (cuspForm_of_model E E' hL_eq N hN f hf1 hfmul hfpow)

lemma analyticOnNhd_LSeries_of_summable {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K)
    (h : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s) :
    AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (W.LFunction n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    exact h y (by simpa using hy)
  intro s hs
  exact LSeries_analyticOnNhd _ s (lt_of_le_of_lt habs (by exact_mod_cast hs))

end NumberFieldAndRat

theorem main : H1 → H2 → H3 → H4 → type_of% @HasseWeil.exists_hasAnalyticContinuation := by
  intro hconv hsemi hnonsemi hhigher K _ _ E hE
  let eFin : K ≃ (Fin (Module.finrank ℚ K) → ℚ) := (Module.finBasis ℚ K).equivFun.toEquiv
  have : Small.{0} K := small_of_injective eFin.injective
  let K₀ : Type := Shrink.{0} K
  let eEq : K ≃ K₀ := equivShrink K
  let _ : Field K₀ := eEq.symm.field
  let e : K ≃+* K₀ :=
    { toEquiv := eEq
      map_mul' := fun x y => by
        show eEq (x * y) = eEq (eEq.symm (eEq x) * eEq.symm (eEq y))
        simp
      map_add' := fun x y => by
        show eEq (x + y) = eEq (eEq.symm (eEq x) + eEq.symm (eEq y))
        simp }
  let _ : NumberField K₀ := NumberField.of_ringEquiv K K₀ e
  let E₀ : WeierstrassCurve K₀ := E.map e.toRingHom
  have hE₀ : E₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, show E₀ = E.map e.toRingHom from rfl,
      WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.toRingHom
  have hL_eq : E₀.LFunction = E.LFunction := LFunction_map_eq e E
  have hSer_eq : E₀.LSeries = E.LSeries := by
    funext s
    simp only [WeierstrassCurve.LSeries, hL_eq]
  obtain ⟨L, hL_an, hL_gt2⟩ :
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E₀.LSeries s := by
    by_cases hdeg : Module.finrank ℚ K₀ = 1
    · let fℚ : ℚ →ₗ[ℚ] K₀ := Algebra.linearMap ℚ K₀
      have hfℚ_inj : Function.Injective fℚ := (algebraMap ℚ K₀).injective
      have hdim : Module.finrank ℚ ℚ = Module.finrank ℚ K₀ := by
        rw [Module.finrank_self, hdeg]
      have hfℚ_bij : Function.Bijective (algebraMap ℚ K₀) :=
        ⟨hfℚ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfℚ_inj⟩
      let eℚ : ℚ ≃+* K₀ := RingEquiv.ofBijective (algebraMap ℚ K₀) hfℚ_bij
      let Eℚ : WeierstrassCurve ℚ := E₀.map eℚ.symm.toRingHom
      have hEℚ : Eℚ.IsElliptic := by
        rw [WeierstrassCurve.isElliptic_iff, show Eℚ = E₀.map eℚ.symm.toRingHom from rfl,
          WeierstrassCurve.map_Δ]
        exact (E₀.isElliptic_iff.mp hE₀).map eℚ.symm.toRingHom
      have hLℚ_eq : Eℚ.LFunction = E₀.LFunction := LFunction_map_eq eℚ.symm E₀
      obtain ⟨L, hLa, hLs⟩ := rat_continuation_of_modularity hsemi hnonsemi Eℚ
      refine ⟨L, hLa, fun s hs => ?_⟩
      rw [hLs s hs]
      simp only [WeierstrassCurve.LSeries, hLℚ_eq]
    · have hpos : 0 < Module.finrank ℚ K₀ := Module.finrank_pos
      exact hhigher K₀ (by omega) E₀
  have hAnE : AnalyticOnNhd ℂ E.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} := by
    rw [← hSer_eq]
    exact analyticOnNhd_LSeries_of_summable E₀ (hconv K₀ E₀)
  refine ⟨L, hL_an, fun s hs => ?_⟩
  let U : Set ℂ := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2)).isPreconnected
  have hL_U : AnalyticOnNhd ℂ L U := fun z _ => hL_an z
  have hmem3 : (3 : ℂ) ∈ U := by
    change (3 / 2 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : L =ᶠ[𝓝 (3 : ℂ)] E.LSeries := by
    have hgt2_open : IsOpen {z : ℂ | (2 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h3_gt2 : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by
      change (2 : ℝ) < (3 : ℂ).re
      norm_num
    filter_upwards [hgt2_open.mem_nhds h3_gt2] with z hz
    rw [hL_gt2 z hz, hSer_eq]
  exact hL_U.eqOn_of_preconnected_of_eventuallyEq hAnE hU_conn hmem3 hev hs

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3
