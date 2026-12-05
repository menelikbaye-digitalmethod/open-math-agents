import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3
-- Credit: @jwiedeman

/-!
Split by analytic order, separating what the literature proves from what is open.

The existence of the Taylor order `a` of `ModularForm.L f` at `1` is proved here
unconditionally (the matched coefficient at one is `E.LFunction 1 = 1`), so no hypothesis
has to produce it.  The arithmetic side is summarised by `H1`: integers `r c m` with
`|E(ℚ)/2E(ℚ)| = 2^r * |E(ℚ)[2]|` (Mordell–Weil) and `|Sha[2^(n+1)]| = 2^c * |Sha[2^n]|`
for `n ≥ m` (cofinite type of `Sha[2^∞]`); it does not mention any modular form.

The comparison is then exactly `r + c = a`, and it is split by the value of `a`:

* `H2`: `a = 0` (`L(E,1) ≠ 0`) — Kolyvagin, with Gross–Zagier and
  Bump–Friedberg–Hoffstein / Murty–Murty: rank `0` and `Sha` finite.
* `H3`: `a = 1` — Gross–Zagier and Kolyvagin: rank `1` and `Sha` finite.
* `H4`: `a ≥ 2` — the open range.

`H2` and `H3` are theorems in the literature; all of the open content sits in `H4`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4

-- Euler-factor multiplicativity argument from reduction PRs 116964 / 123310.
lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hconst
  · have hinf : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hzero]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))
  exact hmul.1

open Filter in
theorem cuspL_nonzero_of_first (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (h₁ : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f ≠ 0 := by
  let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hs (s : ℂ) (hs : 2 < s.re) :
      HasSum (LSeries.term c s) (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    convert h using 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  intro hzero
  have hs3 : LSeriesSummable c (3 : ℂ) := (hs 3 (by norm_num)).summable
  have hlt : LSeries.abscissaOfAbsConv c < ⊤ :=
    lt_of_le_of_lt hs3.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    change LSeries c x = 0
    rw [show LSeries c x = ModularForm.L (two_pos : (0 : ℤ) < 2) f x from
      (hs x (by simpa using hx)).tsum_eq, hzero]
    rfl
  exact h₁ (((LSeries_eventually_eq_zero_iff'.mp hev).resolve_right hlt.ne) 1 one_ne_zero)

theorem first_nonzero_derivative {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j f 1 = 0) ∧ iteratedDeriv a f 1 ≠ 0 := by
  have hfin : analyticOrderAt f 1 ≠ ⊤ :=
    fun h ↦ hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hf.analyticAt).mp h)
  exact ⟨analyticOrderNatAt f 1,
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.analyticAt 1)).mp
      (Nat.cast_analyticOrderNatAt hfin).symm⟩

/-- Arithmetic structure only, no modular form: Mordell–Weil gives
`|E(ℚ)/2E(ℚ)| = 2^r * |E(ℚ)[2]|`, and cofinite type of `Sha[2^∞]` gives the eventually
exact growth `|Sha[2^(n+1)]| = 2^c * |Sha[2^n]|`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ r c m : ℕ, 0 < T ∧ D = 2 ^ r * T ∧ ∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n

/-- Analytic order zero (Kolyvagin): if `L(E,1) ≠ 0` then the rank is zero and the
2-primary part of `Sha` has corank zero. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → r + c = 0

/-- Analytic order one (Gross–Zagier and Kolyvagin): if `L(E,1) = 0` and `L'(E,1) ≠ 0`
then rank plus 2-primary `Sha` corank is one. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → r + c = 1

/-- Analytic order at least two: the open range. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
        (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) → r + c = a

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro growth zero one high E hE N hN f hc
  dsimp only
  obtain ⟨r, c, m, hT, hD, tail⟩ := growth E
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have hnonzero : ModularForm.L (two_pos : (0 : ℤ) < 2) f ≠ 0 := by
    apply cuspL_nonzero_of_first N f
    rw [hc 1 (by decide), LFunction_apply_one]
    norm_num
  obtain ⟨a, hvan, hne⟩ := first_nonzero_derivative hdiff hnonzero
  have horder : r + c = a := by
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · exact zero E N f hc (by simpa using hne) r c m hT hD tail
      · exact one E N f hc (by simpa using hvan 0 (by decide))
          (by simpa using hne) r c m hT hD tail
    · exact high E N f hc a ha hvan hne r c m hT hD tail
  refine ⟨a, hvan, hne,
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.window_of_rate
      (hD.symm ▸ Nat.mul_pos (by positivity) hT) (Nat.mul_pos (by positivity) hT) tail ?_⟩
  rw [hD, ← horder, pow_add]
  ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4
