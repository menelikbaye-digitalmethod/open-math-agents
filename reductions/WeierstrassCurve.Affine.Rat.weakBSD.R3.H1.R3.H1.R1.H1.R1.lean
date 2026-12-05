import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib

/-! Split the divisor-weighted coefficient bound into the local Euler data with Hasse's
bound, the second-order recurrence bound, and the multiplicative assembly. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1

/-- Local Euler data at each prime. At good reduction the prime-power coefficients follow
the recurrence of `1 - a_p T + p T^2`, and Hasse's bound gives `|a_p| ≤ 2 √p`. At bad
reduction the local factor is `1 - a_p T` with `|a_p| ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    ((∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∧
      |(E.LFunction p : ℝ)| ≤ 2 * Real.sqrt p) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- A second-order recurrence `x (k + 2) = a x (k + 1) - s² x k` with `|a| ≤ 2 s`
started at `1, a` satisfies `|x k| ≤ (k + 1) s^k`. -/
def H2 : Prop :=
  ∀ (a s : ℝ) (x : ℕ → ℝ), 0 ≤ s → |a| ≤ 2 * s → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - s ^ 2 * x k) →
    ∀ k : ℕ, |x k| ≤ (k + 1) * s ^ k

/-- A multiplicative function bounded by `(k + 1) √p^k` at every prime power is bounded
by the number of divisors times `√n`. -/
def H3 : Prop :=
  ∀ f : ArithmeticFunction ℤ, f.IsMultiplicative →
    (∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * Real.sqrt p ^ k) →
    ∀ n : ℕ, 0 < n →
      |(f n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)

-- Multiplicativity of the global coefficients: lemmas adapted from the merged reduction
-- reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean.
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
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
    isMultiplicative_localEulerFactor _


theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H1 := by
  intro hloc hrec hmul E _ n hn
  have hm : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  have hpp : ∀ p k : ℕ, p.Prime →
      |(E.LFunction (p ^ k) : ℝ)| ≤ (k + 1) * Real.sqrt p ^ k := by
    intro p k hp
    rcases hloc E p hp with ⟨hrecur, hhasse⟩ | ⟨hgeom, hbad⟩
    · refine hrec (E.LFunction p : ℝ) (Real.sqrt p) (fun j ↦ (E.LFunction (p ^ j) : ℝ))
        (Real.sqrt_nonneg _) hhasse (by simp [hm.map_one]) (by simp) ?_ k
      intro j
      rw [hrecur j, Real.sq_sqrt (Nat.cast_nonneg p)]
      push_cast
      ring
    · have hone : (1 : ℝ) ≤ Real.sqrt p := by
        rw [Real.one_le_sqrt]
        exact_mod_cast hp.one_lt.le
      have hp1 : |(E.LFunction p : ℝ)| ≤ 1 := by exact_mod_cast hbad
      have hk : |(E.LFunction (p ^ k) : ℝ)| ≤ 1 := by
        induction k with
        | zero => simp [hm.map_one]
        | succ j ih =>
          rw [hgeom j]
          push_cast
          rw [abs_mul]
          calc |(E.LFunction p : ℝ)| * |(E.LFunction (p ^ j) : ℝ)| ≤ 1 * 1 :=
                mul_le_mul hp1 ih (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      have hs : (1 : ℝ) ≤ Real.sqrt p ^ k := one_le_pow₀ hone
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      calc |(E.LFunction (p ^ k) : ℝ)| ≤ 1 := hk
        _ = 1 * 1 := (one_mul 1).symm
        _ ≤ ((k : ℝ) + 1) * Real.sqrt p ^ k := mul_le_mul hk1 hs zero_le_one (by linarith)
  rw [Complex.norm_intCast]
  exact hmul E.LFunction hm hpp n hn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
