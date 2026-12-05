import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1
import Mathlib

/-! Absolute convergence at `s = 3` from the trivial point count: the local Euler factors,
the bound `|a_p| ≤ p`, the recurrence bound, and the divisor-sum comparison. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1

/-- The local Euler factors of the L-function. At good reduction the coefficient at `p`
is `p + 1` minus the number of points of an elliptic curve over a field with `p` elements,
and the prime-power coefficients follow the recurrence of `1 - a_p T + p T^2`. At bad
reduction the local factor is `1 - a_p T` with `|a_p| ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- Trivial point count: a Weierstrass curve over a field with `q` elements has between
`1` and `2 q + 1` points, so `|q + 1 - #W| ≤ q`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F),
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ Nat.card F

/-- When `|a| ≤ q` and `1 ≤ q`, both roots of `T^2 - a T + q` have absolute value at most
`q`, so the recurrence `x (k + 2) = a x (k + 1) - q x k` started at `1, a` satisfies
`|x k| ≤ (k + 1) q^k`. -/
def H3 : Prop :=
  ∀ (a q : ℝ) (x : ℕ → ℝ), 1 ≤ q → |a| ≤ q → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) →
    ∀ k : ℕ, |x k| ≤ (k + 1) * q ^ k

/-- A multiplicative function bounded by `(k + 1) p^k` at every prime power is bounded by
the divisor count times `n`, and its Dirichlet series converges absolutely at `3`. -/
def H4 : Prop :=
  ∀ f : ArithmeticFunction ℤ, f.IsMultiplicative →
    (∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k) →
    LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) 3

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


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1.H2 := by
  intro hloc hcount hrec hsum E _
  have hm : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  apply hsum E.LFunction hm
  intro p k hp
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases hloc E p hp with ⟨F, _, _, W, _, hcard, ha, hrecur⟩ | ⟨hgeom, hbad⟩
  · have hap : |(E.LFunction p : ℝ)| ≤ p := by
      have h := hcount F W
      rw [hcard] at h
      rw [ha]
      push_cast
      exact h
    refine hrec (E.LFunction p : ℝ) p (fun j ↦ (E.LFunction (p ^ j) : ℝ)) hq hap
      (by simp [hm.map_one]) (by simp) ?_ k
    intro j
    rw [hrecur j]
    push_cast
    ring
  · have hp1 : |(E.LFunction p : ℝ)| ≤ 1 := by exact_mod_cast hbad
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
    have hs : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hq
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc |(E.LFunction (p ^ k) : ℝ)| ≤ 1 := hk
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ((k : ℝ) + 1) * (p : ℝ) ^ k := mul_le_mul hk1 hs zero_le_one (by linarith)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
