import OMAStatements.S_arxiv_1912_01829
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Data.List.FinRange
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
Independent Lean formalization of E. N. Stucky's published proof of
parity unimodality for rational q-Catalan polynomials (Theorem 1.2, k = 0).
This is not a new mathematical result.

Stucky, arXiv:1812.04578v3; refereed SIAM J. Discrete Math. 35 (2021),
2049-2069, DOI 10.1137/20M1370112. The prior proof is acknowledged in
Xin and Zhong, arXiv:1912.01829, footnote 1; DOI 10.37236/8870.

The proof constructs the explicit Dunkl action, proves a finite symmetric
complete-intersection presentation, identifies the Hilbert character,
and applies finite-dimensional sl2 weight inequalities. The coefficient
construction follows Gorsky, DOI 10.1007/s00029-012-0096-0 (refereed), and
Etingof-Ma, arXiv:1001.0432, Section 3.16 (lecture notes/preprint).

Uses: generic local-depth and weighted Hilbert lemmas from
proofs/arxiv-2502.06032.lean, @PrimordialAA, merged PR #52063,
commit c1ae94d7c10f5b6f5951098c6e86de7e96e40a42 (Apache-2.0).
The target-specific construction is independently written by d8.
General parameter-sequence strategy also informed by @Jakeybakeypants,
merged PR #2104. Target formalization: @jarrettbranch, PR #68245.
-/



namespace StuckyFormalization

open Polynomial

def Unimodal (p : ℚ[X]) : Prop :=
  ∃ k : ℕ, (∀ i < k, p.coeff i ≤ p.coeff (i + 1)) ∧
    ∀ i, k ≤ i → p.coeff (i + 1) ≤ p.coeff i

lemma coeff_one_add_X_mul_zero (p : ℚ[X]) :
    ((1 + X) * p).coeff 0 = p.coeff 0 := by
  simp [add_mul]

lemma coeff_one_add_X_mul_succ (p : ℚ[X]) (i : ℕ) :
    ((1 + X) * p).coeff (i + 1) = p.coeff (i + 1) + p.coeff i := by
  simp [add_mul, coeff_X_mul]


end StuckyFormalization


namespace StuckyFormalization

open LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [AddCommGroup M] [Module ℚ M] [LieRingModule L M] [LieModule ℚ L M]
  [Module.Finite ℚ M]
  {h e f : L} (t : IsSl2Triple h e f)

include t

/-- A negative-weight vector killed by the raising operator vanishes. -/
theorem negative_weight_kernel (μ : ℚ) (hμ : μ < 0) (v : M)
    (hv : ⁅h, v⁆ = μ • v) (he : ⁅e, v⁆ = 0) : v = 0 := by
  by_contra hn
  have P : IsSl2Triple.HasPrimitiveVectorWith t v μ := ⟨hn, hv, he⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have hnonneg : (0 : ℚ) ≤ μ := by rw [hn]; positivity
  linarith

theorem raise_weight (μ : ℚ) (v : M) (hv : ⁅h, v⁆ = μ • v) :
    ⁅h, ⁅e, v⁆⁆ = (μ + 2) • ⁅e, v⁆ := by
  calc
    ⁅h, ⁅e, v⁆⁆ = ⁅⁅h, e⁆, v⁆ + ⁅e, ⁅h, v⁆⁆ := leibniz_lie h e v
    _ = (2 : ℚ) • ⁅e, v⁆ + μ • ⁅e, v⁆ := by
      rw [t.lie_h_e_smul ℚ, smul_lie, hv, lie_smul]
    _ = (μ + 2) • ⁅e, v⁆ := by rw [← add_smul, add_comm]

abbrev WeightSpace (h : L) (μ : ℚ) :=
  (toEnd ℚ L M h).eigenspace μ

noncomputable def raisingMap (t : IsSl2Triple h e f) (μ : ℚ) :
    WeightSpace (M := M) h μ →ₗ[ℚ] WeightSpace (M := M) h (μ + 2) where
  toFun v := ⟨⁅e, v.1⁆, by
    rw [Module.End.mem_eigenspace_iff]
    exact raise_weight t μ v.1 (Module.End.mem_eigenspace_iff.mp v.2)⟩
  map_add' v w := by apply Subtype.ext; exact lie_add e v.1 w.1
  map_smul' a v := by apply Subtype.ext; exact lie_smul a e v.1

theorem raisingMap_injective (μ : ℚ) (hμ : μ < 0) :
    Function.Injective (raisingMap (M := M) t μ) := by
  intro v w hvw
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply negative_weight_kernel t μ hμ (v.1 - w.1)
  · have hv : ⁅h, v.1⁆ = μ • v.1 := Module.End.mem_eigenspace_iff.mp v.2
    have hw : ⁅h, w.1⁆ = μ • w.1 := Module.End.mem_eigenspace_iff.mp w.2
    rw [lie_sub, hv, hw, smul_sub]
  · rw [lie_sub, sub_eq_zero]
    exact congr_arg Subtype.val hvw

theorem weight_finrank_le_of_neg (μ : ℚ) (hμ : μ < 0) :
    finrank ℚ (WeightSpace (M := M) h μ) ≤
      finrank ℚ (WeightSpace (M := M) h (μ + 2)) :=
  LinearMap.finrank_le_finrank_of_injective (raisingMap_injective t μ hμ)

/-- The analogous kernel statement for the lowering operator. -/
theorem positive_weight_kernel (μ : ℚ) (hμ : 0 < μ) (v : M)
    (hv : ⁅h, v⁆ = μ • v) (hf : ⁅f, v⁆ = 0) : v = 0 := by
  apply negative_weight_kernel t.symm (-μ) (by linarith) v _ hf
  rw [neg_lie, hv, neg_smul]

theorem lower_weight (μ : ℚ) (v : M) (hv : ⁅h, v⁆ = μ • v) :
    ⁅h, ⁅f, v⁆⁆ = (μ - 2) • ⁅f, v⁆ := by
  calc
    ⁅h, ⁅f, v⁆⁆ = ⁅⁅h, f⁆, v⁆ + ⁅f, ⁅h, v⁆⁆ := leibniz_lie h f v
    _ = -((2 : ℚ) • ⁅f, v⁆) + μ • ⁅f, v⁆ := by
      rw [t.lie_lie_smul_f ℚ, neg_lie, smul_lie, hv, lie_smul]
    _ = (μ - 2) • ⁅f, v⁆ := by rw [← neg_smul, ← add_smul]; congr 1 <;> ring

noncomputable def loweringMap (t : IsSl2Triple h e f) (μ : ℚ) :
    WeightSpace (M := M) h μ →ₗ[ℚ] WeightSpace (M := M) h (μ - 2) where
  toFun v := ⟨⁅f, v.1⁆, by
    rw [Module.End.mem_eigenspace_iff]
    exact lower_weight t μ v.1 (Module.End.mem_eigenspace_iff.mp v.2)⟩
  map_add' v w := by apply Subtype.ext; exact lie_add f v.1 w.1
  map_smul' a v := by apply Subtype.ext; exact lie_smul a f v.1

theorem loweringMap_injective (μ : ℚ) (hμ : 0 < μ) :
    Function.Injective (loweringMap (M := M) t μ) := by
  intro v w hvw
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply positive_weight_kernel t μ hμ (v.1 - w.1)
  · have hv : ⁅h, v.1⁆ = μ • v.1 := Module.End.mem_eigenspace_iff.mp v.2
    have hw : ⁅h, w.1⁆ = μ • w.1 := Module.End.mem_eigenspace_iff.mp w.2
    rw [lie_sub, hv, hw, smul_sub]
  · rw [lie_sub, sub_eq_zero]
    exact congr_arg Subtype.val hvw

theorem weight_finrank_le_of_pos (μ : ℚ) (hμ : 0 < μ) :
    finrank ℚ (WeightSpace (M := M) h μ) ≤
      finrank ℚ (WeightSpace (M := M) h (μ - 2)) :=
  LinearMap.finrank_le_finrank_of_injective (loweringMap_injective t μ hμ)


end StuckyFormalization


namespace StuckyFormalization

open PowerSeries

lemma coeff_X_mul (F : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (X * F) = coeff n F := by
  simpa only [pow_one] using coeff_X_pow_mul F 1 n

lemma coeff_X_mul_zero (F : PowerSeries ℚ) : coeff 0 (X * F) = 0 := by simp

/-- The ordinary binomial recurrence in a form suited to differentiation. -/
lemma choose_recurrence (c : ℚ) (n : ℕ) :
    Ring.choose c (n + 1) * (n + 1) = Ring.choose c n * (c - n) := by
  have h := Ring.choose_smul_choose c (n := n + 1) (k := n) (by omega)
  simpa [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul, mul_comm] using h

/-- The formal binomial series satisfies its first-order differential equation. -/
theorem binomial_ode (c : ℚ) :
    (1 + X) * derivative ℚ (PowerSeries.binomialSeries ℚ c) =
      C c * PowerSeries.binomialSeries ℚ c := by
  ext n
  cases n with
  | zero =>
      rw [add_mul, one_mul, map_add, coeff_X_mul_zero, add_zero,
        coeff_derivative, coeff_C_mul]
      simp [binomialSeries_coeff, Ring.choose_one_right]
  | succ n =>
      simp only [add_mul, one_mul, map_add, coeff_X_mul,
        coeff_derivative, binomialSeries_coeff, smul_eq_mul, mul_one,
        coeff_C_mul]
      have h := choose_recurrence c (n + 1)
      norm_num only [Nat.cast_add, Nat.cast_one] at h ⊢
      linarith

/-- Rescaling commutes with differentiation with the expected chain factor. -/
theorem derivative_rescale (x : ℚ) (F : PowerSeries ℚ) :
    derivative ℚ (rescale x F) = C x * rescale x (derivative ℚ F) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul]
  rw [pow_succ]
  ring


end StuckyFormalization

namespace StuckyFormalization

open PowerSeries Finset

variable {A : Type*} [CommRing A] [Algebra ℚ A]

lemma binomialSeries_pow (c : ℚ) (n : ℕ) :
    PowerSeries.binomialSeries A c ^ n = PowerSeries.binomialSeries A ((n : ℚ) * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← binomialSeries_add]
      congr 1
      push_cast
      ring

lemma rational_binomial_power (a b : ℕ) (ha : 0 < a) :
    PowerSeries.binomialSeries A ((b : ℚ) / a) ^ a = (1 + X) ^ b := by
  rw [binomialSeries_pow]
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have h : (a : ℚ) * ((b : ℚ) / a) = b := by
    field_simp [ha']
  rw [h, binomialSeries_nat]

lemma binomialSeries_map (c : ℚ) :
    map (algebraMap ℚ A) (PowerSeries.binomialSeries ℚ c) = PowerSeries.binomialSeries A c := by
  ext n
  simp [coeff_map, binomialSeries_coeff, Algebra.smul_def]

lemma derivative_map {B : Type*} [CommRing B] (φ : A →+* B) (F : PowerSeries A) :
    derivative B (map φ F) = map φ (derivative A F) := by
  ext n
  simp [coeff_derivative, coeff_map]

lemma binomial_ode_algebra (c : ℚ) :
    (1 + X) * derivative A (PowerSeries.binomialSeries A c) =
      C (algebraMap ℚ A c) * PowerSeries.binomialSeries A c := by
  have h := congr_arg (map (algebraMap ℚ A)) (binomial_ode c)
  simpa only [map_mul, map_add, map_one, map_X, map_C,
    ← derivative_map, binomialSeries_map] using h

lemma derivative_rescale_algebra (x : A) (F : PowerSeries A) :
    derivative A (rescale x F) = C x * rescale x (derivative A F) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul]
  rw [pow_succ]
  ring

/-- The explicit fractional factor used in the singular polynomials. -/
noncomputable def fractionalFactor (c : ℚ) (x : A) : PowerSeries A :=
  rescale (-x) (PowerSeries.binomialSeries A c)

/-- The product defining Dunkl's explicit singular forms before coefficient
    extraction. This is a definition, with no imported existence theorem. -/
noncomputable def singularProduct {ι : Type*} (s : Finset ι) (c : ℚ) (x : ι → A) :
    PowerSeries A := ∏ i ∈ s, fractionalFactor c (x i)

theorem fractionalFactor_power (a b : ℕ) (ha : 0 < a) (x : A) :
    fractionalFactor ((b : ℚ) / a) x ^ a = (1 - C x * X) ^ b := by
  unfold fractionalFactor
  rw [← map_pow, rational_binomial_power a b ha, map_pow, map_add, map_one, rescale_X]
  simp [map_neg, sub_eq_add_neg]

theorem singularProduct_power {ι : Type*} (s : Finset ι)
    (a b : ℕ) (ha : 0 < a) (x : ι → A) :
    singularProduct s ((b : ℚ) / a) x ^ a =
      (∏ i ∈ s, (1 - C (x i) * X)) ^ b := by
  simp only [singularProduct, ← prod_pow, fractionalFactor_power a b ha]


end StuckyFormalization


namespace StuckyFormalization

open PowerSeries

variable {ι : Type*}

/-- Differentiate the multivariate polynomial coefficients while keeping the
    auxiliary series variable fixed. -/
noncomputable def coefficientDeriv (j : ι)
    (F : PowerSeries (MvPolynomial ι ℚ)) : PowerSeries (MvPolynomial ι ℚ) :=
  mk fun n => MvPolynomial.pderiv j (coeff n F)

@[simp] lemma coeff_coefficientDeriv (j : ι)
    (F : PowerSeries (MvPolynomial ι ℚ)) (n : ℕ) :
    coeff n (coefficientDeriv j F) = MvPolynomial.pderiv j (coeff n F) := by
  simp [coefficientDeriv]

lemma coefficientDeriv_add (j : ι) (F G : PowerSeries (MvPolynomial ι ℚ)) :
    coefficientDeriv j (F + G) = coefficientDeriv j F + coefficientDeriv j G := by
  ext n
  simp

lemma coefficientDeriv_mul (j : ι) (F G : PowerSeries (MvPolynomial ι ℚ)) :
    coefficientDeriv j (F * G) =
      coefficientDeriv j F * G + F * coefficientDeriv j G := by
  ext n
  simp only [coeff_coefficientDeriv, map_add, coeff_mul, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]

@[simp] lemma coefficientDeriv_zero (j : ι) : coefficientDeriv j 0 = 0 := by
  ext n
  simp

@[simp] lemma coefficientDeriv_one (j : ι) : coefficientDeriv j 1 = 0 := by
  ext n
  by_cases h : n = 0 <;> simp [coeff_one, h]

@[simp] lemma coefficientDeriv_C (j : ι) (p : MvPolynomial ι ℚ) :
    coefficientDeriv j (C p) = C (MvPolynomial.pderiv j p) := by
  ext n
  by_cases h : n = 0 <;> simp [coeff_C, h]

@[simp] lemma coefficientDeriv_X (j : ι) :
    coefficientDeriv j (X : PowerSeries (MvPolynomial ι ℚ)) = 0 := by
  ext n
  by_cases h : n = 1 <;> simp [coeff_X, h]

theorem coefficientDeriv_prod (j : ι) {κ : Type*} [DecidableEq κ] (s : Finset κ)
    (F : κ → PowerSeries (MvPolynomial ι ℚ)) :
    coefficientDeriv j (∏ k ∈ s, F k) =
      ∑ k ∈ s, coefficientDeriv j (F k) * ∏ l ∈ s.erase k, F l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, coefficientDeriv_mul, ih,
      Finset.sum_insert hk]
    congr 1
    · rw [Finset.erase_insert hk]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hkl : k ≠ l := by intro h; subst l; exact hk hl
      rw [Finset.erase_insert_of_ne hkl, Finset.prod_insert]
      · ring
      · exact fun h => hk (Finset.mem_of_mem_erase h)


end StuckyFormalization

namespace StuckyFormalization

open PowerSeries

variable {ι : Type*} [DecidableEq ι]

lemma choose_derivative_recurrence (c : ℚ) (n : ℕ) :
    Ring.choose c (n + 1) * (n + 1) = c * Ring.choose (c - 1) n := by
  have h := Ring.choose_smul_choose c (n := n + 1) (k := 1) (by omega)
  simpa [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, mul_comm] using h

lemma fractionalFactor_polynomial_coeff (c : ℚ) (i : ι) (n : ℕ) :
    coeff n (fractionalFactor c (MvPolynomial.X i : MvPolynomial ι ℚ)) =
      MvPolynomial.C (Ring.choose c n) * (-MvPolynomial.X i) ^ n := by
  simp [fractionalFactor, coeff_rescale, binomialSeries_coeff, Algebra.smul_def, mul_comm]

theorem partial_fractionalFactor_self (c : ℚ) (i : ι) :
    coefficientDeriv i (fractionalFactor c (MvPolynomial.X i : MvPolynomial ι ℚ)) =
      C (MvPolynomial.C (-c)) * X * fractionalFactor (c - 1) (MvPolynomial.X i) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [fractionalFactor, coeff_coefficientDeriv, mul_assoc,
        coeff_rescale, binomialSeries_coeff, Algebra.smul_def]
  | succ n =>
      rw [coeff_coefficientDeriv, fractionalFactor_polynomial_coeff,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow]
      have hd : MvPolynomial.pderiv i (-MvPolynomial.X i : MvPolynomial ι ℚ) = -1 := by simp
      rw [Nat.add_sub_cancel, hd]
      rw [mul_assoc (C (MvPolynomial.C (-c))), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        fractionalFactor_polynomial_coeff]
      have h : MvPolynomial.C (Ring.choose c (n + 1)) *
          (n + 1 : MvPolynomial ι ℚ) =
          MvPolynomial.C c * MvPolynomial.C (Ring.choose (c - 1) n) := by
        simpa only [map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one] using
          congr_arg (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) (choose_derivative_recurrence c n)
      calc
        _ = -(MvPolynomial.C (Ring.choose c (n + 1)) * ((n : MvPolynomial ι ℚ) + 1)) *
            (-MvPolynomial.X i) ^ n := by push_cast; ring
        _ = _ := by rw [h]; simp only [map_neg]; ring

theorem partial_fractionalFactor_other (c : ℚ) {i j : ι} (hij : i ≠ j) :
    coefficientDeriv j (fractionalFactor c (MvPolynomial.X i : MvPolynomial ι ℚ)) = 0 := by
  ext n
  rw [coeff_coefficientDeriv, fractionalFactor_polynomial_coeff,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow]
  simp [MvPolynomial.pderiv_X_of_ne hij]


end StuckyFormalization

namespace StuckyFormalization

open PowerSeries Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

noncomputable def weightedSeries (w : ι → ℚ) : PowerSeries (MvPolynomial ι ℚ) :=
  ∏ i, fractionalFactor (w i) (MvPolynomial.X i)

def lowerWeight (w : ι → ℚ) (i : ι) : ι → ℚ := Function.update w i (w i - 1)

lemma fractionalFactor_add {A : Type*} [CommRing A] [Algebra ℚ A]
    (c d : ℚ) (x : A) :
    fractionalFactor (c + d) x = fractionalFactor c x * fractionalFactor d x := by
  unfold fractionalFactor
  rw [binomialSeries_add, map_mul]

lemma fractionalFactor_one {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    fractionalFactor 1 x = 1 - C x * X := by
  have h := fractionalFactor_power (A := A) 1 1 (by decide) x
  simpa using h

lemma fractionalFactor_shift {A : Type*} [CommRing A] [Algebra ℚ A] (c : ℚ) (x : A) :
    (1 - C x * X) * fractionalFactor (c - 1) x = fractionalFactor c x := by
  rw [← fractionalFactor_one, ← fractionalFactor_add]
  congr 1
  ring

theorem weightedSeries_lower (w : ι → ℚ) (i : ι) :
    (1 - C (MvPolynomial.X i) * X) * weightedSeries (lowerWeight w i) =
      weightedSeries w := by
  unfold weightedSeries
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  simp only [lowerWeight, Function.update_self]
  have h : (∏ j ∈ univ.erase i, fractionalFactor (Function.update w i (w i - 1) j)
        (MvPolynomial.X j : MvPolynomial ι ℚ)) =
      ∏ j ∈ univ.erase i, fractionalFactor (w j) (MvPolynomial.X j : MvPolynomial ι ℚ) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h, ← mul_assoc, fractionalFactor_shift]

theorem partial_weightedSeries (w : ι → ℚ) (i : ι) :
    coefficientDeriv i (weightedSeries w) =
      C (MvPolynomial.C (-w i)) * X * weightedSeries (lowerWeight w i) := by
  unfold weightedSeries
  rw [coefficientDeriv_prod]
  rw [sum_eq_single i]
  · rw [partial_fractionalFactor_self]
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [lowerWeight, Function.update_self]
    have h : (∏ j ∈ univ.erase i, fractionalFactor (Function.update w i (w i - 1) j)
          (MvPolynomial.X j : MvPolynomial ι ℚ)) =
        ∏ j ∈ univ.erase i, fractionalFactor (w j) (MvPolynomial.X j : MvPolynomial ι ℚ) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [h]
    ring
  · intro j hj hji
    rw [partial_fractionalFactor_other _ hji, zero_mul]
  · simp


end StuckyFormalization

namespace StuckyFormalization

open PowerSeries Finset

lemma binomial_derivative (c : ℚ) :
    derivative ℚ (PowerSeries.binomialSeries ℚ c) = C c * PowerSeries.binomialSeries ℚ (c - 1) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_derivative, binomialSeries_coeff, smul_eq_mul, mul_one, coeff_C_mul]
  exact choose_derivative_recurrence c n

lemma binomial_derivative_algebra {A : Type*} [CommRing A] [Algebra ℚ A] (c : ℚ) :
    derivative A (PowerSeries.binomialSeries A c) = C (algebraMap ℚ A c) * PowerSeries.binomialSeries A (c - 1) := by
  have h := congr_arg (map (algebraMap ℚ A)) (binomial_derivative c)
  simpa only [map_mul, map_C, ← derivative_map, binomialSeries_map] using h

lemma rescale_constant {A : Type*} [CommRing A] (x a : A) :
    rescale x (C a) = C a := by
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0 <;> simp [coeff_rescale, coeff_C, h]

lemma fractionalFactor_derivative {A : Type*} [CommRing A] [Algebra ℚ A] (c : ℚ) (x : A) :
    derivative A (fractionalFactor c x) =
      C (-(algebraMap ℚ A c) * x) * fractionalFactor (c - 1) x := by
  unfold fractionalFactor
  rw [derivative_rescale_algebra, binomial_derivative_algebra,
    map_mul, rescale_constant, ← mul_assoc, ← map_mul]
  congr 2
  ring

lemma series_derivative_prod {A κ : Type*} [CommRing A] [DecidableEq κ]
    (s : Finset κ) (F : κ → PowerSeries A) :
    derivative A (∏ k ∈ s, F k) =
      ∑ k ∈ s, derivative A (F k) * ∏ l ∈ s.erase k, F l := by
  induction s using Finset.induction_on with
  | empty => simp [derivative_one]
  | @insert k s hk ih =>
    rw [prod_insert hk, (derivative A).leibniz, ih, sum_insert hk]
    simp only [smul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [erase_insert hk]
      ring
    · rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      have hkl : k ≠ l := by intro h; subst l; exact hk hl
      rw [erase_insert_of_ne hkl, prod_insert]
      · ring
      · exact fun h => hk (mem_of_mem_erase h)

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem derivative_weightedSeries (w : ι → ℚ) :
    derivative (MvPolynomial ι ℚ) (weightedSeries w) =
      ∑ i, C (MvPolynomial.C (-w i) * MvPolynomial.X i) * weightedSeries (lowerWeight w i) := by
  unfold weightedSeries
  rw [series_derivative_prod]
  apply sum_congr rfl
  intro i hi
  rw [fractionalFactor_derivative]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [lowerWeight, Function.update_self, MvPolynomial.algebraMap_eq, map_neg]
  have h : (∏ j ∈ univ.erase i, fractionalFactor (Function.update w i (w i - 1) j)
        (MvPolynomial.X j : MvPolynomial ι ℚ)) =
      ∏ j ∈ univ.erase i, fractionalFactor (w j) (MvPolynomial.X j : MvPolynomial ι ℚ) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h]
  ring

theorem derivative_constant_weight (c : ℚ) :
    derivative (MvPolynomial ι ℚ) (weightedSeries (fun _ : ι => c)) =
      C (MvPolynomial.C (-c)) *
        ∑ i, C (MvPolynomial.X i) * weightedSeries (lowerWeight (fun _ : ι => c) i) := by
  rw [derivative_weightedSeries, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul]
  ring


end StuckyFormalization


namespace StuckyFormalization

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K]

lemma linear_factor_ne_zero (x : K) : (1 - C x * X : K[X]) ≠ 0 := by
  intro h
  have := congr_arg (fun p : K[X] => p.coeff 0) h
  simpa using this

lemma linear_factor_degree (x : K) : (1 - C x * X : K[X]).natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [coeff_sub, coeff_one, coeff_C_mul, coeff_X, h0, h1, Ne.symm h0, Ne.symm h1]

lemma linear_factor_rootMultiplicity (x z : K) :
    rootMultiplicity z (1 - C x * X) = if x * z = 1 then 1 else 0 := by
  have h0 := linear_factor_ne_zero x
  have hle : rootMultiplicity z (1 - C x * X) ≤ 1 := by
    have h := (natDegree_le_of_dvd (pow_rootMultiplicity_dvd (1 - C x * X) z) h0).trans
      (linear_factor_degree x)
    simpa using h
  by_cases hz : x * z = 1
  · rw [if_pos hz]
    have hroot : IsRoot (1 - C x * X) z := by simp [IsRoot, hz]
    have hpos := (rootMultiplicity_pos h0).mpr hroot
    omega
  · rw [if_neg hz]
    apply rootMultiplicity_eq_zero
    intro hroot
    apply hz
    have heq : 1 - x * z = 0 := by simpa [IsRoot] using hroot
    exact (sub_eq_zero.mp heq).symm

lemma rootMultiplicity_power (P : K[X]) (hP : P ≠ 0) (z : K) (n : ℕ) :
    rootMultiplicity z (P ^ n) = n * rootMultiplicity z P := by
  induction n with
  | zero =>
      rw [pow_zero, Nat.zero_mul]
      simpa only [map_one] using rootMultiplicity_C (1 : K) z
  | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih]
      ring

lemma linear_product_ne_zero {ι : Type*} (s : Finset ι) (x : ι → K) :
    (∏ i ∈ s, (1 - C (x i) * X)) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact linear_factor_ne_zero (x i)

lemma linear_product_rootMultiplicity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → K) (z : K) :
    rootMultiplicity z (∏ i ∈ s, (1 - C (x i) * X)) =
      ∑ i ∈ s, if x i * z = 1 then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
      rw [prod_empty, sum_empty]
      simpa only [map_one] using rootMultiplicity_C (1 : K) z
  | @insert i s hi ih =>
      rw [prod_insert hi, rootMultiplicity_mul
        (mul_ne_zero (linear_factor_ne_zero _) (linear_product_ne_zero _ _)),
        ih, linear_factor_rootMultiplicity, sum_insert hi]

/-- The polynomial power identity forces the common-zero locus of the
    centered singular forms to be the origin. The hypothesis that the
    fractional product truncates will be supplied by the direct series
    recurrence, not by an unformalized representation-theoretic theorem. -/
theorem centered_power_obstruction [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (x : ι → K) (F : K[X])
    (hc : (Fintype.card ι).Coprime b)
    (hcenter : ∑ i, x i = 0)
    (hpower : F ^ Fintype.card ι = (∏ i, (1 - C (x i) * X)) ^ b) :
    ∀ i, x i = 0 := by
  intro i
  by_contra hxi
  have ha : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hP := linear_product_ne_zero (univ : Finset ι) x
  have hF : F ≠ 0 := by
    intro h
    rw [h, zero_pow ha.ne'] at hpower
    exact (pow_ne_zero b hP) hpower.symm
  let s : Finset ι := univ.filter (fun j => x j = x i)
  have hmul (j : ι) : x j * (x i)⁻¹ = 1 ↔ x j = x i := by
    constructor
    · intro h
      apply mul_right_cancel₀ (inv_ne_zero hxi)
      rw [h, mul_inv_cancel₀ hxi]
    · intro h
      rw [h, mul_inv_cancel₀ hxi]
  have hcount : rootMultiplicity (x i)⁻¹ (∏ j, (1 - C (x j) * X)) = s.card := by
    rw [linear_product_rootMultiplicity]
    simp only [hmul]
    simp only [sum_boole, Nat.cast_id, s]
  have heq := congr_arg (rootMultiplicity (x i)⁻¹) hpower
  rw [rootMultiplicity_power F hF, rootMultiplicity_power _ hP, hcount] at heq
  have hdiv : Fintype.card ι ∣ s.card := by
    apply hc.dvd_of_dvd_mul_left
    rw [← heq]
    exact dvd_mul_right _ _
  have hpos : 0 < s.card := card_pos.mpr ⟨i, by simp [s]⟩
  have hle : s.card ≤ Fintype.card ι := card_le_card (filter_subset _ _)
  have hge : Fintype.card ι ≤ s.card := Nat.le_of_dvd hpos hdiv
  have hs : s = univ := eq_of_subset_of_card_le (filter_subset _ _) (by simpa using hge)
  have hall (j : ι) : x j = x i := by
    have hj : j ∈ s := by rw [hs]; exact mem_univ j
    exact (mem_filter.mp hj).2
  have hsum : (Fintype.card ι : K) * x i = 0 := by
    simpa only [hall, sum_const, card_univ, nsmul_eq_mul] using hcenter
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hxi) hsum


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Fintype ι]

/-- A polynomial quotient supported only at the origin is finite dimensional.
    The proof uses Nullstellensatz to make each coordinate nilpotent. -/
theorem finite_quotient_of_origin_only (I : Ideal (MvPolynomial ι k))
    (hz : ∀ x : ι → K, x ∈ zeroLocus K I → ∀ i, x i = 0) :
    Module.Finite k (MvPolynomial ι k ⧸ I) := by
  classical
  let gen : ι → MvPolynomial ι k ⧸ I := fun i => Ideal.Quotient.mk I (X i)
  have hint (i : ι) : IsIntegral k (gen i) := by
    have hi : X i ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I]
      intro x hx
      simpa using hz x hx i
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hi
    refine ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, ?_⟩
    have hn' : gen i ^ n = 0 := by
      dsimp only [gen]
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa using hn'
  have heval : MvPolynomial.aeval gen = Ideal.Quotient.mkₐ k I := by
    ext i
    simp [gen]
  have hadjoin : Algebra.adjoin k (Set.range gen) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, heval]
    ext y
    constructor
    · intro hy
      trivial
    · intro hy
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) y
      exact ⟨p, hp⟩
  letI : Module.Finite k (Algebra.adjoin k (Set.range gen)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range gen)
      (by rintro y ⟨i, rfl⟩; exact hint i)
  apply Module.Finite.of_surjective (Algebra.adjoin k (Set.range gen)).val.toLinearMap
  intro y
  refine ⟨⟨y, ?_⟩, rfl⟩
  rw [hadjoin]
  trivial


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial

variable {ι : Type*} [DecidableEq ι]

noncomputable def swapPoly (i j : ι) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
  rename (Equiv.swap i j)

lemma linear_swap_divisible (i j k : ι) :
    X i - X j ∣ X k - swapPoly i j (X k : MvPolynomial ι ℚ) := by
  by_cases hki : k = i
  · subst k
    simp [swapPoly]
  by_cases hkj : k = j
  · subst k
    have h : (X j - X i : MvPolynomial ι ℚ) = -(X i - X j) := by ring
    simp only [swapPoly, rename_X, Equiv.swap_apply_right, h]
    exact dvd_neg.mpr dvd_rfl
  · simp [swapPoly, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Polynomial divided differences exist without passing to a field of
    rational functions. -/
theorem swap_difference_divisible (i j : ι) (p : MvPolynomial ι ℚ) :
    X i - X j ∣ p - swapPoly i j p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [swapPoly]
  | add p q hp hq =>
      have h : p + q - swapPoly i j (p + q) =
          (p - swapPoly i j p) + (q - swapPoly i j q) := by rw [map_add]; ring
      rw [h]
      exact dvd_add hp hq
  | mul_X p k hp =>
      have h : p * X k - swapPoly i j (p * X k) =
          (p - swapPoly i j p) * X k +
            swapPoly i j p * (X k - swapPoly i j (X k)) := by rw [map_mul]; ring
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (linear_swap_divisible i j k) _)

lemma X_sub_X_ne_zero {i j : ι} (hij : i ≠ j) :
    (X i - X j : MvPolynomial ι ℚ) ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (MvPolynomial.X_injective h))

noncomputable def dividedDifference (i j : ι) (p : MvPolynomial ι ℚ) :
    MvPolynomial ι ℚ :=
  if h : i = j then 0 else Classical.choose (swap_difference_divisible i j p)

theorem dividedDifference_spec {i j : ι} (hij : i ≠ j) (p : MvPolynomial ι ℚ) :
    (X i - X j) * dividedDifference i j p = p - swapPoly i j p := by
  unfold dividedDifference
  rw [dif_neg hij]
  exact (Classical.choose_spec (swap_difference_divisible i j p)).symm

theorem dividedDifference_unique {i j : ι} (hij : i ≠ j)
    (p q : MvPolynomial ι ℚ)
    (hq : (X i - X j) * q = p - swapPoly i j p) :
    dividedDifference i j p = q := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [dividedDifference_spec hij, hq]

theorem dividedDifference_add {i j : ι} (hij : i ≠ j)
    (p q : MvPolynomial ι ℚ) :
    dividedDifference i j (p + q) = dividedDifference i j p + dividedDifference i j q := by
  apply dividedDifference_unique hij
  rw [mul_add, dividedDifference_spec hij, dividedDifference_spec hij, map_add]
  ring

theorem dividedDifference_mul {i j : ι} (hij : i ≠ j)
    (p q : MvPolynomial ι ℚ) :
    dividedDifference i j (p * q) =
      dividedDifference i j p * q + swapPoly i j p * dividedDifference i j q := by
  apply dividedDifference_unique hij
  calc
    _ = ((X i - X j) * dividedDifference i j p) * q +
        swapPoly i j p * ((X i - X j) * dividedDifference i j q) := by ring
    _ = _ := by rw [dividedDifference_spec hij, dividedDifference_spec hij, map_mul]; ring


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [DecidableEq ι]

theorem dividedDifference_C {i j : ι} (hij : i ≠ j) (c : ℚ) :
    dividedDifference i j (C c) = 0 := by
  apply dividedDifference_unique hij
  simp [swapPoly]

theorem dividedDifference_X {i j : ι} (hij : i ≠ j) (k : ι) :
    dividedDifference i j (X k) = if k = i then 1 else if k = j then -1 else 0 := by
  apply dividedDifference_unique hij
  by_cases hki : k = i
  · subst k
    simp [swapPoly]
  by_cases hkj : k = j
  · subst k
    simp [swapPoly, hij.symm]
  · simp [swapPoly, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem dividedDifference_mul' {i j : ι} (hij : i ≠ j)
    (p q : MvPolynomial ι ℚ) :
    dividedDifference i j (p * q) =
      p * dividedDifference i j q + dividedDifference i j p * swapPoly i j q := by
  rw [mul_comm p q, dividedDifference_mul hij]
  ring

theorem dividedDifference_eq_zero_of_invariant {i j : ι} (hij : i ≠ j)
    (p : MvPolynomial ι ℚ) (hp : swapPoly i j p = p) :
    dividedDifference i j p = 0 := by
  apply dividedDifference_unique hij
  simp [hp]

variable [Fintype ι]

/-- Type-A Dunkl operators on the full polynomial representation. The
    centered reflection representation will be obtained by removing the
    diagonal derivative. -/
noncomputable def dunkl (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  pderiv i p - C c * ∑ j ∈ univ.erase i, dividedDifference i j p

theorem dunkl_add (c : ℚ) (i : ι) (p q : MvPolynomial ι ℚ) :
    dunkl c i (p + q) = dunkl c i p + dunkl c i q := by
  unfold dunkl
  rw [map_add]
  have h : (∑ j ∈ univ.erase i, dividedDifference i j (p + q)) =
      (∑ j ∈ univ.erase i, dividedDifference i j p) +
        ∑ j ∈ univ.erase i, dividedDifference i j q := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact dividedDifference_add (ne_of_mem_erase hj).symm p q
  rw [h]
  ring

theorem dunkl_C (c r : ℚ) (i : ι) : dunkl c i (C r) = 0 := by
  unfold dunkl
  rw [pderiv_C]
  have h : (∑ j ∈ univ.erase i, dividedDifference i j (C r)) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact dividedDifference_C (ne_of_mem_erase hj).symm r
  rw [h]
  simp

theorem dunkl_mul (c : ℚ) (i : ι) (p q : MvPolynomial ι ℚ) :
    dunkl c i (p * q) = p * dunkl c i q + pderiv i p * q -
      C c * ∑ j ∈ univ.erase i, dividedDifference i j p * swapPoly i j q := by
  unfold dunkl
  rw [pderiv_mul]
  have h : (∑ j ∈ univ.erase i, dividedDifference i j (p * q)) =
      p * (∑ j ∈ univ.erase i, dividedDifference i j q) +
        ∑ j ∈ univ.erase i, dividedDifference i j p * swapPoly i j q := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact dividedDifference_mul' (ne_of_mem_erase hj).symm p q
  rw [h]
  ring

theorem dunkl_mul_invariant (c : ℚ) (i : ι) (p q : MvPolynomial ι ℚ)
    (hp : ∀ j, swapPoly i j p = p) :
    dunkl c i (p * q) = p * dunkl c i q + pderiv i p * q := by
  rw [dunkl_mul]
  have h : (∑ j ∈ univ.erase i, dividedDifference i j p * swapPoly i j q) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [dividedDifference_eq_zero_of_invariant (ne_of_mem_erase hj).symm p (hp j), zero_mul]
  rw [h]
  simp


end StuckyFormalization

namespace StuckyFormalization

open PowerSeries Finset

lemma map_fractionalFactor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (c : ℚ) (x : A) :
    map φ.toRingHom (fractionalFactor c x) = fractionalFactor c (φ x) := by
  apply PowerSeries.ext
  intro n
  simp [fractionalFactor, coeff_map, coeff_rescale, binomialSeries_coeff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lowerWeight_comm (w : ι → ℚ) {i j : ι} (hij : i ≠ j) :
    lowerWeight (lowerWeight w i) j = lowerWeight (lowerWeight w j) i := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [lowerWeight, hij, hij.symm]
  by_cases hkj : k = j
  · subst k
    simp [lowerWeight, hij, hij.symm]
  · simp [lowerWeight, hki, hkj]

noncomputable def auxiliarySeries (c : ℚ) (i : ι) : PowerSeries (MvPolynomial ι ℚ) :=
  weightedSeries (lowerWeight (fun _ : ι => c) i)

noncomputable def doubleAuxiliarySeries (c : ℚ) (i j : ι) : PowerSeries (MvPolynomial ι ℚ) :=
  weightedSeries (lowerWeight (lowerWeight (fun _ : ι => c) i) j)

lemma auxiliary_linear (c : ℚ) (i : ι) :
    (1 - C (MvPolynomial.X i) * X) * auxiliarySeries c i =
      weightedSeries (fun _ : ι => c) := weightedSeries_lower _ _

lemma double_auxiliary_linear_right (c : ℚ) (i j : ι) :
    (1 - C (MvPolynomial.X j) * X) * doubleAuxiliarySeries c i j =
      auxiliarySeries c i := weightedSeries_lower _ _

lemma double_auxiliary_symm (c : ℚ) {i j : ι} (hij : i ≠ j) :
    doubleAuxiliarySeries c i j = doubleAuxiliarySeries c j i := by
  unfold doubleAuxiliarySeries
  rw [lowerWeight_comm _ hij]

lemma double_auxiliary_linear_left (c : ℚ) {i j : ι} (hij : i ≠ j) :
    (1 - C (MvPolynomial.X i) * X) * doubleAuxiliarySeries c i j =
      auxiliarySeries c j := by
  rw [double_auxiliary_symm c hij]
  exact double_auxiliary_linear_right _ _ _

lemma swap_constant_series (c : ℚ) (i j : ι) :
    map (swapPoly i j).toRingHom (weightedSeries (fun _ : ι => c)) =
      weightedSeries (fun _ : ι => c) := by
  unfold weightedSeries
  rw [map_prod]
  simp_rw [map_fractionalFactor]
  simp only [swapPoly, MvPolynomial.rename_X]
  exact Equiv.prod_comp (Equiv.swap i j) (fun k => fractionalFactor c
    (MvPolynomial.X k : MvPolynomial ι ℚ))

lemma series_linear_ne_zero (x : MvPolynomial ι ℚ) :
    (1 - C x * X : PowerSeries (MvPolynomial ι ℚ)) ≠ 0 := by
  intro h
  have hz := congr_arg (coeff 0) h
  simpa using hz

theorem swap_auxiliary_series (c : ℚ) (i j k : ι) :
    map (swapPoly i j).toRingHom (auxiliarySeries c k) =
      auxiliarySeries c (Equiv.swap i j k) := by
  apply mul_left_cancel₀ (series_linear_ne_zero (MvPolynomial.X (Equiv.swap i j k)))
  have h := congr_arg (map (swapPoly i j).toRingHom) (auxiliary_linear c k)
  rw [swap_constant_series] at h
  rw [auxiliary_linear]
  simpa [swapPoly] using h

/-- The numerator difference is divisible by the relevant linear polynomial,
    with an explicit polynomial-coefficient quotient. -/
theorem auxiliary_difference (c : ℚ) {i j : ι} (hij : i ≠ j) :
    auxiliarySeries c i - auxiliarySeries c j =
      C (MvPolynomial.X i - MvPolynomial.X j) * X * doubleAuxiliarySeries c i j := by
  rw [← double_auxiliary_linear_right c i j, ← double_auxiliary_linear_left c hij]
  simp only [map_sub]
  ring

theorem partial_auxiliary_other (c : ℚ) {i j : ι} (hij : i ≠ j) :
    coefficientDeriv j (auxiliarySeries c i) =
      C (MvPolynomial.C (-c)) * X * doubleAuxiliarySeries c i j := by
  unfold auxiliarySeries doubleAuxiliarySeries
  rw [partial_weightedSeries]
  simp only [lowerWeight, Function.update_of_ne hij.symm]


end StuckyFormalization

namespace StuckyFormalization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def singularCoefficient (c : ℚ) (b : ℕ) (i : ι) : MvPolynomial ι ℚ :=
  PowerSeries.coeff b (auxiliarySeries c i)

lemma swap_singularCoefficient (c : ℚ) (b : ℕ) (i j k : ι) :
    swapPoly i j (singularCoefficient c b k) =
      singularCoefficient c b (Equiv.swap i j k) := by
  have h := congr_arg (PowerSeries.coeff b) (swap_auxiliary_series c i j k)
  rw [PowerSeries.coeff_map] at h
  exact h

lemma partial_singular_other (c : ℚ) (b : ℕ) {i j : ι} (hij : i ≠ j) :
    MvPolynomial.pderiv j (singularCoefficient c b i) =
      MvPolynomial.C (-c) * PowerSeries.coeff b
        (PowerSeries.X * doubleAuxiliarySeries c i j) := by
  unfold singularCoefficient
  rw [← coeff_coefficientDeriv, partial_auxiliary_other c hij,
    mul_assoc, PowerSeries.coeff_C_mul]

lemma difference_singular (c : ℚ) (b : ℕ) {i j : ι} (hij : i ≠ j) :
    singularCoefficient c b i - singularCoefficient c b j =
      (MvPolynomial.X i - MvPolynomial.X j) * PowerSeries.coeff b
        (PowerSeries.X * doubleAuxiliarySeries c i j) := by
  have h := congr_arg (PowerSeries.coeff b) (auxiliary_difference c hij)
  rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul] at h
  exact h

theorem dunkl_singular_other (c : ℚ) (b : ℕ) {i j : ι} (hij : i ≠ j) :
    dunkl c j (singularCoefficient c b i) = 0 := by
  let r := PowerSeries.coeff b (PowerSeries.X * doubleAuxiliarySeries c i j)
  have hterm : dividedDifference j i (singularCoefficient c b i) = -r := by
    apply dividedDifference_unique hij.symm
    rw [swap_singularCoefficient, Equiv.swap_apply_right]
    calc
      _ = (MvPolynomial.X i - MvPolynomial.X j) * r := by ring
      _ = _ := (difference_singular c b hij).symm
  have hsum : (∑ k ∈ univ.erase j, dividedDifference j k (singularCoefficient c b i)) =
      dividedDifference j i (singularCoefficient c b i) := by
    apply sum_eq_single i
    · intro k hk hki
      apply dividedDifference_eq_zero_of_invariant (ne_of_mem_erase hk).symm
      rw [swap_singularCoefficient, Equiv.swap_apply_of_ne_of_ne hij hki.symm]
    · intro h
      exact (h (mem_erase.mpr ⟨hij, mem_univ i⟩)).elim
  unfold dunkl
  rw [partial_singular_other c b hij, hsum, hterm]
  change MvPolynomial.C (-c) * r - MvPolynomial.C c * -r = 0
  rw [map_neg]
  ring

lemma dunkl_zero (c : ℚ) (i : ι) : dunkl c i 0 = 0 := by
  simpa using dunkl_C c 0 i

lemma dunkl_sum (c : ℚ) (i : ι) {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial ι ℚ) :
    dunkl c i (∑ k ∈ s, p k) = ∑ k ∈ s, dunkl c i (p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dunkl_zero]
  | @insert k s hk ih => rw [sum_insert hk, dunkl_add, ih, sum_insert hk]

theorem sum_singularCoefficient (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) :
    (∑ i : ι, singularCoefficient c b i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let v := PowerSeries.coeff (k + 1) (weightedSeries (fun _ : ι => c))
  let s := ∑ i : ι, MvPolynomial.X i * PowerSeries.coeff k (auxiliarySeries c i)
  have hlinear (i : ι) : singularCoefficient c (k + 1) i =
      v + MvPolynomial.X i * PowerSeries.coeff k (auxiliarySeries c i) := by
    have h := congr_arg (PowerSeries.coeff (k + 1)) (auxiliary_linear c i)
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    change singularCoefficient c (k + 1) i -
      MvPolynomial.X i * PowerSeries.coeff k (auxiliarySeries c i) = v at h
    exact sub_eq_iff_eq_add.mp h
  have hsum : (∑ i : ι, singularCoefficient c (k + 1) i) =
      (Fintype.card ι : MvPolynomial ι ℚ) * v + s := by
    simp_rw [hlinear]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hd := congr_arg (PowerSeries.coeff k) (derivative_constant_weight (ι := ι) c)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hd
  simp only [map_sum, PowerSeries.coeff_C_mul] at hd
  change v * ((k : MvPolynomial ι ℚ) + 1) = MvPolynomial.C (-c) * s at hd
  have hca : MvPolynomial.C c * (Fintype.card ι : MvPolynomial ι ℚ) =
      (k : MvPolynomial ι ℚ) + 1 := by
    simpa only [map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
      congr_arg (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) hc
  have hz : MvPolynomial.C c * (∑ i : ι, singularCoefficient c (k + 1) i) = 0 := by
    calc
      _ = MvPolynomial.C c * ((Fintype.card ι : MvPolynomial ι ℚ) * v + s) := by rw [hsum]
      _ = (MvPolynomial.C c * (Fintype.card ι : MvPolynomial ι ℚ) -
          ((k : MvPolynomial ι ℚ) + 1)) * v +
          (v * ((k : MvPolynomial ι ℚ) + 1) - MvPolynomial.C (-c) * s) := by rw [map_neg]; ring
      _ = 0 := by rw [hca, sub_self, zero_mul, hd, sub_self, add_zero]
  have hcc : MvPolynomial.C c ≠ (0 : MvPolynomial ι ℚ) := by
    intro h
    apply hc0
    simpa using congr_arg MvPolynomial.constantCoeff h
  exact (mul_eq_zero.mp hz).resolve_left hcc

theorem dunkl_singular_all (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) (i j : ι) :
    dunkl c i (singularCoefficient c b j) = 0 := by
  by_cases hji : j = i
  · subst j
    have h := congr_arg (dunkl c i) (sum_singularCoefficient c b hb hc hc0)
    rw [dunkl_sum, dunkl_zero] at h
    have hs : (∑ j : ι, dunkl c i (singularCoefficient c b j)) =
        dunkl c i (singularCoefficient c b i) := by
      apply sum_eq_single i
      · intro j hj hji
        exact dunkl_singular_other c b hji
      · simp
    rw [hs] at h
    exact h
  · exact dunkl_singular_other c b hji


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dividedDifference_C_mul {i j : ι} (hij : i ≠ j) (r : ℚ) (p : MvPolynomial ι ℚ) :
    dividedDifference i j (C r * p) = C r * dividedDifference i j p := by
  rw [dividedDifference_mul hij, dividedDifference_C hij, zero_mul, zero_add]
  simp [swapPoly]

lemma dunkl_C_mul (c r : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    dunkl c i (C r * p) = C r * dunkl c i p := by
  unfold dunkl
  rw [pderiv_C_mul]
  have h : (∑ j ∈ univ.erase i, dividedDifference i j (C r * p)) =
      C r * ∑ j ∈ univ.erase i, dividedDifference i j p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    exact dividedDifference_C_mul (ne_of_mem_erase hj).symm r p
  rw [h]
  ring

noncomputable def dunklLinear (c : ℚ) (i : ι) : MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ where
  toFun := dunkl c i
  map_add' := dunkl_add c i
  map_smul' r p := by
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, RingHom.id_apply] using dunkl_C_mul c r i p

noncomputable def centeredDunklLinear (c : ℚ) (i : ι) :
    MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ :=
  dunklLinear c i - (1 / (Fintype.card ι : ℚ)) • ∑ j : ι, dunklLinear c j

lemma centeredDunkl_apply (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    centeredDunklLinear c i p = dunkl c i p - C (1 / (Fintype.card ι : ℚ)) * ∑ j : ι, dunkl c j p := by
  simp [centeredDunklLinear, dunklLinear, Algebra.smul_def, Finset.mul_sum]

noncomputable def diagonal : MvPolynomial ι ℚ := ∑ j : ι, X j

lemma swap_diagonal (i j : ι) : swapPoly i j (diagonal : MvPolynomial ι ℚ) = diagonal := by
  unfold diagonal
  simp only [map_sum, swapPoly, rename_X]
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => (X k : MvPolynomial ι ℚ))

lemma pderiv_diagonal (i : ι) : pderiv i (diagonal : MvPolynomial ι ℚ) = 1 := by
  unfold diagonal
  rw [map_sum, sum_eq_single i]
  · exact pderiv_X_self i
  · intro j hj hji
    exact pderiv_X_of_ne hji
  · simp

lemma dunkl_diagonal_mul (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    dunkl c i (diagonal * p) = diagonal * dunkl c i p + p := by
  rw [dunkl_mul_invariant c i diagonal p (swap_diagonal i), pderiv_diagonal, one_mul]

theorem centeredDunkl_diagonal_mul (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    centeredDunklLinear c i (diagonal * p) = diagonal * centeredDunklLinear c i p := by
  have ha : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [centeredDunkl_apply, centeredDunkl_apply, dunkl_diagonal_mul]
  simp_rw [dunkl_diagonal_mul]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hcast : C (1 / (Fintype.card ι : ℚ)) * (Fintype.card ι : MvPolynomial ι ℚ) = 1 := by
    have h : (1 / (Fintype.card ι : ℚ)) * (Fintype.card ι : ℚ) = 1 :=
      one_div_mul_cancel (Nat.cast_ne_zero.mpr ha.ne')
    simpa only [map_mul, map_natCast, map_one] using
      congr_arg (C : ℚ →+* MvPolynomial ι ℚ) h
  calc
    _ = diagonal * (dunkl c i p - C (1 / (Fintype.card ι : ℚ)) * ∑ j, dunkl c j p) +
        (1 - C (1 / (Fintype.card ι : ℚ)) * (Fintype.card ι : MvPolynomial ι ℚ)) * p := by ring
    _ = _ := by rw [hcast]; ring


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma derivation_sum_apply {κ : Type*} (s : Finset κ)
    (D : κ → Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ))
    (p : MvPolynomial ι ℚ) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, Derivation.add_apply, ih, sum_insert hi]

noncomputable def eulerDerivation : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  ∑ i : ι, (X i : MvPolynomial ι ℚ) • pderiv i

lemma euler_apply (p : MvPolynomial ι ℚ) :
    eulerDerivation p = ∑ i : ι, X i * pderiv i p := by
  unfold eulerDerivation
  rw [derivation_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

@[simp] lemma euler_X (i : ι) : eulerDerivation (X i : MvPolynomial ι ℚ) = X i := by
  rw [euler_apply, sum_eq_single i]
  · simp
  · intro j hj hji
    rw [pderiv_X_of_ne hji.symm, mul_zero]
  · simp

@[simp] lemma euler_C (r : ℚ) : eulerDerivation (C r : MvPolynomial ι ℚ) = 0 := by
  simp [euler_apply, pderiv_C]

lemma euler_mul (p q : MvPolynomial ι ℚ) :
    eulerDerivation (p * q) = eulerDerivation p * q + p * eulerDerivation q := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using eulerDerivation.leibniz p q

lemma euler_C_mul (r : ℚ) (p : MvPolynomial ι ℚ) :
    eulerDerivation (C r * p) = C r * eulerDerivation p := by
  rw [euler_mul, euler_C, zero_mul, zero_add]

theorem euler_partial_comm (i : ι) (p : MvPolynomial ι ℚ) :
    eulerDerivation (pderiv i p) = pderiv i (eulerDerivation p) - pderiv i p := by
  have h : ⁅(eulerDerivation (ι := ι)),
      (pderiv i : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ))⁆ =
      -(pderiv i : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)) := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [Derivation.commutator_apply, Derivation.neg_apply, euler_X]
    by_cases hji : j = i
    · subst j
      rw [pderiv_X_self]
      have hone : eulerDerivation (1 : MvPolynomial ι ℚ) = 0 := by
        simpa only [map_one] using euler_C (ι := ι) 1
      rw [hone]
      simp
    · rw [pderiv_X_of_ne hji]
      simp
  have hp := congr_arg (fun D : Derivation ℚ (MvPolynomial ι ℚ) _ => D p) h
  rw [Derivation.commutator_apply, Derivation.neg_apply] at hp
  calc
    _ = (eulerDerivation (pderiv i p) - pderiv i (eulerDerivation p)) +
        pderiv i (eulerDerivation p) := by ring
    _ = _ := by rw [hp]; ring


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem euler_swap (i j : ι) (p : MvPolynomial ι ℚ) :
    eulerDerivation (swapPoly i j p) = swapPoly i j (eulerDerivation p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [swapPoly]
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p k ih =>
      rw [map_mul, euler_mul, ih, show eulerDerivation (swapPoly i j (X k)) =
        swapPoly i j (X k) by simp [swapPoly]]
      rw [euler_mul, euler_X, map_add, map_mul, map_mul]

theorem euler_dividedDifference {i j : ι} (hij : i ≠ j) (p : MvPolynomial ι ℚ) :
    eulerDerivation (dividedDifference i j p) =
      dividedDifference i j (eulerDerivation p) - dividedDifference i j p := by
  have h := congr_arg eulerDerivation (dividedDifference_spec hij p)
  rw [euler_mul, map_sub, euler_X, euler_X, map_sub, euler_swap,
    ← dividedDifference_spec hij (eulerDerivation p)] at h
  have hh : (X i - X j) *
      (dividedDifference i j p + eulerDerivation (dividedDifference i j p)) =
      (X i - X j) * dividedDifference i j (eulerDerivation p) := by
    convert h using 1 <;> ring
  have hc := mul_left_cancel₀ (X_sub_X_ne_zero hij) hh
  calc
    _ = (dividedDifference i j p + eulerDerivation (dividedDifference i j p)) -
        dividedDifference i j p := by ring
    _ = _ := by rw [hc]

theorem euler_dunkl_comm (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    eulerDerivation (dunkl c i p) = dunkl c i (eulerDerivation p) - dunkl c i p := by
  unfold dunkl
  rw [map_sub, euler_C_mul, euler_partial_comm, map_sum]
  have hs : (∑ j ∈ univ.erase i, eulerDerivation (dividedDifference i j p)) =
      ∑ j ∈ univ.erase i,
        (dividedDifference i j (eulerDerivation p) - dividedDifference i j p) := by
    apply sum_congr rfl
    intro j hj
    exact euler_dividedDifference (ne_of_mem_erase hj).symm p
  rw [hs, sum_sub_distrib]
  ring

theorem euler_centeredDunkl_comm (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    eulerDerivation (centeredDunklLinear c i p) =
      centeredDunklLinear c i (eulerDerivation p) - centeredDunklLinear c i p := by
  simp only [centeredDunkl_apply]
  rw [map_sub, euler_C_mul, map_sum, euler_dunkl_comm]
  simp_rw [euler_dunkl_comm]
  rw [sum_sub_distrib]
  ring


end StuckyFormalization


namespace StuckyFormalization

open PowerSeries Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def GradedSeries (F : PowerSeries (MvPolynomial ι ℚ)) : Prop :=
  ∀ n, (PowerSeries.coeff n F).IsHomogeneous n

lemma gradedSeries_one : GradedSeries (1 : PowerSeries (MvPolynomial ι ℚ)) := by
  intro n
  by_cases h : n = 0
  · subst n
    simpa using (isHomogeneous_one ι ℚ : (1 : MvPolynomial ι ℚ).IsHomogeneous 0)
  · simpa [PowerSeries.coeff_one, h] using (isHomogeneous_zero ι ℚ n :
      (0 : MvPolynomial ι ℚ).IsHomogeneous n)

lemma gradedSeries_mul {F G : PowerSeries (MvPolynomial ι ℚ)}
    (hF : GradedSeries F) (hG : GradedSeries G) : GradedSeries (F * G) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply IsHomogeneous.sum
  intro ij hij
  have heq : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simpa only [heq] using (hF ij.1).mul (hG ij.2)

lemma gradedSeries_fractionalFactor (c : ℚ) (i : ι) :
    GradedSeries (fractionalFactor c (MvPolynomial.X i : MvPolynomial ι ℚ)) := by
  intro n
  rw [fractionalFactor_polynomial_coeff]
  have hpow : ((-MvPolynomial.X i : MvPolynomial ι ℚ) ^ n).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X (R := ℚ) i).neg.pow n
  exact hpow.C_mul _

theorem gradedSeries_weightedSeries (w : ι → ℚ) : GradedSeries (weightedSeries w) := by
  unfold weightedSeries
  have hprod (s : Finset ι) : GradedSeries (∏ i ∈ s, fractionalFactor (w i) (MvPolynomial.X i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (gradedSeries_one (ι := ι))
    | @insert i s hi ih =>
        rw [prod_insert hi]
        exact gradedSeries_mul (gradedSeries_fractionalFactor (w i) i) ih
  exact hprod univ

theorem singularCoefficient_homogeneous (c : ℚ) (b : ℕ) (i : ι) :
    (singularCoefficient c b i).IsHomogeneous b :=
  gradedSeries_weightedSeries _ b

theorem euler_singularCoefficient (c : ℚ) (b : ℕ) (i : ι) :
    eulerDerivation (singularCoefficient c b i) = (b : MvPolynomial ι ℚ) * singularCoefficient c b i := by
  rw [euler_apply]
  simpa only [nsmul_eq_mul] using (singularCoefficient_homogeneous c b i).sum_X_mul_pderiv


end StuckyFormalization

namespace StuckyFormalization

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dividedDifference_self (i : ι) (p : MvPolynomial ι ℚ) : dividedDifference i i p = 0 := by
  simp [dividedDifference]

lemma swapPoly_comm (i j : ι) : swapPoly i j = swapPoly j i := by
  unfold swapPoly
  rw [Equiv.swap_comm]

lemma dividedDifference_spec_all (i j : ι) (p : MvPolynomial ι ℚ) :
    (X i - X j) * dividedDifference i j p = p - swapPoly i j p := by
  by_cases h : i = j
  · subst j
    simp [swapPoly]
  · exact dividedDifference_spec h p

lemma dividedDifference_antisymm (i j : ι) (p : MvPolynomial ι ℚ) :
    dividedDifference i j p = -dividedDifference j i p := by
  by_cases h : i = j
  · subst j
    simp [dividedDifference_self]
  · apply dividedDifference_unique h
    rw [swapPoly_comm i j]
    calc
      _ = (X j - X i) * dividedDifference j i p := by ring
      _ = _ := dividedDifference_spec (Ne.symm h) p

noncomputable def pairKernelSum (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ i : ι, ∑ j : ι, X i * dividedDifference i j p

noncomputable def swapSum (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ i : ι, ∑ j : ι, swapPoly i j p

theorem pairKernelSum_relation (p : MvPolynomial ι ℚ) :
    2 * pairKernelSum p = (Fintype.card ι : MvPolynomial ι ℚ) ^ 2 * p - swapSum p := by
  have hswap : (∑ i : ι, ∑ j : ι, X j * dividedDifference i j p) = -pairKernelSum p := by
    rw [sum_comm]
    unfold pairKernelSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [dividedDifference_antisymm i j p]
    ring
  have hspec : (∑ i : ι, ∑ j : ι, (p - swapPoly i j p)) =
      pairKernelSum p - ∑ i : ι, ∑ j : ι, X j * dividedDifference i j p := by
    simp_rw [← dividedDifference_spec_all, sub_mul, sum_sub_distrib]
    rfl
  rw [hswap] at hspec
  have hleft : (∑ i : ι, ∑ j : ι, (p - swapPoly i j p)) =
      (Fintype.card ι : MvPolynomial ι ℚ) ^ 2 * p - swapSum p := by
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, swapSum]
    ring
  rw [hleft] at hspec
  calc
    _ = pairKernelSum p - -pairKernelSum p := by ring
    _ = _ := hspec.symm

lemma dividedDifference_sum_univ (i : ι) (p : MvPolynomial ι ℚ) :
    (∑ j ∈ univ.erase i, dividedDifference i j p) = ∑ j : ι, dividedDifference i j p := by
  apply sum_subset (erase_subset _ _)
  intro j hj hje
  have hji : j = i := by
    by_contra h
    exact hje (mem_erase.mpr ⟨h, hj⟩)
  subst j
  exact dividedDifference_self _ _

theorem dunkl_X_self_mul (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    dunkl c i (X i * p) = X i * dunkl c i p + p -
      C c * ∑ j ∈ univ.erase i, swapPoly i j p := by
  rw [dunkl_mul, pderiv_X_self, one_mul]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [dividedDifference_X (ne_of_mem_erase hj).symm]
  simp

noncomputable def quadratic : MvPolynomial ι ℚ := ∑ j : ι, X j ^ 2

lemma swap_quadratic (i j : ι) : swapPoly i j (quadratic : MvPolynomial ι ℚ) = quadratic := by
  unfold quadratic
  simp only [map_sum, map_pow, swapPoly, rename_X]
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => (X k : MvPolynomial ι ℚ) ^ 2)

lemma pderiv_quadratic (i : ι) : pderiv i (quadratic : MvPolynomial ι ℚ) = 2 * X i := by
  unfold quadratic
  rw [map_sum, sum_eq_single i]
  · simp [pderiv_pow]
  · intro j hj hji
    rw [pderiv_pow, pderiv_X_of_ne hji]
    simp
  · simp

theorem dunkl_quadratic_mul (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    dunkl c i (quadratic * p) = quadratic * dunkl c i p + (2 * X i) * p := by
  rw [dunkl_mul_invariant c i quadratic p (swap_quadratic i), pderiv_quadratic]


end StuckyFormalization

namespace StuckyFormalization

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def xDunklSum (c : ℚ) (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ i : ι, X i * dunkl c i p

theorem xDunklSum_eq (c : ℚ) (p : MvPolynomial ι ℚ) :
    xDunklSum c p = eulerDerivation p - C c * pairKernelSum p := by
  have hs : (∑ i : ι, X i * (C c * ∑ j : ι, dividedDifference i j p)) =
      C c * pairKernelSum p := by
    unfold pairKernelSum
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  unfold xDunklSum
  simp_rw [dunkl, dividedDifference_sum_univ, mul_sub]
  rw [sum_sub_distrib, hs, ← euler_apply]

lemma swap_sum_erase (i : ι) (p : MvPolynomial ι ℚ) :
    (∑ j ∈ univ.erase i, swapPoly i j p) = (∑ j : ι, swapPoly i j p) - p := by
  have h := sum_erase_add univ (fun j => swapPoly i j p) (mem_univ i)
  have hself : swapPoly i i p = p := by simp [swapPoly]
  rw [hself] at h
  exact eq_sub_of_add_eq h

theorem full_radial_contraction (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, (dunkl c i (X i * p) + X i * dunkl c i p)) =
      2 * eulerDerivation p +
        ((Fintype.card ι : MvPolynomial ι ℚ) - C c *
          (Fintype.card ι : MvPolynomial ι ℚ) * ((Fintype.card ι : MvPolynomial ι ℚ) - 1)) * p := by
  have hoff : (∑ i : ι, ∑ j ∈ univ.erase i, swapPoly i j p) =
      swapSum p - (Fintype.card ι : MvPolynomial ι ℚ) * p := by
    simp_rw [swap_sum_erase]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rfl
  have hcontract : (∑ i : ι, (dunkl c i (X i * p) + X i * dunkl c i p)) =
      2 * xDunklSum c p + (Fintype.card ι : MvPolynomial ι ℚ) * p -
        C c * (∑ i : ι, ∑ j ∈ univ.erase i, swapPoly i j p) := by
    simp_rw [dunkl_X_self_mul]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    unfold xDunklSum
    ring
  rw [hcontract, hoff, xDunklSum_eq]
  calc
    _ = 2 * eulerDerivation p + (Fintype.card ι : MvPolynomial ι ℚ) * p -
        C c * (2 * pairKernelSum p + swapSum p -
          (Fintype.card ι : MvPolynomial ι ℚ) * p) := by ring
    _ = _ := by rw [pairKernelSum_relation]; ring


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def inverseCard : MvPolynomial ι ℚ := C (1 / (Fintype.card ι : ℚ))
noncomputable def totalDunkl (c : ℚ) (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ i : ι, dunkl c i p
noncomputable def centeredX (i : ι) : MvPolynomial ι ℚ := X i - inverseCard * diagonal

lemma inverseCard_mul_card (ha : 0 < Fintype.card ι) :
    (inverseCard : MvPolynomial ι ℚ) * (Fintype.card ι : MvPolynomial ι ℚ) = 1 := by
  have h : (1 / (Fintype.card ι : ℚ)) * (Fintype.card ι : ℚ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr ha.ne')
  simpa only [inverseCard, map_mul, map_natCast, map_one] using
    congr_arg (C : ℚ →+* MvPolynomial ι ℚ) h

lemma centeredDunkl_scalar (c r : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    centeredDunklLinear c i (C r * p) = C r * centeredDunklLinear c i p := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, RingHom.id_apply] using
    (centeredDunklLinear c i).map_smul r p

theorem sum_centeredDunkl (ha : 0 < Fintype.card ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, centeredDunklLinear c i p) = 0 := by
  simp_rw [centeredDunkl_apply]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  change totalDunkl c p - (Fintype.card ι : MvPolynomial ι ℚ) *
    (inverseCard * totalDunkl c p) = 0
  calc
    _ = totalDunkl c p - (inverseCard * (Fintype.card ι : MvPolynomial ι ℚ)) * totalDunkl c p := by ring
    _ = 0 := by rw [inverseCard_mul_card ha]; ring

theorem totalDunkl_diagonal_mul (c : ℚ) (p : MvPolynomial ι ℚ) :
    totalDunkl c (diagonal * p) = diagonal * totalDunkl c p +
      (Fintype.card ι : MvPolynomial ι ℚ) * p := by
  unfold totalDunkl
  simp_rw [dunkl_diagonal_mul]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

theorem totalDunkl_quadratic_mul (c : ℚ) (p : MvPolynomial ι ℚ) :
    totalDunkl c (quadratic * p) = quadratic * totalDunkl c p + 2 * diagonal * p := by
  have hs : (∑ i : ι, (2 * X i) * p) = (2 : MvPolynomial ι ℚ) * diagonal * p := by
    rw [← sum_mul, ← mul_sum]
    rfl
  unfold totalDunkl
  simp_rw [dunkl_quadratic_mul]
  rw [sum_add_distrib, ← mul_sum, hs]

theorem centeredDunkl_quadratic_mul (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    centeredDunklLinear c i (quadratic * p) =
      quadratic * centeredDunklLinear c i p + (2 * centeredX i) * p := by
  simp only [centeredDunkl_apply]
  change dunkl c i (quadratic * p) - inverseCard * totalDunkl c (quadratic * p) =
    quadratic * (dunkl c i p - inverseCard * totalDunkl c p) + (2 * centeredX i) * p
  rw [dunkl_quadratic_mul, totalDunkl_quadratic_mul]
  unfold centeredX
  ring

theorem sum_X_centeredDunkl (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, X i * centeredDunklLinear c i p) =
      xDunklSum c p - inverseCard * diagonal * totalDunkl c p := by
  simp only [centeredDunkl_apply, mul_sub, sum_sub_distrib]
  change xDunklSum c p - (∑ i : ι, X i * (inverseCard * totalDunkl c p)) = _
  rw [← sum_mul]
  change xDunklSum c p - diagonal * (inverseCard * totalDunkl c p) = _
  ring

theorem sum_centeredDunkl_X (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, centeredDunklLinear c i (X i * p)) =
      (∑ i : ι, dunkl c i (X i * p)) - inverseCard * totalDunkl c (diagonal * p) := by
  have hs : (∑ i : ι, ∑ j : ι, dunkl c j (X i * p)) = totalDunkl c (diagonal * p) := by
    rw [sum_comm]
    unfold totalDunkl
    apply sum_congr rfl
    intro j hj
    change (∑ i : ι, dunklLinear c j (X i * p)) = dunklLinear c j (diagonal * p)
    rw [← map_sum, ← sum_mul]
    rfl
  simp only [centeredDunkl_apply, sum_sub_distrib]
  rw [← mul_sum, hs]
  rfl

theorem sum_centeredX_centeredDunkl (ha : 0 < Fintype.card ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, centeredX i * centeredDunklLinear c i p) =
      ∑ i : ι, X i * centeredDunklLinear c i p := by
  simp only [centeredX, sub_mul, sum_sub_distrib]
  rw [← mul_sum, sum_centeredDunkl ha, mul_zero, sub_zero]

theorem sum_centeredDunkl_centeredX (ha : 0 < Fintype.card ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, centeredDunklLinear c i (centeredX i * p)) =
      ∑ i : ι, centeredDunklLinear c i (X i * p) := by
  have ht (i : ι) : centeredDunklLinear c i (centeredX i * p) =
      centeredDunklLinear c i (X i * p) -
        inverseCard * diagonal * centeredDunklLinear c i p := by
    have harg : centeredX i * p = X i * p - inverseCard * (diagonal * p) := by
      unfold centeredX
      ring
    rw [harg, map_sub]
    unfold inverseCard
    rw [centeredDunkl_scalar, centeredDunkl_diagonal_mul]
    ring
  simp_rw [ht]
  rw [sum_sub_distrib, ← mul_sum, sum_centeredDunkl ha, mul_zero, sub_zero]

theorem centered_radial_contraction (ha : 0 < Fintype.card ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    (∑ i : ι, (centeredDunklLinear c i (centeredX i * p) + centeredX i * centeredDunklLinear c i p)) =
      2 * eulerDerivation p - 2 * inverseCard * diagonal * totalDunkl c p +
        ((Fintype.card ι : MvPolynomial ι ℚ) - 1) *
          (1 - C c * (Fintype.card ι : MvPolynomial ι ℚ)) * p := by
  rw [sum_add_distrib, sum_centeredDunkl_centeredX ha, sum_centeredX_centeredDunkl ha,
    sum_centeredDunkl_X, sum_X_centeredDunkl, totalDunkl_diagonal_mul]
  have hfull := full_radial_contraction c p
  rw [sum_add_distrib] at hfull
  have hrewrite : (∑ i : ι, dunkl c i (X i * p)) -
      inverseCard * (diagonal * totalDunkl c p + (Fintype.card ι : MvPolynomial ι ℚ) * p) +
      (xDunklSum c p - inverseCard * diagonal * totalDunkl c p) =
      ((∑ i : ι, dunkl c i (X i * p)) + xDunklSum c p) -
        2 * inverseCard * diagonal * totalDunkl c p -
        (inverseCard * (Fintype.card ι : MvPolynomial ι ℚ)) * p := by ring
  rw [hrewrite, inverseCard_mul_card ha]
  change ((∑ i : ι, dunkl c i (X i * p)) + (∑ i : ι, X i * dunkl c i p)) -
    2 * inverseCard * diagonal * totalDunkl c p - 1 * p = _
  rw [hfull]
  ring


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def centeredLaplacian (c : ℚ) : MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ :=
  ∑ i : ι, (centeredDunklLinear c i).comp (centeredDunklLinear c i)

lemma centeredLaplacian_apply (c : ℚ) (p : MvPolynomial ι ℚ) :
    centeredLaplacian c p = ∑ i : ι, centeredDunklLinear c i (centeredDunklLinear c i p) := by
  simp [centeredLaplacian]

theorem centeredLaplacian_quadratic_comm (ha : 0 < Fintype.card ι)
    (c : ℚ) (p : MvPolynomial ι ℚ) :
    centeredLaplacian c (quadratic * p) - quadratic * centeredLaplacian c p =
      4 * eulerDerivation p - 4 * inverseCard * diagonal * totalDunkl c p +
        (2 * ((Fintype.card ι : MvPolynomial ι ℚ) - 1) *
          (1 - C c * (Fintype.card ι : MvPolynomial ι ℚ))) * p := by
  have hstep (i : ι) : centeredDunklLinear c i (centeredDunklLinear c i (quadratic * p)) =
      quadratic * centeredDunklLinear c i (centeredDunklLinear c i p) +
        2 * (centeredDunklLinear c i (centeredX i * p) + centeredX i * centeredDunklLinear c i p) := by
    rw [centeredDunkl_quadratic_mul, map_add, centeredDunkl_quadratic_mul]
    have htwo : centeredDunklLinear c i ((2 * centeredX i) * p) =
        2 * centeredDunklLinear c i (centeredX i * p) := by
      rw [mul_assoc, two_mul, map_add, ← two_mul]
    rw [htwo]
    ring
  have hsum : centeredLaplacian c (quadratic * p) =
      quadratic * centeredLaplacian c p +
        2 * (∑ i : ι, (centeredDunklLinear c i (centeredX i * p) + centeredX i * centeredDunklLinear c i p)) := by
    simp only [centeredLaplacian_apply]
    simp_rw [hstep]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hsum, centered_radial_contraction ha]
  ring

theorem euler_centeredLaplacian_comm (c : ℚ) (p : MvPolynomial ι ℚ) :
    eulerDerivation (centeredLaplacian c p) =
      centeredLaplacian c (eulerDerivation p) - 2 * centeredLaplacian c p := by
  have hstep (i : ι) : eulerDerivation (centeredDunklLinear c i (centeredDunklLinear c i p)) =
      centeredDunklLinear c i (centeredDunklLinear c i (eulerDerivation p)) -
        2 * centeredDunklLinear c i (centeredDunklLinear c i p) := by
    rw [euler_centeredDunkl_comm, euler_centeredDunkl_comm, map_sub]
    ring
  simp only [centeredLaplacian_apply]
  rw [map_sum]
  simp_rw [hstep]
  rw [sum_sub_distrib, ← mul_sum]


end StuckyFormalization

namespace StuckyFormalization
open MvPolynomial Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma singular_parameters (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b) :
    ((b : ℚ) / Fintype.card ι) * Fintype.card ι = b ∧
      (b : ℚ) / Fintype.card ι ≠ 0 := by
  have ha0 : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  constructor
  · exact div_mul_cancel₀ _ ha0
  · exact div_ne_zero (Nat.cast_ne_zero.mpr hb.ne') ha0

noncomputable def centerShift (b : ℕ) : ℚ :=
  ((Fintype.card ι : ℚ) - 1) * (1 - (b : ℚ)) / 2

lemma euler_diagonal : eulerDerivation (diagonal : MvPolynomial ι ℚ) = diagonal := by
  simp [diagonal, map_sum]

end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

local instance stuckyEndLieRing1 {V : Type*} [AddCommGroup V] [Module ℚ V] :
    LieRing (Module.End ℚ V) := LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma end_smul_lie {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : ℚ) (T U : Module.End ℚ V) : ⁅s • T, U⁆ = s • ⁅T, U⁆ := by
  apply LinearMap.ext
  intro v
  simp only [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_smul, smul_sub]

lemma end_lie_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : ℚ) (T U : Module.End ℚ V) : ⁅T, s • U⁆ = s • ⁅T, U⁆ := by
  apply LinearMap.ext
  intro v
  simp only [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_smul, smul_sub]

theorem euler_quadratic : eulerDerivation (quadratic : MvPolynomial ι ℚ) = 2 * quadratic := by
  rw [euler_apply]
  simp_rw [pderiv_quadratic]
  calc
    _ = ∑ i : ι, (2 : MvPolynomial ι ℚ) * (X i ^ 2) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [← mul_sum]; rfl


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rename_swap_comm (τ : Equiv.Perm ι) (i j : ι) (p : MvPolynomial ι ℚ) :
    rename τ (swapPoly i j p) = swapPoly (τ i) (τ j) (rename τ p) := by
  have h : (rename τ).comp (swapPoly i j) =
      (swapPoly (τ i) (τ j)).comp (rename τ) := by
    apply MvPolynomial.algHom_ext
    intro k
    simpa only [AlgHom.comp_apply, swapPoly, rename_X] using
      congr_arg (X : ι → MvPolynomial ι ℚ) (τ.injective.swap_apply i j k).symm
  exact DFunLike.congr_fun h p

lemma rename_dividedDifference (τ : Equiv.Perm ι) (i j : ι)
    (p : MvPolynomial ι ℚ) :
    dividedDifference (τ i) (τ j) (rename τ p) = rename τ (dividedDifference i j p) := by
  by_cases hij : i = j
  · subst j
    simp [dividedDifference]
  apply dividedDifference_unique (τ.injective.ne hij)
  have h := congr_arg (rename τ) (dividedDifference_spec hij p)
  simpa only [map_mul, map_sub, rename_X, rename_swap_comm] using h

lemma rename_dunkl (τ : Equiv.Perm ι) (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) :
    dunkl c (τ i) (rename τ p) = rename τ (dunkl c i p) := by
  unfold dunkl
  rw [pderiv_rename τ.injective, map_sub, map_mul, rename_C, map_sum]
  congr 1
  rw [← map_sum]
  congr 1
  symm
  rw [map_sum]
  apply sum_bij (fun j _ => τ j)
  · intro j hj
    simpa only [mem_erase, mem_univ, and_true, ne_eq, EmbeddingLike.apply_eq_iff_eq] using hj
  · intro j hj k hk h
    exact τ.injective h
  · intro k hk
    refine ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩
    simpa only [mem_erase, mem_univ, and_true, ne_eq, τ.symm_apply_eq] using hk
  · intro j hj
    exact (rename_dividedDifference τ i j p).symm

lemma rename_totalDunkl (τ : Equiv.Perm ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    totalDunkl c (rename τ p) = rename τ (totalDunkl c p) := by
  unfold totalDunkl
  rw [map_sum]
  calc
    _ = ∑ i : ι, dunkl c (τ i) (rename τ p) := (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [rename_dunkl]

lemma rename_centeredDunkl (τ : Equiv.Perm ι) (c : ℚ) (i : ι)
    (p : MvPolynomial ι ℚ) :
    centeredDunklLinear c (τ i) (rename τ p) =
      rename τ (centeredDunklLinear c i p) := by
  simp only [centeredDunkl_apply, map_sub, map_mul, rename_C]
  rw [rename_dunkl]
  congr 1
  exact congr_arg (fun t => C (1 / (Fintype.card ι : ℚ)) * t)
    (rename_totalDunkl τ c p)

lemma rename_euler (τ : Equiv.Perm ι) (p : MvPolynomial ι ℚ) :
    eulerDerivation (rename τ p) = rename τ (eulerDerivation p) := by
  rw [euler_apply, euler_apply, map_sum]
  calc
    _ = ∑ i : ι, X (τ i) * pderiv (τ i) (rename τ p) := (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [pderiv_rename τ.injective, map_mul, rename_X]

lemma rename_quadratic (τ : Equiv.Perm ι) :
    rename τ (quadratic : MvPolynomial ι ℚ) = quadratic := by
  unfold quadratic
  simp only [map_sum, map_pow, rename_X]
  exact Equiv.sum_comp τ (fun k => (X k : MvPolynomial ι ℚ) ^ 2)

lemma rename_diagonal (τ : Equiv.Perm ι) :
    rename τ (diagonal : MvPolynomial ι ℚ) = diagonal := by
  unfold diagonal
  simp only [map_sum, rename_X]
  exact Equiv.sum_comp τ _

lemma rename_centeredLaplacian (τ : Equiv.Perm ι) (c : ℚ)
    (p : MvPolynomial ι ℚ) :
    centeredLaplacian c (rename τ p) = rename τ (centeredLaplacian c p) := by
  rw [centeredLaplacian_apply, centeredLaplacian_apply, map_sum]
  calc
    _ = ∑ i : ι, centeredDunklLinear c (τ i)
        (centeredDunklLinear c (τ i) (rename τ p)) := (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [rename_centeredDunkl]

lemma rename_constant_series (τ : Equiv.Perm ι) (c : ℚ) :
    PowerSeries.map (rename τ).toRingHom (weightedSeries (fun _ : ι => c)) =
      weightedSeries (fun _ : ι => c) := by
  unfold weightedSeries
  rw [map_prod]
  simp_rw [map_fractionalFactor]
  simp only [rename_X]
  exact Equiv.prod_comp τ (fun k => fractionalFactor c
    (X k : MvPolynomial ι ℚ))

lemma rename_auxiliary_series (τ : Equiv.Perm ι) (c : ℚ) (i : ι) :
    PowerSeries.map (rename τ).toRingHom (auxiliarySeries c i) = auxiliarySeries c (τ i) := by
  apply mul_left_cancel₀ (series_linear_ne_zero (X (τ i)))
  have h := congr_arg (PowerSeries.map (rename τ).toRingHom) (auxiliary_linear c i)
  rw [rename_constant_series] at h
  rw [auxiliary_linear]
  simpa using h

lemma rename_singularCoefficient (τ : Equiv.Perm ι) (c : ℚ) (b : ℕ) (i : ι) :
    rename τ (singularCoefficient c b i) = singularCoefficient c b (τ i) := by
  have h := congr_arg (PowerSeries.coeff b) (rename_auxiliary_series τ c i)
  rw [PowerSeries.coeff_map] at h
  exact h


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def invariantCoefficient (c : ℚ) (r : ℕ) : MvPolynomial ι ℚ :=
  PowerSeries.coeff r (weightedSeries (fun _ : ι => c))

theorem invariantCoefficient_symmetric (c : ℚ) (r : ℕ) :
    (invariantCoefficient (ι := ι) c r).IsSymmetric := by
  intro τ
  have h := congr_arg (PowerSeries.coeff r) (rename_constant_series (ι := ι) τ c)
  rw [PowerSeries.coeff_map] at h
  exact h

theorem invariantCoefficient_homogeneous (c : ℚ) (r : ℕ) :
    (invariantCoefficient (ι := ι) c r).IsHomogeneous r :=
  gradedSeries_weightedSeries _ r


end StuckyFormalization


namespace StuckyFormalization.ParameterSequence

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

noncomputable def variablesIdeal (s : Set σ) : Ideal (MvPolynomial σ ℚ) :=
  Ideal.span ((X : σ → MvPolynomial σ ℚ) '' s)

noncomputable def eraseVariables (s : Set σ) :
    MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial {i : σ // i ∉ s} ℚ := by
  classical
  exact aeval (fun i => if h : i ∈ s then 0 else X ⟨i, h⟩)

lemma eraseVariables_X_mem (s : Set σ) {i : σ} (hi : i ∈ s) :
    eraseVariables s (X i) = 0 := by
  classical
  simp [eraseVariables, hi]

lemma eraseVariables_X_notMem (s : Set σ) {i : σ} (hi : i ∉ s) :
    eraseVariables s (X i) = X ⟨i, hi⟩ := by
  classical
  simp [eraseVariables, hi]

lemma variablesIdeal_le_ker (s : Set σ) :
    variablesIdeal s ≤ RingHom.ker (eraseVariables s).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact eraseVariables_X_mem s hi

lemma sub_rename_erase_mem (s : Set σ) (p : MvPolynomial σ ℚ) :
    p - rename (fun i : {i : σ // i ∉ s} => i.1) (eraseVariables s p) ∈ variablesIdeal s := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simpa [eraseVariables] using Ideal.zero_mem (variablesIdeal s)
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using Ideal.add_mem (variablesIdeal s) hp hq
  | mul_X p i hp =>
      by_cases hi : i ∈ s
      · rw [map_mul, eraseVariables_X_mem s hi, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, hi, rfl⟩)
      · rw [map_mul, eraseVariables_X_notMem s hi, map_mul, rename_X]
        rw [← sub_mul]
        exact Ideal.mul_mem_right _ _ hp

theorem variablesIdeal_eq_ker (s : Set σ) :
    variablesIdeal s = RingHom.ker (eraseVariables s).toRingHom := by
  apply le_antisymm (variablesIdeal_le_ker s)
  intro p hp
  have h := sub_rename_erase_mem s p
  change eraseVariables s p = 0 at hp
  simpa only [hp, map_zero, sub_zero] using h

theorem variablesIdeal_prime (s : Set σ) : (variablesIdeal s).IsPrime := by
  rw [variablesIdeal_eq_ker]
  exact RingHom.ker_isPrime _

lemma X_notMem_variablesIdeal (s : Set σ) {i : σ} (hi : i ∉ s) :
    (X i : MvPolynomial σ ℚ) ∉ variablesIdeal s := by
  intro h
  have hz := variablesIdeal_le_ker s h
  change eraseVariables s (X i) = 0 at hz
  rw [eraseVariables_X_notMem s hi] at hz
  exact X_ne_zero _ hz

lemma coordinate_regular_mod_variables (s : Set σ) {i : σ} (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ ℚ ⧸ variablesIdeal s) (X i : MvPolynomial σ ℚ) := by
  letI := variablesIdeal_prime s
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro v hv
  have hxi : Ideal.Quotient.mk (variablesIdeal s) (X i) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact X_notMem_variablesIdeal s hi
  change Ideal.Quotient.mk (variablesIdeal s) (X i) * v = 0 at hv
  exact (mul_eq_zero.mp hv).resolve_left hxi

lemma ideal_smul_top_self {R : Type*} [CommRing R] (I : Ideal R) :
    I • (⊤ : Submodule R R) = I := by
  change I • (⊤ : Ideal R) = I
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem coordinate_list_weakly_regular (xs : List σ) (hxs : xs.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ ℚ) (xs.map (X : σ → MvPolynomial σ ℚ)) := by
  classical
  constructor
  intro k hk
  have hk' : k < xs.length := by simpa using hk
  have hnot : xs[k] ∉ xs.take k := by
    intro hm
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hm
    have hjk : j < k := by
      have hj' : j < min k xs.length := by simpa only [List.length_take] using hj
      exact lt_of_lt_of_le hj' (min_le_left _ _)
    have hjlen : j < xs.length := lt_trans hjk hk'
    have he : xs[j] = xs[k] := by simpa only [List.getElem_take] using hje
    exact (Nat.ne_of_lt hjk) ((List.getElem_inj hxs).mp he)
  have heq : Ideal.ofList ((xs.map (X : σ → MvPolynomial σ ℚ)).take k) =
      variablesIdeal {i | i ∈ xs.take k} := by
    unfold Ideal.ofList variablesIdeal
    congr 1
    ext p
    simp only [← List.map_take, List.mem_map, Set.mem_image, Set.mem_setOf_eq]
  rw [heq, ideal_smul_top_self]
  simpa only [List.getElem_map] using coordinate_regular_mod_variables {i | i ∈ xs.take k} hnot


end StuckyFormalization.ParameterSequence


namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_singularCoefficient_formula (c : ℚ) (r : ℕ) (hr : 0 < r) :
    C c * (∑ i : ι, singularCoefficient c r i) =
      (C c * (Fintype.card ι : MvPolynomial ι ℚ) - (r : MvPolynomial ι ℚ)) * invariantCoefficient c r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let v := invariantCoefficient (ι := ι) c (k + 1)
  let s := ∑ i : ι, X i * PowerSeries.coeff k (auxiliarySeries c i)
  have hlinear (i : ι) : singularCoefficient c (k + 1) i =
      v + X i * PowerSeries.coeff k (auxiliarySeries c i) := by
    have h := congr_arg (PowerSeries.coeff (k + 1)) (auxiliary_linear c i)
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    change singularCoefficient c (k + 1) i -
      X i * PowerSeries.coeff k (auxiliarySeries c i) = v at h
    exact sub_eq_iff_eq_add.mp h
  have hsum : (∑ i : ι, singularCoefficient c (k + 1) i) =
      (Fintype.card ι : MvPolynomial ι ℚ) * v + s := by
    simp_rw [hlinear]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hd := congr_arg (PowerSeries.coeff k) (derivative_constant_weight (ι := ι) c)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hd
  simp only [map_sum, PowerSeries.coeff_C_mul] at hd
  change v * ((k : MvPolynomial ι ℚ) + 1) = C (-c) * s at hd
  calc
    _ = C c * ((Fintype.card ι : MvPolynomial ι ℚ) * v + s) := by rw [hsum]
    _ = (C c * (Fintype.card ι : MvPolynomial ι ℚ) - ((k : MvPolynomial ι ℚ) + 1)) * v := by
      rw [map_neg] at hd
      linear_combination hd
    _ = _ := by simp only [v, Nat.cast_succ]

noncomputable def singularMoment (c : ℚ) (r k : ℕ) : MvPolynomial ι ℚ :=
  ∑ i : ι, X i ^ k * singularCoefficient c r i

lemma singularMoment_symmetric (c : ℚ) (r k : ℕ) :
    (singularMoment (ι := ι) c r k).IsSymmetric := by
  intro τ
  unfold singularMoment
  simp only [map_sum, map_mul, map_pow, rename_X, rename_singularCoefficient]
  exact Equiv.sum_comp τ (fun i => (X i : MvPolynomial ι ℚ) ^ k * singularCoefficient c r i)

lemma singularMoment_zero (c : ℚ) (r : ℕ) :
    singularMoment (ι := ι) c r 0 = ∑ i : ι, singularCoefficient c r i := by
  simp [singularMoment]

theorem singularMoment_succ (c : ℚ) (r k : ℕ) :
    singularMoment (ι := ι) c r (k + 1) =
      singularMoment c (r + 1) k - psum ι ℚ k * invariantCoefficient c (r + 1) := by
  have hlinear (i : ι) : X i * singularCoefficient c r i =
      singularCoefficient c (r + 1) i - invariantCoefficient c (r + 1) := by
    have h := congr_arg (PowerSeries.coeff (r + 1)) (auxiliary_linear c i)
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    change singularCoefficient c (r + 1) i - X i * singularCoefficient c r i =
      invariantCoefficient c (r + 1) at h
    linear_combination -h
  unfold singularMoment psum
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pow_succ, mul_assoc, hlinear]
  ring

noncomputable def invariantCoefficientSym (c : ℚ) (r : ℕ) : symmetricSubalgebra ι ℚ :=
  ⟨invariantCoefficient c r, invariantCoefficient_symmetric c r⟩

noncomputable def singularMomentSym (c : ℚ) (r k : ℕ) : symmetricSubalgebra ι ℚ :=
  ⟨singularMoment c r k, singularMoment_symmetric c r k⟩

noncomputable def tailSymmetricIdeal (c : ℚ) (b : ℕ) : Ideal (symmetricSubalgebra ι ℚ) :=
  Ideal.span (Set.range (fun r : {r : ℕ // b < r} => invariantCoefficientSym (ι := ι) c r))

theorem singularMomentSym_mem_tail (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) :
    ∀ k r, b ≤ r → singularMomentSym (ι := ι) c r k ∈ tailSymmetricIdeal c b := by
  intro k
  induction k with
  | zero =>
      intro r hr
      by_cases heq : r = b
      · subst r
        have hz : singularMomentSym (ι := ι) c b 0 = 0 := by
          apply Subtype.ext
          exact (singularMoment_zero c b).trans (sum_singularCoefficient c b hb hc hc0)
        rw [hz]
        exact Ideal.zero_mem _
      · have hbr : b < r := lt_of_le_of_ne hr (Ne.symm heq)
        have hg : invariantCoefficientSym (ι := ι) c r ∈ tailSymmetricIdeal c b :=
          Ideal.subset_span ⟨⟨r, hbr⟩, rfl⟩
        have hf := sum_singularCoefficient_formula (ι := ι) c r (lt_of_lt_of_le hb hr)
        have hinv : C (1 / c) * C c = (1 : MvPolynomial ι ℚ) := by
          rw [← map_mul, one_div_mul_cancel hc0, map_one]
        have he : singularMomentSym (ι := ι) c r 0 =
            algebraMap ℚ (symmetricSubalgebra ι ℚ) (1 / c) *
              (algebraMap ℚ (symmetricSubalgebra ι ℚ) c *
                (Fintype.card ι : symmetricSubalgebra ι ℚ) - (r : symmetricSubalgebra ι ℚ)) *
                invariantCoefficientSym c r := by
          apply Subtype.ext
          change singularMoment c r 0 = C (1 / c) *
            (C c * (Fintype.card ι : MvPolynomial ι ℚ) - (r : MvPolynomial ι ℚ)) *
            invariantCoefficient c r
          rw [singularMoment_zero, mul_assoc, ← hf, ← mul_assoc, hinv, one_mul]
        rw [he]
        exact Ideal.mul_mem_left _ _ hg
  | succ k ih =>
      intro r hr
      have hgr : invariantCoefficientSym (ι := ι) c (r + 1) ∈ tailSymmetricIdeal c b :=
        Ideal.subset_span ⟨⟨r + 1, by omega⟩, rfl⟩
      have he : singularMomentSym (ι := ι) c r (k + 1) =
          singularMomentSym c (r + 1) k -
            (⟨psum ι ℚ k, psum_isSymmetric ι ℚ k⟩ : symmetricSubalgebra ι ℚ) *
              invariantCoefficientSym c (r + 1) := by
        apply Subtype.ext
        exact singularMoment_succ c r k
      rw [he]
      exact Ideal.sub_mem _ (ih (r + 1) (by omega)) (Ideal.mul_mem_left _ _ hgr)


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem esymm_mem_of_psums (A : Subalgebra ℚ (MvPolynomial ι ℚ))
    (hp : ∀ k, psum ι ℚ k ∈ A) : ∀ k, esymm ι ℚ k ∈ A := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using A.one_mem
    have hm : (k : MvPolynomial ι ℚ) * esymm ι ℚ k ∈ A := by
      rw [mul_esymm_eq_sum]
      apply A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
      apply A.sum_mem
      intro ij hij
      exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
        (ih ij.1 (mem_filter.mp hij).2)) (hp ij.2)
    have hinv : (C (1 / (k : ℚ)) : MvPolynomial ι ℚ) * k = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← map_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hk), map_one]
    have hh := A.mul_mem (A.algebraMap_mem (1 / (k : ℚ))) hm
    simpa only [MvPolynomial.algebraMap_eq, mul_assoc, ← mul_assoc, hinv, one_mul] using hh

theorem symmetric_mem_of_psums (A : Subalgebra ℚ (MvPolynomial ι ℚ))
    (hA : ∀ k, psum ι ℚ k ∈ A) (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) : p ∈ A := by
  let N := Fintype.card ι
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := ι) ℚ (n := N) le_rfl ⟨p, hp⟩
  have hmaps : (symmetricSubalgebra ι ℚ).val.comp (esymmAlgHom ι ℚ N) =
      aeval (fun i : Fin N => esymm ι ℚ (i.1 + 1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [esymmAlgHom]
  have hqval := congr_arg Subtype.val hq
  change ((symmetricSubalgebra ι ℚ).val.comp (esymmAlgHom ι ℚ N)) q = p at hqval
  rw [hmaps] at hqval
  rw [← hqval]
  clear hq hqval
  induction q using MvPolynomial.induction_on with
  | C r => simpa only [aeval_C] using A.algebraMap_mem r
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact A.mul_mem hp (esymm_mem_of_psums A hA _)

theorem symmetricSubalgebra_eq_adjoin_psum :
    symmetricSubalgebra ι ℚ = Algebra.adjoin ℚ (Set.range (psum ι ℚ)) := by
  apply le_antisymm
  · intro p hp
    apply symmetric_mem_of_psums (Algebra.adjoin ℚ (Set.range (psum ι ℚ))) ?_ p hp
    intro k
    exact Algebra.subset_adjoin (Set.mem_range_self k)
  · apply Algebra.adjoin_le
    rintro _ ⟨k, rfl⟩
    exact psum_isSymmetric ι ℚ k


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def reynolds (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  (1 / (Fintype.card (Equiv.Perm ι) : ℚ)) • ∑ τ : Equiv.Perm ι, rename τ p

theorem reynolds_symmetric (p : MvPolynomial ι ℚ) : (reynolds p).IsSymmetric := by
  intro σ
  unfold reynolds
  rw [map_smul, map_sum]
  congr 1
  simp_rw [rename_rename]
  change (∑ τ : Equiv.Perm ι, rename (σ * τ) p) = ∑ τ : Equiv.Perm ι, rename τ p
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm ι => rename τ p)


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dunkl_of_symmetric (c : ℚ) (i : ι) (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    dunkl c i p = pderiv i p := by
  unfold dunkl
  have hz : (∑ j ∈ univ.erase i, dividedDifference i j p) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact dividedDifference_eq_zero_of_invariant (ne_of_mem_erase hj).symm p (hp (Equiv.swap i j))
  rw [hz, mul_zero, sub_zero]

lemma dunkl_symmetric_mul (c : ℚ) (i : ι) (p q : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    dunkl c i (p * q) = p * dunkl c i q + pderiv i p * q :=
  dunkl_mul_invariant c i p q (fun j => hp (Equiv.swap i j))

lemma partial_invariantCoefficient_succ (c : ℚ) (r : ℕ) (i : ι) :
    pderiv i (invariantCoefficient c (r + 1)) = C (-c) * singularCoefficient c r i := by
  unfold invariantCoefficient
  rw [← coeff_coefficientDeriv, partial_weightedSeries, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rfl

lemma dunkl_invariantCoefficient_succ (c : ℚ) (r : ℕ) (i : ι) :
    dunkl c i (invariantCoefficient c (r + 1)) = C (-c) * singularCoefficient c r i := by
  rw [dunkl_of_symmetric c i _ (invariantCoefficient_symmetric c (r + 1)),
    partial_invariantCoefficient_succ]

lemma dunkl_sum_singularCoefficient (c : ℚ) (r : ℕ) (i : ι) :
    dunkl c i (∑ j : ι, singularCoefficient c r j) = dunkl c i (singularCoefficient c r i) := by
  rw [dunkl_sum]
  apply sum_eq_single i
  · intro j hj hji
    exact dunkl_singular_other c r hji
  · simp

theorem dunkl_singularCoefficient_self (c : ℚ) (hc0 : c ≠ 0) (r : ℕ) (i : ι) :
    dunkl c i (singularCoefficient c (r + 1) i) =
      C ((r : ℚ) + 1 - c * Fintype.card ι) * singularCoefficient c r i := by
  have hsum := sum_singularCoefficient_formula (ι := ι) c (r + 1) (by omega)
  have hconst : C c * (Fintype.card ι : MvPolynomial ι ℚ) - ((r + 1 : ℕ) : MvPolynomial ι ℚ) =
      C (c * Fintype.card ι - ((r : ℚ) + 1)) := by
    simp only [map_sub, map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
  rw [hconst] at hsum
  have h := congr_arg (dunkl c i) hsum
  rw [dunkl_C_mul, dunkl_C_mul, dunkl_sum_singularCoefficient,
    dunkl_invariantCoefficient_succ] at h
  have hcc : (C c : MvPolynomial ι ℚ) ≠ 0 := by
    intro hz
    apply hc0
    simpa using congr_arg constantCoeff hz
  apply mul_left_cancel₀ hcc
  rw [h]
  simp only [map_sub, map_mul, map_add, map_one, map_natCast, map_neg]
  ring

noncomputable def uncenteredLaplacian (c : ℚ) : Module.End ℚ (MvPolynomial ι ℚ) :=
  ∑ i : ι, (dunklLinear c i).comp (dunklLinear c i)

lemma uncenteredLaplacian_apply (c : ℚ) (p : MvPolynomial ι ℚ) :
    uncenteredLaplacian c p = ∑ i : ι, dunkl c i (dunkl c i p) := by
  simp [uncenteredLaplacian, dunklLinear]

theorem uncenteredLaplacian_invariantCoefficient (c : ℚ) (hc0 : c ≠ 0) (r : ℕ) (hr : 0 < r) :
    uncenteredLaplacian (ι := ι) c (invariantCoefficient c (r + 2)) =
      C (((r : ℚ) + 1 - c * Fintype.card ι) *
        ((r : ℚ) - c * Fintype.card ι)) * invariantCoefficient c r := by
  rw [uncenteredLaplacian_apply]
  simp_rw [show r + 2 = (r + 1) + 1 by omega, dunkl_invariantCoefficient_succ,
    dunkl_C_mul, dunkl_singularCoefficient_self c hc0]
  rw [← mul_sum, ← mul_sum, ← mul_assoc, ← map_mul]
  have hf := sum_singularCoefficient_formula (ι := ι) c r hr
  have hcc : (C c : MvPolynomial ι ℚ) ≠ 0 := by
    intro hz
    apply hc0
    simpa using congr_arg constantCoeff hz
  apply mul_left_cancel₀ hcc
  calc
    _ = C ((-c) * ((r : ℚ) + 1 - c * Fintype.card ι)) *
        (C c * ∑ i : ι, singularCoefficient c r i) := by ring
    _ = _ := by
      rw [hf]
      simp only [map_sub, map_add, map_mul, map_natCast, map_one, map_neg]
      ring

theorem uncenteredLaplacian_mul_symmetric (c : ℚ) (p q : MvPolynomial ι ℚ)
    (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    uncenteredLaplacian c (p * q) = p * uncenteredLaplacian c q +
      q * uncenteredLaplacian c p + 2 * ∑ i : ι, pderiv i p * pderiv i q := by
  have hi (i : ι) : dunkl c i (dunkl c i (p * q)) =
      p * dunkl c i (dunkl c i q) + q * dunkl c i (dunkl c i p) +
        2 * (pderiv i p * pderiv i q) := by
    rw [dunkl_symmetric_mul c i p q hp, dunkl_add,
      dunkl_symmetric_mul c i p _ hp]
    have he : pderiv i p * q = q * dunkl c i p := by rw [dunkl_of_symmetric c i p hp]; ring
    rw [he, dunkl_symmetric_mul c i q _ hq,
      dunkl_of_symmetric c i p hp, dunkl_of_symmetric c i q hq]
    ring
  simp only [uncenteredLaplacian_apply]
  simp_rw [hi]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]


end StuckyFormalization


namespace StuckyFormalization

open Finset

theorem sum_centered_squares {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℚ A]
    (D : ι → A) (ha : 0 < Fintype.card ι) :
    (∑ i : ι, (D i - (1 / (Fintype.card ι : ℚ)) • ∑ j, D j) *
      (D i - (1 / (Fintype.card ι : ℚ)) • ∑ j, D j)) =
      (∑ i : ι, D i * D i) - (1 / (Fintype.card ι : ℚ)) • ((∑ j, D j) * ∑ j, D j) := by
  let T := ∑ j, D j
  let r : ℚ := 1 / (Fintype.card ι : ℚ)
  have hr : (Fintype.card ι : ℚ) * (r * r) = r := by
    dsimp only [r]
    field_simp [Nat.cast_ne_zero.mpr ha.ne']
  have hi (i : ι) : (D i - r • T) * (D i - r • T) =
      D i * D i - r • (D i * T) - r • (T * D i) + (r * r) • (T * T) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    abel
  change (∑ i : ι, (D i - r • T) * (D i - r • T)) = (∑ i : ι, D i * D i) - r • (T * T)
  calc
    _ = (∑ i : ι, D i * D i) - r • (T * T) - r • (T * T) +
        ((Fintype.card ι : ℚ) * (r * r)) • (T * T) := by
      simp_rw [hi]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum,
        ← sum_mul, ← mul_sum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    _ = _ := by rw [hr]; abel


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def totalDunklLinear (c : ℚ) : Module.End ℚ (MvPolynomial ι ℚ) :=
  ∑ i : ι, dunklLinear c i

lemma totalDunklLinear_apply (c : ℚ) (p : MvPolynomial ι ℚ) :
    totalDunklLinear c p = totalDunkl c p := by
  simp [totalDunklLinear, totalDunkl, dunklLinear]

theorem centeredLaplacian_eq_uncentered (c : ℚ) (ha : 0 < Fintype.card ι) :
    centeredLaplacian (ι := ι) c = uncenteredLaplacian c -
      (1 / (Fintype.card ι : ℚ)) • (totalDunklLinear c * totalDunklLinear c) := by
  change (∑ i : ι, (dunklLinear c i - (1 / (Fintype.card ι : ℚ)) • ∑ j, dunklLinear c j) *
      (dunklLinear c i - (1 / (Fintype.card ι : ℚ)) • ∑ j, dunklLinear c j)) =
    (∑ i : ι, dunklLinear c i * dunklLinear c i) -
      (1 / (Fintype.card ι : ℚ)) • ((∑ j, dunklLinear c j) * ∑ j, dunklLinear c j)
  exact sum_centered_squares (fun i : ι => dunklLinear c i) ha

lemma centeredLaplacian_eq_uncentered_apply (c : ℚ) (ha : 0 < Fintype.card ι)
    (p : MvPolynomial ι ℚ) :
    centeredLaplacian c p = uncenteredLaplacian c p -
      inverseCard * totalDunkl c (totalDunkl c p) := by
  rw [centeredLaplacian_eq_uncentered c ha]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    totalDunklLinear_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, inverseCard]
  rw [Module.algebraMap_end_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]

lemma totalDunkl_invariantCoefficient_succ (c : ℚ) (r : ℕ) :
    totalDunkl (ι := ι) c (invariantCoefficient c (r + 1)) =
      C (-c) * singularMoment c r 0 := by
  unfold totalDunkl
  simp_rw [dunkl_invariantCoefficient_succ]
  rw [← mul_sum, singularMoment_zero]

lemma totalDunkl_invariantCoefficient_succ_of_pos (c : ℚ) (r : ℕ) (hr : 0 < r) :
    totalDunkl (ι := ι) c (invariantCoefficient c (r + 1)) =
      C ((r : ℚ) - c * Fintype.card ι) * invariantCoefficient c r := by
  rw [totalDunkl_invariantCoefficient_succ, singularMoment_zero, map_neg, neg_mul]
  rw [sum_singularCoefficient_formula c r hr]
  simp only [map_sub, map_mul, map_natCast]
  ring

theorem centeredLaplacian_invariantCoefficient (c : ℚ) (hc0 : c ≠ 0)
    (ha : 0 < Fintype.card ι) (r : ℕ) (hr : 0 < r) :
    centeredLaplacian (ι := ι) c (invariantCoefficient c (r + 2)) =
      C ((1 - 1 / (Fintype.card ι : ℚ)) *
        ((r : ℚ) + 1 - c * Fintype.card ι) * ((r : ℚ) - c * Fintype.card ι)) *
        invariantCoefficient c r := by
  rw [centeredLaplacian_eq_uncentered_apply c ha,
    uncenteredLaplacian_invariantCoefficient c hc0 r hr]
  have h1 := totalDunkl_invariantCoefficient_succ_of_pos (ι := ι) c (r + 1) (by omega)
  rw [show (r + 1) + 1 = r + 2 by omega] at h1
  rw [h1]
  have hscalar (s : ℚ) (p : MvPolynomial ι ℚ) :
      totalDunkl c (C s * p) = C s * totalDunkl c p := by
    unfold totalDunkl
    simp_rw [dunkl_C_mul]
    rw [mul_sum]
  rw [hscalar, totalDunkl_invariantCoefficient_succ_of_pos c r hr]
  simp only [inverseCard, map_sub, map_mul, map_one, map_add, map_natCast,
    Nat.cast_add, Nat.cast_one]
  ring


end StuckyFormalization

namespace StuckyFormalization

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def tailFullIdeal (b : ℕ) : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range (fun r : {r : ℕ // b < r} =>
    invariantCoefficient (ι := ι) ((b : ℚ) / Fintype.card ι) r) ∪ {diagonal})

lemma polynomial_of_coeff_tail {A : Type*} [CommRing A]
    (F : PowerSeries A) (b : ℕ) (ht : ∀ r, b < r → PowerSeries.coeff r F = 0) :
    ∃ H : Polynomial A, (H : PowerSeries A) = F := by
  refine ⟨PowerSeries.trunc (b + 1) F, ?_⟩
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · exact (ht n (by omega)).symm

theorem tail_common_zero {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : ℕ) (ha : 0 < Fintype.card ι) (hc : (Fintype.card ι).Coprime b)
    (x : ι → K) (hcenter : (∑ i, x i) = 0)
    (hz : ∀ r, b < r → MvPolynomial.aeval x
      (invariantCoefficient ((b : ℚ) / Fintype.card ι) r) = 0) : ∀ i, x i = 0 := by
  classical
  let φ : MvPolynomial ι ℚ →+* K := (MvPolynomial.aeval x).toRingHom
  let F := PowerSeries.map φ (weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι))
  have ht (r : ℕ) (hr : b < r) : PowerSeries.coeff r F = 0 := by
    dsimp only [F]
    rw [PowerSeries.coeff_map]
    exact hz r hr
  obtain ⟨H, hH⟩ := polynomial_of_coeff_tail F b ht
  have hpow : weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι) ^ Fintype.card ι =
      (∏ i, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X)) ^ b :=
    singularProduct_power univ (Fintype.card ι) b ha (fun i : ι => MvPolynomial.X i)
  have hmap := congr_arg (PowerSeries.map φ) hpow
  have hmap' :
      F ^ Fintype.card ι = (∏ i, (1 - PowerSeries.C (x i) * PowerSeries.X)) ^ b := by
    simpa [φ, F] using hmap
  have hpoly : H ^ Fintype.card ι =
      (∏ i, (1 - Polynomial.C (x i) * Polynomial.X)) ^ b := by
    apply Polynomial.coe_injective K
    change Polynomial.coeToPowerSeries.ringHom (H ^ Fintype.card ι) =
      Polynomial.coeToPowerSeries.ringHom ((∏ i, (1 - Polynomial.C (x i) * Polynomial.X)) ^ b)
    simpa only [map_pow, map_prod, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, hH] using hmap'
  exact centered_power_obstruction b x H hc hcenter hpoly

theorem tail_full_quotient_finite (b : ℕ) (ha : 0 < Fintype.card ι)
    (hc : (Fintype.card ι).Coprime b) :
    Module.Finite ℚ (MvPolynomial ι ℚ ⧸ tailFullIdeal (ι := ι) b) := by
  apply finite_quotient_of_origin_only (K := AlgebraicClosure ℚ)
  intro x hx
  have hz := MvPolynomial.mem_zeroLocus_iff.mp hx
  apply tail_common_zero b ha hc x
  · have hmem : (diagonal : MvPolynomial ι ℚ) ∈ tailFullIdeal (ι := ι) b :=
      Ideal.subset_span (Or.inr (Set.mem_singleton _))
    simpa [diagonal] using hz _ hmem
  · intro r hr
    exact hz _ (Ideal.subset_span (Or.inl ⟨⟨r, hr⟩, rfl⟩))


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma reynolds_add (p q : MvPolynomial ι ℚ) : reynolds (p + q) = reynolds p + reynolds q := by
  simp only [reynolds, map_add, sum_add_distrib, smul_add]

lemma reynolds_smul (r : ℚ) (p : MvPolynomial ι ℚ) : reynolds (r • p) = r • reynolds p := by
  simp only [reynolds, map_smul, ← smul_sum]
  exact smul_comm _ _ _

lemma reynolds_zero : reynolds (0 : MvPolynomial ι ℚ) = 0 := by
  simp [reynolds]

lemma reynolds_of_symmetric (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) : reynolds p = p := by
  unfold reynolds
  have hsum : (∑ τ : Equiv.Perm ι, rename τ p) = ∑ _τ : Equiv.Perm ι, p := by
    apply sum_congr rfl
    intro τ hτ
    exact hp τ
  rw [hsum]
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

lemma reynolds_mul_symmetric_right (p q : MvPolynomial ι ℚ) (hq : q.IsSymmetric) :
    reynolds (p * q) = reynolds p * q := by
  unfold reynolds
  have hsum : (∑ τ : Equiv.Perm ι, rename τ (p * q)) =
      ∑ τ : Equiv.Perm ι, rename τ p * q := by
    apply sum_congr rfl
    intro τ hτ
    rw [map_mul, hq τ]
  rw [hsum]
  rw [← sum_mul, smul_mul_assoc]

noncomputable def reynoldsToSym : MvPolynomial ι ℚ →ₗ[ℚ] symmetricSubalgebra ι ℚ where
  toFun p := ⟨reynolds p, reynolds_symmetric p⟩
  map_add' p q := Subtype.ext (reynolds_add p q)
  map_smul' r p := Subtype.ext (reynolds_smul r p)

lemma reynoldsToSym_mul_right (p : MvPolynomial ι ℚ) (q : symmetricSubalgebra ι ℚ) :
    reynoldsToSym (p * q.1) = reynoldsToSym p * q := by
  apply Subtype.ext
  exact reynolds_mul_symmetric_right p q.1 q.2

lemma reynoldsToSym_subtype (p : symmetricSubalgebra ι ℚ) : reynoldsToSym p.1 = p := by
  apply Subtype.ext
  exact reynolds_of_symmetric p.1 p.2

theorem reynolds_mem_span_symmetric (S : Set (symmetricSubalgebra ι ℚ))
    (p : MvPolynomial ι ℚ)
    (hp : p ∈ Ideal.span (((symmetricSubalgebra ι ℚ).val) '' S)) :
    reynoldsToSym p ∈ Ideal.span S := by
  have hall : ∀ q, q ∈ Ideal.span (((symmetricSubalgebra ι ℚ).val) '' S) →
      ∀ r : MvPolynomial ι ℚ, reynoldsToSym (r * q) ∈ Ideal.span S := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
        rcases hq with ⟨s, hs, rfl⟩
        intro r
        change reynoldsToSym (r * s.1) ∈ Ideal.span S
        rw [reynoldsToSym_mul_right]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span hs)
    | zero => intro r; rw [mul_zero, map_zero]; exact Ideal.zero_mem _
    | add p q hp hq ihp ihq =>
        intro r
        rw [mul_add, map_add]
        exact Ideal.add_mem _ (ihp r) (ihq r)
    | smul a q hq ih =>
        intro r
        change reynoldsToSym (r * (a * q)) ∈ Ideal.span S
        rw [← mul_assoc]
        exact ih (r * a)
  simpa only [one_mul] using hall p hp 1

theorem mem_symmetric_span_iff (S : Set (symmetricSubalgebra ι ℚ))
    (p : symmetricSubalgebra ι ℚ) :
    p ∈ Ideal.span S ↔ p.1 ∈ Ideal.span (((symmetricSubalgebra ι ℚ).val) '' S) := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem q hq => exact Ideal.subset_span ⟨q, hq, rfl⟩
    | zero => exact Ideal.zero_mem _
    | add p q hp hq ihp ihq => exact Ideal.add_mem _ ihp ihq
    | smul r p hp ih => exact Ideal.mul_mem_left _ r.1 ih
  · intro hp
    rw [← reynoldsToSym_subtype p]
    exact reynolds_mem_span_symmetric S p.1 hp

noncomputable def symmetricSpanQuotientEmbedding (S : Set (symmetricSubalgebra ι ℚ)) :
    (symmetricSubalgebra ι ℚ ⧸ Ideal.span S) →ₐ[ℚ]
      (MvPolynomial ι ℚ ⧸ Ideal.span (((symmetricSubalgebra ι ℚ).val) '' S)) :=
  Ideal.Quotient.liftₐ (Ideal.span S)
    ((Ideal.Quotient.mkₐ ℚ _).comp (symmetricSubalgebra ι ℚ).val) (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (mem_symmetric_span_iff S p).mp hp)

theorem symmetricSpanQuotientEmbedding_injective (S : Set (symmetricSubalgebra ι ℚ)) :
    Function.Injective (symmetricSpanQuotientEmbedding S) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  induction v using Submodule.Quotient.induction_on with
  | _ p =>
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (mem_symmetric_span_iff S p).mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mp hv

theorem symmetric_span_quotient_finite (S : Set (symmetricSubalgebra ι ℚ))
    [Module.Finite ℚ (MvPolynomial ι ℚ ⧸ Ideal.span (((symmetricSubalgebra ι ℚ).val) '' S))] :
    Module.Finite ℚ (symmetricSubalgebra ι ℚ ⧸ Ideal.span S) := by
  exact Module.Finite.of_injective (symmetricSpanQuotientEmbedding S).toLinearMap
    (symmetricSpanQuotientEmbedding_injective S)


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def diagonalSym : symmetricSubalgebra ι ℚ :=
  ⟨diagonal, rename_diagonal⟩

noncomputable def tailRelationsSym (b : ℕ) : Set (symmetricSubalgebra ι ℚ) :=
  Set.range (fun r : {r : ℕ // b < r} =>
    invariantCoefficientSym (ι := ι) ((b : ℚ) / Fintype.card ι) r) ∪ {diagonalSym}

noncomputable def symmetricTailIdeal (b : ℕ) : Ideal (symmetricSubalgebra ι ℚ) :=
  Ideal.span (tailRelationsSym (ι := ι) b)

lemma tailSymmetricIdeal_le_symmetricTailIdeal (b : ℕ) :
    tailSymmetricIdeal (ι := ι) ((b : ℚ) / Fintype.card ι) b ≤ symmetricTailIdeal b := by
  exact Ideal.span_mono Set.subset_union_left

lemma diagonalSym_mem (b : ℕ) : diagonalSym (ι := ι) ∈ symmetricTailIdeal b :=
  Ideal.subset_span (Or.inr (Set.mem_singleton _))

lemma invariantCoefficientSym_mem (b r : ℕ) (hr : b < r) :
    invariantCoefficientSym (ι := ι) ((b : ℚ) / Fintype.card ι) r ∈ symmetricTailIdeal b :=
  Ideal.subset_span (Or.inl ⟨⟨r, hr⟩, rfl⟩)

lemma tailRelationsSym_image (b : ℕ) :
    Ideal.span (((symmetricSubalgebra ι ℚ).val) '' tailRelationsSym b) = tailFullIdeal (ι := ι) b := by
  unfold tailFullIdeal tailRelationsSym
  congr 1
  simp only [Set.image_union, ← Set.range_comp, Set.image_singleton]
  rfl

theorem symmetric_tail_quotient_finite (b : ℕ) (ha : 0 < Fintype.card ι)
    (hc : (Fintype.card ι).Coprime b) :
    Module.Finite ℚ (symmetricSubalgebra ι ℚ ⧸ symmetricTailIdeal (ι := ι) b) := by
  haveI : Module.Finite ℚ (MvPolynomial ι ℚ ⧸
      Ideal.span (((symmetricSubalgebra ι ℚ).val) '' tailRelationsSym b)) := by
    rw [tailRelationsSym_image]
    exact tail_full_quotient_finite b ha hc
  exact symmetric_span_quotient_finite (tailRelationsSym (ι := ι) b)


end StuckyFormalization


namespace StuckyFormalization

open Finset

lemma coeff_X_derivative {A : Type*} [CommRing A] (F : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative A F) =
      (k : A) * PowerSeries.coeff k F := by
  cases k with
  | zero => simp
  | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [Nat.cast_succ]
      ring

/-- The resonant leading term removes one coefficient from the usual zero block. -/
theorem resonant_tail_vanish {A : Type*} [CommRing A] [Algebra ℚ A]
    (F : PowerSeries A) (U : Polynomial A) (a b : ℕ) (ha : 0 < a)
    (hU : U.natDegree ≤ a) (hU0 : U.coeff 0 = 1)
    (hode : PowerSeries.C (a : A) * (U : PowerSeries A) * PowerSeries.derivative A F =
      PowerSeries.C (b : A) * PowerSeries.derivative A (U : PowerSeries A) * F)
    (hblock : ∀ k, b < k → k < b + a → PowerSeries.coeff k F = 0) :
    ∀ k, b < k → PowerSeries.coeff k F = 0 := by
  have hEuler : PowerSeries.C (a : A) * (U : PowerSeries A) *
      (PowerSeries.X * PowerSeries.derivative A F) =
      PowerSeries.C (b : A) * (PowerSeries.X * PowerSeries.derivative A (U : PowerSeries A)) * F := by
    linear_combination PowerSeries.X * hode
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hbk
    by_cases hsmall : k < b + a
    · exact hblock k hbk hsmall
    have hka : b + a ≤ k := Nat.le_of_not_gt hsmall
    have heq := congr_arg (PowerSeries.coeff k) hEuler
    have heq' : (∑ ij ∈ antidiagonal k,
        ((a : A) * (ij.2 : A) - (b : A) * (ij.1 : A)) *
          U.coeff ij.1 * PowerSeries.coeff ij.2 F) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul] at heq
      simp only [Polynomial.coeff_coe, coeff_X_derivative] at heq
      rw [mul_sum, mul_sum] at heq
      rw [← sub_eq_zero, ← sum_sub_distrib] at heq
      convert heq using 1
      apply sum_congr rfl
      intro ij hij
      ring
    have hsum : (∑ ij ∈ antidiagonal k,
        ((a : A) * (ij.2 : A) - (b : A) * (ij.1 : A)) *
          U.coeff ij.1 * PowerSeries.coeff ij.2 F) =
        ((a : A) * (k : A)) * PowerSeries.coeff k F := by
      trans ((a : A) * (k : A) - (b : A) * ((0 : ℕ) : A)) * U.coeff 0 * PowerSeries.coeff k F
      · apply sum_eq_single (0, k)
        · intro ij hij hne
          obtain ⟨i, j⟩ := ij
          have hij' : i + j = k := mem_antidiagonal.mp hij
          by_cases hi : a < i
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hU.trans_lt hi), mul_zero, zero_mul]
          have hia : i ≤ a := Nat.le_of_not_gt hi
          have hi0 : 0 < i := by
            by_contra hn
            have hi : i = 0 := by omega
            subst i
            exact hne (by simp only [zero_add] at hij'; simp [hij'])
          have hjb : b ≤ j := by omega
          by_cases hj : j = b
          · have hia' : i = a := by omega
            subst i
            subst j
            rw [mul_comm (a : A) (b : A), sub_self, zero_mul, zero_mul]
          · rw [ih j (by omega) (lt_of_le_of_ne hjb (Ne.symm hj)), mul_zero]
        · intro hnot
          exact (hnot (mem_antidiagonal.mpr (by omega))).elim
      · simp only [Nat.cast_zero, mul_zero, sub_zero, hU0, mul_one]
    rw [hsum] at heq'
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le b) hbk
    have hinv : ((a : A) * (k : A)) *
        algebraMap ℚ A (1 / ((a : ℚ) * (k : ℚ))) = 1 := by
      have hrat : ((a : ℚ) * (k : ℚ)) * (1 / ((a : ℚ) * (k : ℚ))) = 1 :=
        mul_one_div_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hk.ne'))
      simpa only [map_mul, map_natCast, map_one] using congr_arg (algebraMap ℚ A) hrat
    calc
      _ = (((a : A) * (k : A)) * PowerSeries.coeff k F) *
          algebraMap ℚ A (1 / ((a : ℚ) * (k : ℚ))) := by rw [mul_right_comm, hinv, one_mul]
      _ = 0 := by rw [heq', zero_mul]


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def restrictSymmetricLinear (D : Module.End ℚ (MvPolynomial ι ℚ))
    (hD : ∀ p, p.IsSymmetric → (D p).IsSymmetric) :
    Module.End ℚ (symmetricSubalgebra ι ℚ) where
  toFun p := ⟨D p.1, hD p.1 p.2⟩
  map_add' p q := Subtype.ext (D.map_add p.1 q.1)
  map_smul' r p := Subtype.ext (D.map_smul r p.1)

@[simp] lemma restrictSymmetricLinear_val (D : Module.End ℚ (MvPolynomial ι ℚ))
    (hD : ∀ p, p.IsSymmetric → (D p).IsSymmetric) (p : symmetricSubalgebra ι ℚ) :
    (restrictSymmetricLinear D hD p).1 = D p.1 := rfl

noncomputable def restrictSymmetricDerivation
    (D : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ))
    (hD : ∀ p, p.IsSymmetric → (D p).IsSymmetric) :
    Derivation ℚ (symmetricSubalgebra ι ℚ) (symmetricSubalgebra ι ℚ) :=
  Derivation.mk' (restrictSymmetricLinear D.toLinearMap hD) (by
    intro p q
    apply Subtype.ext
    exact D.leibniz p.1 q.1)

noncomputable def totalDerivative : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  ∑ i : ι, pderiv i

lemma totalDerivative_apply (p : MvPolynomial ι ℚ) :
    totalDerivative p = ∑ i : ι, pderiv i p := by
  exact derivation_sum_apply univ _ p

lemma totalDerivative_rename (τ : Equiv.Perm ι) (p : MvPolynomial ι ℚ) :
    totalDerivative (rename τ p) = rename τ (totalDerivative p) := by
  rw [totalDerivative_apply, totalDerivative_apply, map_sum]
  calc
    _ = ∑ i : ι, pderiv (τ i) (rename τ p) := (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [pderiv_rename τ.injective]

lemma totalDerivative_symmetric (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    (totalDerivative p).IsSymmetric := by
  intro τ
  rw [← totalDerivative_rename, hp τ]

noncomputable def totalDerivativeSym :
    Derivation ℚ (symmetricSubalgebra ι ℚ) (symmetricSubalgebra ι ℚ) :=
  restrictSymmetricDerivation totalDerivative totalDerivative_symmetric

lemma totalDunkl_of_symmetric (c : ℚ) (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    totalDunkl c p = totalDerivative p := by
  rw [totalDunkl, totalDerivative_apply]
  simp_rw [dunkl_of_symmetric c _ p hp]

noncomputable def gradientDerivation (q : MvPolynomial ι ℚ) :
    Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  ∑ i : ι, pderiv i q • pderiv i

lemma gradientDerivation_apply (p q : MvPolynomial ι ℚ) :
    gradientDerivation q p = ∑ i : ι, pderiv i q * pderiv i p := by
  rw [gradientDerivation, derivation_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

lemma gradientDerivation_rename (τ : Equiv.Perm ι) (p q : MvPolynomial ι ℚ) :
    gradientDerivation (rename τ q) (rename τ p) = rename τ (gradientDerivation q p) := by
  rw [gradientDerivation_apply, gradientDerivation_apply, map_sum]
  calc
    _ = ∑ i : ι, pderiv (τ i) (rename τ q) * pderiv (τ i) (rename τ p) :=
      (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [pderiv_rename τ.injective, map_mul]

lemma gradientDerivation_symmetric (q : MvPolynomial ι ℚ) (hq : q.IsSymmetric)
    (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    (gradientDerivation q p).IsSymmetric := by
  intro τ
  rw [← gradientDerivation_rename, hp τ, hq τ]

noncomputable def gradientDerivationSym (q : symmetricSubalgebra ι ℚ) :
    Derivation ℚ (symmetricSubalgebra ι ℚ) (symmetricSubalgebra ι ℚ) :=
  restrictSymmetricDerivation (gradientDerivation q.1) (gradientDerivation_symmetric q.1 q.2)

theorem symmetric_subalgebra_eq_top_of_psums (B : Subalgebra ℚ (symmetricSubalgebra ι ℚ))
    (hB : ∀ k, (⟨psum ι ℚ k, psum_isSymmetric ι ℚ k⟩ : symmetricSubalgebra ι ℚ) ∈ B) : B = ⊤ := by
  apply top_unique
  intro p hp
  have hm : p.1 ∈ B.map (symmetricSubalgebra ι ℚ).val := by
    apply symmetric_mem_of_psums
    · intro k
      exact ⟨⟨psum ι ℚ k, psum_isSymmetric ι ℚ k⟩, hB k, rfl⟩
    · exact p.2
  obtain ⟨q, hq, heq⟩ := hm
  have hpq : q = p := Subtype.ext heq
  exact hpq ▸ hq

noncomputable def derivationModIdealSubalgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : Derivation ℚ R R) (I : Ideal R) : Subalgebra ℚ R where
  carrier := {p | D p ∈ I}
  algebraMap_mem' r := by
    change D (algebraMap ℚ R r) ∈ I
    rw [D.map_algebraMap]
    exact I.zero_mem
  mul_mem' := by
    intro p q hp hq
    change D (p * q) ∈ I
    rw [D.leibniz]
    exact I.add_mem (I.smul_mem _ hq) (I.smul_mem _ hp)
  add_mem' := by
    intro p q hp hq
    change D (p + q) ∈ I
    rw [map_add]
    exact I.add_mem hp hq


end StuckyFormalization


namespace StuckyFormalization.ParameterSequence

open MvPolynomial RingTheory.Sequence
open scoped TensorProduct

noncomputable def coordinateOrigin (n : ℕ) : Ideal (MvPolynomial (Fin n) ℚ) :=
  RingHom.ker (constantCoeff : MvPolynomial (Fin n) ℚ →+* ℚ)

instance coordinateOrigin_maximal (n : ℕ) : (coordinateOrigin n).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨C r, by simp⟩

lemma X_mem_coordinateOrigin (n : ℕ) (i : Fin n) :
    (X i : MvPolynomial (Fin n) ℚ) ∈ coordinateOrigin n := by
  change constantCoeff (X i : MvPolynomial (Fin n) ℚ) = 0
  simp

abbrev LocalPolynomial (n : ℕ) := Localization.AtPrime (coordinateOrigin n)

noncomputable def localCoordinates (n : ℕ) : List (LocalPolynomial n) :=
  ((List.finRange n).map (X : Fin n → MvPolynomial (Fin n) ℚ)).map
    (algebraMap (MvPolynomial (Fin n) ℚ) (LocalPolynomial n))

lemma localCoordinates_length (n : ℕ) : (localCoordinates n).length = n := by
  simp [localCoordinates]

lemma localCoordinates_mem_maximal (n : ℕ) :
    ∀ x ∈ localCoordinates n, x ∈ IsLocalRing.maximalIdeal (LocalPolynomial n) := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalPolynomial n)
    (coordinateOrigin n) (X i)).mpr (X_mem_coordinateOrigin n i)

theorem localCoordinates_regular (n : ℕ) :
    IsRegular (LocalPolynomial n) (localCoordinates n) := by
  let R := MvPolynomial (Fin n) ℚ
  let A := LocalPolynomial n
  let xs := (List.finRange n).map (X : Fin n → R)
  have hcoords : IsWeaklyRegular R xs := coordinate_list_weakly_regular _ (List.nodup_finRange n)
  have ht : IsWeaklyRegular (A ⊗[R] R) xs := hcoords.isWeaklyRegular_lTensor
  have hA : IsWeaklyRegular A xs := ((TensorProduct.rid R A).isWeaklyRegular_congr xs).mp ht
  have hm : IsWeaklyRegular A (xs.map (algebraMap R A)) :=
    (isWeaklyRegular_map_algebraMap_iff A A xs).mpr hA
  exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (localCoordinates_mem_maximal n)).mpr hm


end StuckyFormalization.ParameterSequence


namespace StuckyFormalization.ParameterSequence

open IsLocalRing

theorem localized_radical_eq_maximal {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : Ideal R) [m.IsMaximal] (J : Ideal R) (hJ : J ≤ m)
    [Module.Finite ℚ (R ⧸ J)] :
    (J.map (algebraMap R (Localization.AtPrime m))).radical =
      maximalIdeal (Localization.AtPrime m) := by
  let A := Localization.AtPrime m
  letI : IsArtinianRing (R ⧸ J) := IsArtinianRing.of_finite ℚ (R ⧸ J)
  have hmap : J.map (algebraMap R A) ≤ maximalIdeal A := by
    apply Ideal.map_le_iff_le_comap.mpr
    simpa only [← Ideal.under_def,
      IsLocalization.AtPrime.under_maximalIdeal A m] using hJ
  apply le_antisymm
  · exact (Ideal.IsPrime.isRadical (maximalIdeal.isMaximal A).isPrime).radical_le_iff.mpr hmap
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro q ⟨hJq, hq⟩
    letI := hq
    let p := q.comap (algebraMap R A)
    have hJp : J ≤ p := Ideal.map_le_iff_le_comap.mp hJq
    haveI : p.IsPrime := Ideal.comap_isPrime _ _
    haveI : (p.map (Ideal.Quotient.mk J)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJp
    have hpmax : p.IsMaximal := by
      have hm : (p.map (Ideal.Quotient.mk J)).IsMaximal := inferInstance
      have hcomax := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J)
        (Ideal.Quotient.mk_surjective) (K := p.map (Ideal.Quotient.mk J))
      simpa only [Ideal.comap_map_mk hJp] using hcomax
    have hpm : p ≤ m := by
      have hle := Ideal.comap_mono (IsLocalRing.le_maximalIdeal hq.ne_top)
        (f := algebraMap R A)
      simpa only [← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal A m] using hle
    have hpeq : p = m := hpmax.eq_of_le (inferInstance : m.IsMaximal).ne_top hpm
    have hqeq : q = maximalIdeal A := by
      apply (IsLocalization.orderEmbedding m.primeCompl A).injective
      change p = (maximalIdeal A).under R
      rw [IsLocalization.AtPrime.under_maximalIdeal A m]
      exact hpeq
    exact hqeq ▸ le_rfl


end StuckyFormalization.ParameterSequence


namespace StuckyFormalization

open Finset MvPolynomial

theorem derivation_power_relation {S R : Type*} [CommRing S] [CommRing R] [IsDomain R]
    [Algebra S R] (D : Derivation S R R) (F U : R) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hF : F ≠ 0) (hpow : F ^ a = U ^ b) :
    (a : R) * U * D F = (b : R) * D U * F := by
  have hd := congr_arg D hpow
  simp only [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hd
  have hd' : (a : R) * F ^ (a - 1) * D F = (b : R) * U ^ (b - 1) * D U := by
    simpa only [mul_assoc] using hd
  have haeq : F ^ (a - 1) * F = F ^ a := by rw [← pow_succ]; congr 1; omega
  have hbeq : U ^ (b - 1) * U = U ^ b := by rw [← pow_succ]; congr 1; omega
  apply mul_left_cancel₀ (pow_ne_zero a hF)
  calc
    _ = U * ((a : R) * F ^ (a - 1) * D F) * F := by rw [← haeq]; ring
    _ = U * ((b : R) * U ^ (b - 1) * D U) * F := by rw [hd']
    _ = U ^ b * ((b : R) * D U * F) := by rw [← hbeq]; ring
    _ = _ := by rw [hpow]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def coordinateProduct : Polynomial (MvPolynomial ι ℚ) :=
  ∏ i : ι, (1 - Polynomial.C (X i) * Polynomial.X)

lemma coordinateProduct_coeff_zero : (coordinateProduct (ι := ι)).coeff 0 = 1 := by
  simp [coordinateProduct, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]

lemma coordinateProduct_natDegree_le : (coordinateProduct (ι := ι)).natDegree ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ i : ι, (1 - Polynomial.C (X i : MvPolynomial ι ℚ) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : ι, 1 := by
      apply sum_le_sum
      intro i hi
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        (by simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (X i : MvPolynomial ι ℚ) 1))
    _ = _ := by simp

theorem invariant_series_differential (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b) :
    PowerSeries.C (Fintype.card ι : MvPolynomial ι ℚ) *
        (coordinateProduct (ι := ι) : PowerSeries (MvPolynomial ι ℚ)) *
          PowerSeries.derivative _ (weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι)) =
      PowerSeries.C (b : MvPolynomial ι ℚ) *
        PowerSeries.derivative _ (coordinateProduct (ι := ι) : PowerSeries (MvPolynomial ι ℚ)) *
          weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι) := by
  let F := weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι)
  let U : PowerSeries (MvPolynomial ι ℚ) :=
    (coordinateProduct (ι := ι) : PowerSeries (MvPolynomial ι ℚ))
  have hpow : F ^ Fintype.card ι = U ^ b := by
    have hraw : F ^ Fintype.card ι =
        (∏ i : ι, (1 - PowerSeries.C (X i : MvPolynomial ι ℚ) * PowerSeries.X)) ^ b :=
      singularProduct_power univ (Fintype.card ι) b ha (fun i : ι => (X i : MvPolynomial ι ℚ))
    have hUco : U = ∏ i : ι, (1 - PowerSeries.C (X i : MvPolynomial ι ℚ) * PowerSeries.X) := by
      change Polynomial.coeToPowerSeries.ringHom (coordinateProduct (ι := ι)) = _
      simp only [coordinateProduct, map_prod, map_sub, map_one, map_mul,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hUco]
    exact hraw
  have hU : U ≠ 0 := by
    intro hz
    have h := congr_arg (PowerSeries.coeff 0) hz
    have h1 : (1 : MvPolynomial ι ℚ) = 0 := by
      simpa only [U, Polynomial.coeff_coe, coordinateProduct_coeff_zero, map_zero] using h
    exact one_ne_zero h1
  have hF : F ≠ 0 := by
    intro hz
    rw [hz, zero_pow ha.ne'] at hpow
    exact pow_ne_zero b hU hpow.symm
  have h := derivation_power_relation (PowerSeries.derivative (MvPolynomial ι ℚ))
    F U (Fintype.card ι) b ha hb hF hpow
  simpa only [map_natCast] using h

noncomputable def finiteTailRelations (b : ℕ) : Set (MvPolynomial ι ℚ) :=
  Set.range (fun i : Fin (Fintype.card ι - 1) =>
    invariantCoefficient (ι := ι) ((b : ℚ) / Fintype.card ι) (b + 1 + i.1)) ∪ {diagonal}

noncomputable def finiteTailIdeal (b : ℕ) : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (finiteTailRelations (ι := ι) b)

theorem invariantCoefficient_mem_finiteTailIdeal (b : ℕ) (ha : 0 < Fintype.card ι)
    (hb : 0 < b) (r : ℕ) (hr : b < r) :
    invariantCoefficient ((b : ℚ) / Fintype.card ι) r ∈ finiteTailIdeal (ι := ι) b := by
  let φ := Ideal.Quotient.mkₐ ℚ (finiteTailIdeal (ι := ι) b)
  let F := PowerSeries.map φ.toRingHom (weightedSeries (fun _ : ι => (b : ℚ) / Fintype.card ι))
  let U := Polynomial.map φ.toRingHom (coordinateProduct (ι := ι))
  have hU : U.natDegree ≤ Fintype.card ι :=
    Polynomial.natDegree_map_le.trans coordinateProduct_natDegree_le
  have hU0 : U.coeff 0 = 1 := by
    simp only [U, Polynomial.coeff_map, coordinateProduct_coeff_zero, map_one]
  have hode : PowerSeries.C (Fintype.card ι : MvPolynomial ι ℚ ⧸ finiteTailIdeal b) *
      (U : PowerSeries _) * PowerSeries.derivative _ F =
        PowerSeries.C (b : MvPolynomial ι ℚ ⧸ finiteTailIdeal b) *
          PowerSeries.derivative _ (U : PowerSeries _) * F := by
    have h := congr_arg (PowerSeries.map φ.toRingHom) (invariant_series_differential b ha hb)
    simpa only [F, U, map_mul, PowerSeries.map_C, map_natCast, ← derivative_map,
      ← Polynomial.polynomial_map_coe] using h
  have hblock (k : ℕ) (hk : b < k) (hka : k < b + Fintype.card ι) :
      PowerSeries.coeff k F = 0 := by
    dsimp only [F]
    rw [PowerSeries.coeff_map]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hi : k - b - 1 < Fintype.card ι - 1 := by omega
    have heq : b + 1 + (k - b - 1) = k := by omega
    have hm : invariantCoefficient ((b : ℚ) / Fintype.card ι) (b + 1 + (k - b - 1)) ∈
        finiteTailIdeal (ι := ι) b :=
      Ideal.subset_span (Or.inl ⟨⟨k - b - 1, hi⟩, rfl⟩)
    rw [heq] at hm
    exact hm
  have ht := resonant_tail_vanish F U (Fintype.card ι) b ha hU hU0 hode hblock r hr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  dsimp only [F] at ht
  rw [PowerSeries.coeff_map] at ht
  exact ht


end StuckyFormalization


/-
Uses: generic parameter-depth and weighted Hilbert-series lemmas from
proofs/arxiv-2502.06032.lean on upstream/main (Apache-2.0).
@PrimordialAA, merged PR #52063, commit c1ae94d7c10f5b6f5951098c6e86de7e96e40a42.
https://github.com/lefttosolve2/open-math-agents/pull/52063
Only general commutative-algebra prerequisites are reused. The Stucky/Dunkl
construction for arxiv1912 is independently written by d8.
-/
namespace StuckyFormalization.ReusedDepth

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing CategoryTheory
open scoped Classical Pointwise

-- Helper: transport Subsingleton (Ext N Y i) along an isomorphism Y ≃ₗ[R] Z
private lemma subsingleton_ext_of_linearEquiv {R : Type} [CommRing R]
    (N : ModuleCat R) {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (e : Y ≃ₗ[R] Z) (i : ℕ)
    (h : Subsingleton (Abelian.Ext N (ModuleCat.of R Y) i)) :
    Subsingleton (Abelian.Ext N (ModuleCat.of R Z) i) := by
  refine ⟨fun a b => ?_⟩
  let iso := e.toModuleIso
  have h1 : a.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) =
      b.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) := Subsingleton.elim _ _
  have h2 := congrArg (fun x => x.comp (Abelian.Ext.mk₀ iso.hom) (add_zero i)) h1
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id] at h2
  exact h2

-- Substep 3.2: Matsumura Theorem 17.2
lemma length_le_ringKrullDim_quotient_of_isAssociatedPrime
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
      {p : Ideal R}, IsAssociatedPrime p M →
      (∀ r ∈ rs, r ∈ maximalIdeal R) →
      RingTheory.Sequence.IsRegular M rs →
      (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs with
  | nil =>
    intro M _ _ _ p hp _ _
    have hpP : p.IsPrime := hp.1
    have hntr : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.ne_top
    change (0 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (R ⧸ p))
    exact Order.krullDim_nonneg
  | cons x rs ih =>
    intro M _ _ _ p hp hmem hreg
    have hpP : p.IsPrime := hp.1
    have hx_mem : x ∈ maximalIdeal R := hmem x List.mem_cons_self
    have hrs_mem : ∀ r ∈ rs, r ∈ maximalIdeal R :=
      fun r hr => hmem r (List.mem_cons_of_mem x hr)
    rw [isRegular_cons_iff] at hreg
    rcases hreg with ⟨hx_reg, hrs_reg⟩
    have hp' := (isAssociatedPrime_iff (R := R) (M := M) (I := p)).mp hp
    rcases hp'.2 with ⟨y, hy_eq⟩
    have hy_ne : y ≠ 0 := by
      intro h0; subst h0
      apply hp.1.ne_top
      rw [hy_eq, eq_top_iff]
      intro a _; simp [Submodule.mem_colon]
    have hx_nmem : x ∉ p := by
      intro hxp
      rw [hy_eq] at hxp
      have hxy : x • y = 0 := by simpa [Submodule.mem_colon] using hxp
      exact hy_ne (hx_reg.right_eq_zero_of_smul hxy)
    let N : Submodule R M :=
      { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
        add_mem' := fun {m₁ m₂} h1 h2 a ha => by rw [smul_add, h1 a ha, h2 a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c m hm a ha => by rw [smul_comm, hm a ha, smul_zero] }
    have hyN : y ∈ N := fun a ha => by
      rw [hy_eq] at ha; simpa [Submodule.mem_colon] using ha
    have hN_ne : N ≠ ⊥ := fun hbot => hy_ne (by
      have : y ∈ (⊥ : Submodule R M) := hbot ▸ hyN
      simpa using this)
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_nontriv : Nontrivial (QuotSMulTop x N) := by
      apply Submodule.Quotient.nontrivial_iff.mpr
      intro htop
      apply hN_ne
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N hN_fg
      · intro m hm
        have hm' : (⟨m, hm⟩ : N) ∈ x • (⊤ : Submodule R N) := by rw [htop]; trivial
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm' with ⟨⟨n, hn⟩, _, hEq⟩
        have hEq' : x • n = m := congrArg Subtype.val hEq
        rw [← hEq', Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mem_pointwise_smul n x N hn
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hx_mem
    let f : QuotSMulTop x N →ₗ[R] QuotSMulTop x M :=
      Submodule.mapQ (x • (⊤ : Submodule R N)) (x • (⊤ : Submodule R M)) N.subtype (by
        intro z hz
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz with ⟨w, _, rfl⟩
        exact Submodule.smul_mem_pointwise_smul w.1 x ⊤ trivial)
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        have hmem : n.1 ∈ x • (⊤ : Submodule R M) := by
          have : f (Submodule.Quotient.mk n) = 0 := LinearMap.mem_ker.mp hz
          exact (Submodule.Quotient.mk_eq_zero _).mp this
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem with ⟨m, _, hm⟩
        have hmN : m ∈ N := fun a ha => by
          apply hx_reg.right_eq_zero_of_smul
          rw [smul_comm, hm]
          exact n.2 a ha
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨m, hmN⟩, trivial, Subtype.ext hm⟩
    obtain ⟨q, hq_ass⟩ := associatedPrimes.nonempty R (QuotSMulTop x N)
    have hq_assM : IsAssociatedPrime q (QuotSMulTop x M) := hq_ass.map_of_injective f hf_inj
    have hqP : q.IsPrime := hq_ass.1
    have hp_le_q : p ≤ q := by
      have hann := hq_ass.annihilator_le
      intro a ha
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        have : a • n = 0 := Subtype.ext (n.2 a ha)
        rw [this]; exact Submodule.zero_mem _
    have hx_mem_q : x ∈ q := by
      have hann := hq_ass.annihilator_le
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul n x ⊤ trivial
    have hIH := ih hq_assM hrs_mem hrs_reg
    let xbar : R ⧸ p := Ideal.Quotient.mk p x
    have hxbar_ne : xbar ≠ 0 := fun h0 => hx_nmem ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hxbar_nzd : xbar ∈ nonZeroDivisors (R ⧸ p) := mem_nonZeroDivisors_of_ne_zero hxbar_ne
    have hdim1 : ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) + 1 ≤ ringKrullDim (R ⧸ p) :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxbar_nzd
    let φ1 : R ⧸ p →+* R ⧸ q := Ideal.quotientMap q (RingHom.id R) (by simpa using hp_le_q)
    have hφ1_surj : Function.Surjective φ1 := Ideal.quotientMap_surjective Function.surjective_id
    have hker : Ideal.span {xbar} ≤ RingHom.ker φ1 := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem_q
    let φ2 : (R ⧸ p) ⧸ Ideal.span {xbar} →+* R ⧸ q :=
      Ideal.Quotient.lift _ φ1 (fun _ ha => hker ha)
    have hφ2_surj : Function.Surjective φ2 := fun z => by
      rcases hφ1_surj z with ⟨w, rfl⟩
      exact ⟨Ideal.Quotient.mk _ w, rfl⟩
    have hdim2 : ringKrullDim (R ⧸ q) ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) :=
      ringKrullDim_le_of_surjective φ2 hφ2_surj
    have hlen : ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by
      simp [Nat.cast_add]
    rw [hlen]
    exact (add_le_add (hIH.trans hdim2) le_rfl).trans hdim1

-- Substep 3.3 helper: f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
private lemma isSMulRegular_step_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r k : ℕ} (hk : k < r) (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (Set.range f) ≤ p → p = maximalIdeal R)
    (Ik : Ideal R) (hIk_eq : Ik = Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x })
    (hys : ∃ ys : List R, ys.length = r - k ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ik) ys) :
    IsSMulRegular (R ⧸ Ik) (f ⟨k, hk⟩) := by
  rcases hys with ⟨ys, hys_len, hys_mem, hys_reg⟩
  by_contra hnot
  have hmem_compl : f ⟨k, hk⟩ ∈ { x : R | IsSMulRegular (R ⧸ Ik) x }ᶜ := hnot
  rw [← biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ik)] at hmem_compl
  rcases Set.mem_iUnion₂.mp hmem_compl with ⟨p, hp_ass, hfk_p⟩
  have hpP : p.IsPrime := hp_ass.1
  have hdim_ge : ((r - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
    rw [← hys_len]
    exact length_le_ringKrullDim_quotient_of_isAssociatedPrime ys hp_ass hys_mem hys_reg
  have hI_le_p : Ik ≤ p := by
    refine le_trans ?_ hp_ass.annihilator_le
    intro a ha
    rw [Submodule.mem_annihilator]
    intro z _
    induction z using Submodule.Quotient.induction_on with
    | _ b =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ik.mul_mem_right b ha
  let S : Finset (R ⧸ p) :=
    (Finset.univ.filter fun i : Fin r => k < i.1).image (fun i => Ideal.Quotient.mk p (f i))
  have hS_card : S.card ≤ r - k - 1 := by
    calc S.card ≤ (Finset.univ.filter fun i : Fin r => k < i.1).card := Finset.card_image_le
      _ = r - k - 1 := by
        have heq : (Finset.univ.filter fun i : Fin r => k < i.1).card =
            (Finset.Ioo k r).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢; exact ⟨hi.2, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro m hm; simp only [Finset.mem_Ioo] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [heq, Nat.card_Ioo]
  have hloc : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hS_max : (S : Set (R ⧸ p)) ⊆ maximalIdeal (R ⧸ p) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    change Ideal.Quotient.mk p (f i) ∈ maximalIdeal (R ⧸ p)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases Ideal.Quotient.mk_surjective v with ⟨u, rfl⟩
    have h1 : 1 - f i * u ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hv, sub_self]
    have hp_le_m : p ≤ maximalIdeal R := le_maximalIdeal hp_ass.1.ne_top
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).add_mem (hp_le_m h1) ((maximalIdeal R).mul_mem_right u (hf_mem i))
      simp at this
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1m)
  have hdim_quot : ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) ≤ 0 := by
    apply iSup_le
    intro l
    have hlen0 : l.length = 0 := by
      by_contra hne
      have hlt : l.head < l.last := l.strictMono (Fin.pos_of_ne_zero fun h =>
        hne (congrArg Fin.val h))
      let π : R →+* (R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)) :=
        (Ideal.Quotient.mk (Ideal.span (S : Set (R ⧸ p)))).comp (Ideal.Quotient.mk p)
      have hπ_surj : Function.Surjective π :=
        Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      have hall_f : ∀ (Q : PrimeSpectrum ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)))),
          Ideal.comap π Q.asIdeal = maximalIdeal R := by
        intro Q
        apply hf_rad _ (Ideal.comap_isPrime π Q.asIdeal)
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change π (f i) ∈ Q.asIdeal
        by_cases hik : i.1 < k
        · have hmem : f i ∈ Ik := by
            rw [hIk_eq]; exact Ideal.subset_span ⟨i, hik, rfl⟩
          have h0 : Ideal.Quotient.mk p (f i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_p hmem)
          simp [π, h0]
        · by_cases heq : i.1 = k
          · have hfi : f i = f ⟨k, hk⟩ := congrArg f (Fin.ext heq)
            have h0 : Ideal.Quotient.mk p (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (hfi ▸ hfk_p)
            simp [π, h0]
          · have hgt : k < i.1 := by omega
            have hmemS : Ideal.Quotient.mk p (f i) ∈ S :=
              Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
            have h0 : π (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hmemS)
            simp [h0]
      have hEq_comap : Ideal.comap π l.head.asIdeal = Ideal.comap π l.last.asIdeal := by
        rw [hall_f l.head, hall_f l.last]
      have hEq : l.head.asIdeal = l.last.asIdeal := by
        ext z; rcases hπ_surj z with ⟨a, rfl⟩; exact SetLike.ext_iff.mp hEq_comap a
      exact hlt.ne (PrimeSpectrum.ext hEq)
    rw [hlen0]; simp
  have hkrull : ringKrullDim (R ⧸ p) ≤
      ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) :=
    ringKrullDim_le_ringKrullDim_quotient_add_card S
      (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
  have hdim_le : ringKrullDim (R ⧸ p) ≤ ((r - k - 1 : ℕ) : WithBot ℕ∞) := by
    calc ringKrullDim (R ⧸ p)
        ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) := hkrull
      _ ≤ 0 + ((r - k - 1 : ℕ) : WithBot ℕ∞) :=
          add_le_add hdim_quot (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hS_card))
      _ = ((r - k - 1 : ℕ) : WithBot ℕ∞) := zero_add _
  have hbad : r - k ≤ r - k - 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp (hdim_ge.trans hdim_le))
  omega

-- Substep 3.3 main: every prefix f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
lemma isRegular_prefix_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r : ℕ}
    (hdepth : ∃ xs : List R, xs.length = r ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R xs)
    (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (Set.range f) ≤ p → p = maximalIdeal R) :
    ∀ k (hk : k < r),
      IsSMulRegular (R ⧸ Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }) (f ⟨k, hk⟩) := by
  let N := ModuleCat.of R (R ⧸ maximalIdeal R)
  have hN_supp : Module.support R N = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, annihilator_quotient]
  have hsmul_lt_R : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R R)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h1 : (1 : R) ∈ maximalIdeal R • (⊤ : Submodule R R) := by rw [htop]; trivial
    rw [smul_eq_mul, Ideal.mul_top] at h1
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1)
  rcases hdepth with ⟨xs, hxs_len, hxs_mem, hxs_reg⟩
  have hext0 : ∀ i < r, Subsingleton (Abelian.Ext N (ModuleCat.of R R) i) := fun i hi =>
    ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) N hN_supp.subset
      (ModuleCat.of R R) hsmul_lt_R xs hxs_mem hxs_reg i (hxs_len.symm ▸ hi)
  let Iof (k : ℕ) : Ideal R := Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }
  have hind : ∀ k (hk : k ≤ r),
      (∀ i < r - k, Subsingleton (Abelian.Ext N (ModuleCat.of R (R ⧸ Iof k)) i)) ∧
      (∀ j (hj : j < k), IsSMulRegular (R ⧸ Iof j) (f ⟨j, lt_of_lt_of_le hj hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun i hi => ?_, fun j hj => by omega⟩
      have hbot : Iof 0 = ⊥ := by
        simp [Iof]
      let e : R ≃ₗ[R] R ⧸ Iof 0 :=
        ((Submodule.quotEquivOfEq (Iof 0) ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).symm
      exact subsingleton_ext_of_linearEquiv N e i (hext0 i (by omega))
    | succ k ih =>
      obtain ⟨hext_k, hreg_prev⟩ := ih (by omega)
      have hk_lt : k < r := by omega
      have hI_le : Iof k ≤ maximalIdeal R := by
        rw [Ideal.span_le]
        rintro _ ⟨i, _, rfl⟩
        exact hf_mem i
      have hsmul_lt_Mk : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R (R ⧸ Iof k))) < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro htop
        have h1 : (Ideal.Quotient.mk (Iof k) 1 : R ⧸ Iof k) ∈
            maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k)) := by rw [htop]; trivial
        have hcomap : (1 : R) ∈ (maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k))).comap
            (Submodule.mkQ (Iof k)) := h1
        rw [Submodule.comap_smul_top_of_surjective (maximalIdeal R) _
          (Submodule.mkQ_surjective _), Submodule.ker_mkQ] at hcomap
        have hle : maximalIdeal R • (⊤ : Submodule R R) ⊔ Iof k ≤ maximalIdeal R :=
          sup_le (by rw [smul_eq_mul, Ideal.mul_top]) hI_le
        exact (maximalIdeal.isMaximal R).ne_top (by
          rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a (hle hcomap))
      have hys := ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) (r - k)
        (ModuleCat.of R (R ⧸ Iof k)) hsmul_lt_Mk N hN_supp hext_k
      have hfk_reg : IsSMulRegular (R ⧸ Iof k) (f ⟨k, hk_lt⟩) :=
        isSMulRegular_step_of_only_maximalPrime hk_lt f hf_mem hf_rad (Iof k) rfl hys
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have hzero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k i (by omega))
        have hzero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k (i + 1) (by omega))
        have hsub_q : Subsingleton (Abelian.Ext N
            (ModuleCat.of R (QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k))) i) :=
          AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
            ((Abelian.Ext.covariant_sequence_exact₃' N
              (hfk_reg.smulShortComplex_shortExact (M := ModuleCat.of R (R ⧸ Iof k)))) i (i + 1) rfl)
            (hzero1.eq_zero_of_src _) (hzero2.eq_zero_of_tgt _)
        have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk_lt⟩} = Iof (k + 1) := by
          simp only [Iof, ← Ideal.span_union]
          congr 1; ext x
          simp only [Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨⟨k, hk_lt⟩, by simp, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases hik : i.1 < k
            · exact Or.inl ⟨i, hik, rfl⟩
            · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
        have hmap : (f ⟨k, hk_lt⟩ • (⊤ : Submodule R (R ⧸ Iof k))) =
            Submodule.map (Submodule.mkQ (Iof k)) (Iof (k + 1)) := by
          rw [← hsup, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
          ext x
          induction x using Submodule.Quotient.induction_on with
          | _ a =>
            simp only [Submodule.mem_map, Submodule.mkQ_apply, Ideal.mem_span_singleton]
            constructor
            · intro hx
              rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨z, _, hz⟩
              induction z using Submodule.Quotient.induction_on with
              | _ b =>
                refine ⟨f ⟨k, hk_lt⟩ * b, ⟨b, rfl⟩, ?_⟩
                change Ideal.Quotient.mk (Iof k) (f ⟨k, hk_lt⟩ * b) = Ideal.Quotient.mk (Iof k) a
                exact hz
            · rintro ⟨_, ⟨b, rfl⟩, hEq⟩
              rw [← hEq]
              exact Submodule.smul_mem_pointwise_smul (Submodule.Quotient.mk b) (f ⟨k, hk_lt⟩) ⊤ trivial
        let e1 : QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k) ≃ₗ[R] R ⧸ Iof (k + 1) :=
          (Submodule.quotEquivOfEq _ _ hmap).trans
            (Submodule.quotientQuotientEquivQuotient (Iof k) (Iof (k + 1))
              (by rw [← hsup]; exact le_sup_left))
        exact subsingleton_ext_of_linearEquiv N e1 i hsub_q
      · by_cases hjk : j < k
        · exact hreg_prev j hjk
        · have heq : j = k := by omega
          subst heq
          exact hfk_reg
  exact (hind r le_rfl).2

end StuckyFormalization.ReusedDepth



/-
Uses: generic parameter-depth and weighted Hilbert-series lemmas from
proofs/arxiv-2502.06032.lean on upstream/main (Apache-2.0).
@PrimordialAA, merged PR #52063, commit c1ae94d7c10f5b6f5951098c6e86de7e96e40a42.
https://github.com/lefttosolve2/open-math-agents/pull/52063
Only general commutative-algebra prerequisites are reused. The Stucky/Dunkl
construction for arxiv1912 is independently written by d8.
-/
namespace StuckyFormalization.ReusedHilbert

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing
open scoped Classical Pointwise Polynomial

lemma ker_constantCoeff_eq_irrelevant (r : ℕ) :
    RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin r) ℚ →+* ℚ) =
      Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)) := by
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial (Fin r) ℚ,
        q - C (constantCoeff q) ∈ Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ =>
        have : p₁ + p₂ - C (constantCoeff (p₁ + p₂)) =
            (p₁ - C (constantCoeff p₁)) + (p₂ - C (constantCoeff p₂)) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p₁ j _ =>
        simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span ⟨j, rfl⟩)
    have hp0 : constantCoeff p = 0 := hp
    simpa [hp0] using hsub p
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker]


def IsWHomogIdeal {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ I

lemma whomog_comp_mul {σ : Type*} (w : σ → ℕ) (f g : MvPolynomial σ ℚ) (d : ℕ) :
    weightedHomogeneousComponent w d (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        weightedHomogeneousComponent w x.1 f * weightedHomogeneousComponent w x.2 g := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent]
  simp only [coeff_sum, coeff_mul]
  by_cases he : Finsupp.weight w e = d
  · rw [if_pos he]
    have hswap :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e,
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    have hsum_w : Finsupp.weight w a.1 + Finsupp.weight w a.2 = d := by
      rw [← map_add, ha, he]
    rw [Finset.sum_eq_single (Finsupp.weight w a.1, Finsupp.weight w a.2)]
    · simp [coeff_weightedHomogeneousComponent]
    · intro x hx hne
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; exact hne (Prod.ext h1.symm h2.symm)
      · ring
      · ring
      · ring
    · intro hnot
      exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_w)
  · rw [if_neg he]
    symm
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ha
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply he; rw [← ha, map_add, h1, h2, hx]
    · ring
    · ring
    · ring

private lemma whomog_comp_zero_eq_C {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (s : MvPolynomial (Fin r) ℚ) :
    weightedHomogeneousComponent b 0 s = C (constantCoeff s) := by
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_C]
  by_cases he : e = 0
  · subst he; simp [constantCoeff_eq]
  · have hpos : 0 < Finsupp.weight b e := by
      have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
      rcases hne with ⟨j, hj⟩
      have h1 : 0 < e j * b j := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hb j)
      have h2 : e j * b j ≤ ∑ k ∈ e.support, e k * b k :=
        Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) hj
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
      omega
    rw [if_neg (Nat.ne_of_gt hpos), if_neg (Ne.symm he)]

lemma local_to_global_isSMulRegular {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (g0 : MvPolynomial (Fin r) ℚ)
    (m : Ideal (MvPolynomial (Fin r) ℚ))
    (hm_eq : m = Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)))
    [hmP : m.IsPrime]
    (hreg : IsSMulRegular
      (Localization.AtPrime m ⧸ Ideal.map (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m)) I)
      (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m) g0)) :
    IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) g0 := by
  let S := MvPolynomial (Fin r) ℚ
  let R := Localization.AtPrime m
  let ι : S →+* R := algebraMap S R
  intro z₁ z₂ hz
  induction z₁ using Submodule.Quotient.induction_on with
  | _ p₁ =>
    induction z₂ using Submodule.Quotient.induction_on with
    | _ p₂ =>
      have hdiff : g0 * (p₁ - p₂) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mk I (g0 * (p₁ - p₂)) = 0
        rw [map_mul, map_sub, mul_sub, sub_eq_zero]
        exact hz
      suffices hmem : p₁ - p₂ ∈ I by
        exact (Ideal.Quotient.eq).mpr hmem
      set h := p₁ - p₂
      have hloc_zero : (ι g0) • Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 := by
        change Ideal.Quotient.mk (Ideal.map ι I) (ι g0 * ι h) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem ι hdiff
      have hloc_h : Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 :=
        hreg.right_eq_zero_of_smul hloc_zero
      have hmem_map : ι h ∈ Ideal.map ι I := Ideal.Quotient.eq_zero_iff_mem.mp hloc_h
      rcases (IsLocalization.mem_map_algebraMap_iff m.primeCompl R).mp hmem_map with ⟨⟨⟨y, hyI⟩, ⟨s, hs⟩⟩, hsy⟩
      -- s * h - y is killed by some t ∉ m, hence (t * s) * h = t * y ∈ I
      have hts_eq : ι (s * h - y) = 0 := by
        have hsy' : ι h * ι s = ι y := hsy
        rw [map_sub, map_mul, mul_comm (ι s) (ι h), hsy', sub_self]
      rcases (IsLocalization.map_eq_zero_iff m.primeCompl R _).mp hts_eq with ⟨⟨t, ht⟩, hts0⟩
      have hts_nmem : t * s ∉ m := m.primeCompl.mul_mem ht hs
      have hmul_I : (t * s) * h ∈ I := by
        have hEq : (t * s) * h = t * y := by
          have h0 : t * (s * h - y) = 0 := hts0
          rw [mul_sub, sub_eq_zero, ← mul_assoc] at h0
          exact h0
        rw [hEq]
        exact I.mul_mem_left t hyI
      set u := t * s
      have hu_cc : constantCoeff u ≠ 0 := by
        intro h0
        apply hts_nmem
        rw [hm_eq, ← ker_constantCoeff_eq_irrelevant r]
        exact h0
      have hcomp_I : ∀ d : ℕ, weightedHomogeneousComponent b d h ∈ I := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          have hcomp_mul : weightedHomogeneousComponent b d (u * h) ∈ I := hI (u * h) hmul_I d
          rw [whomog_comp_mul] at hcomp_mul
          have h0d : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
          rw [← Finset.add_sum_erase _ _ h0d] at hcomp_mul
          have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
              weightedHomogeneousComponent b x.1 u * weightedHomogeneousComponent b x.2 h ∈ I := by
            refine I.sum_mem fun x hx => ?_
            have hx_ne : x ≠ (0, d) := (Finset.mem_erase.mp hx).1
            have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
            have hx2_lt : x.2 < d := by
              by_contra hge
              have hx1 : x.1 = 0 := by omega
              have hx2 : x.2 = d := by omega
              exact hx_ne (Prod.ext hx1 hx2)
            exact I.mul_mem_left _ (ih x.2 hx2_lt)
          have hlead : weightedHomogeneousComponent b 0 u * weightedHomogeneousComponent b d h ∈ I := by
            have := I.sub_mem hcomp_mul hrest
            simpa using this
          rw [whomog_comp_zero_eq_C b hb u] at hlead
          have hinv := I.mul_mem_left (C (constantCoeff u)⁻¹) hlead
          have hsimp : C (constantCoeff u)⁻¹ * (C (constantCoeff u) * weightedHomogeneousComponent b d h) =
              weightedHomogeneousComponent b d h := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_cc, map_one, one_mul]
          rwa [hsimp] at hinv
      rw [← sum_weightedHomogeneousComponent b h]
      rw [finsum_eq_sum_of_support_subset _ (s := h.support.image (Finsupp.weight b))]
      · exact I.sum_mem fun d _ => hcomp_I d
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        by_contra hnm; apply hd
        ext e; rw [coeff_weightedHomogeneousComponent, coeff_zero]
        split_ifs with hwe
        · by_contra hne
          exact hnm (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hwe⟩)
        · rfl

/-! ### Piece 4: Graded Hilbert Series in PowerSeries ℚ -/

private lemma whomog_comp_mul_homog {r : ℕ} (b : Fin r → ℕ)
    {f : MvPolynomial (Fin r) ℚ} {a : ℕ} (hf : IsWeightedHomogeneous b f a)
    (v : MvPolynomial (Fin r) ℚ) (d : ℕ) :
    weightedHomogeneousComponent b d (f * v) =
      if a ≤ d then f * weightedHomogeneousComponent b (d - a) v else 0 := by
  rw [whomog_comp_mul]
  split_ifs with had
  · rw [Finset.sum_eq_single (a, d - a)]
    · rw [hf.weightedHomogeneousComponent_same]
    · intro x hx hne
      have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1_ne : x.1 ≠ a := fun h1 => hne (Prod.ext h1 (by omega))
      rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]
    · intro hnot
      exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le had))
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1_ne : x.1 ≠ a := by omega
    rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]

private lemma finrank_piece_step {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I J : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (f : MvPolynomial (Fin r) ℚ) (a : ℕ) (hf : IsWeightedHomogeneous b f a)
    (hJ : J = I ⊔ Ideal.span {f})
    (hreg : IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) f) (d : ℕ) :
    let PI (n : ℕ) := Submodule.map ((Submodule.mkQ I).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    let PJ (n : ℕ) := Submodule.map ((Submodule.mkQ J).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    Module.finrank ℚ (PJ d) + (if a ≤ d then Module.finrank ℚ (PI (d - a)) else 0) =
      Module.finrank ℚ (PI d) := by
  subst hJ
  intro PI PJ
  have hfin_w : ∀ n, Module.Finite ℚ (weightedHomogeneousSubmodule ℚ b n) := fun n =>
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ b (fun j => (hb j).ne') n)
  have hfin_PI : ∀ n, Module.Finite ℚ (PI n) := fun n => Module.Finite.map _ _
  have hfin_PJ : Module.Finite ℚ (PJ d) := Module.Finite.map _ _
  let qmap : (MvPolynomial (Fin r) ℚ ⧸ I) →ₗ[ℚ] (MvPolynomial (Fin r) ℚ ⧸ (I ⊔ Ideal.span {f})) :=
    (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {f})).restrictScalars ℚ
  let φ : PI d →ₗ[ℚ] PJ d :=
    { toFun := fun x => ⟨qmap x.1, by
        rcases x.2 with ⟨g, hg, hgx⟩
        refine ⟨g, hg, ?_⟩
        rw [← hgx]; rfl⟩
      map_add' := fun x y => Subtype.ext (qmap.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (qmap.map_smul c x.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨(Submodule.mkQ I) g, ⟨g, hg, rfl⟩⟩, Subtype.ext rfl⟩
  have hrange_φ : Module.finrank ℚ (LinearMap.range φ) = Module.finrank ℚ (PJ d) := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ] at hrank_null
  split_ifs with had
  · let μ : PI (d - a) →ₗ[ℚ] PI d :=
      { toFun := fun x => ⟨f • x.1, by
          rcases x.2 with ⟨g, hg, hgx⟩
          refine ⟨f * g, ?_, ?_⟩
          · change f * g ∈ weightedHomogeneousSubmodule ℚ b d
            rw [mem_weightedHomogeneousSubmodule]
            have hg' : IsWeightedHomogeneous b g (d - a) :=
              (mem_weightedHomogeneousSubmodule ℚ b (d - a) g).mp hg
            have hmul := hf.mul hg'
            rwa [Nat.add_sub_of_le had] at hmul
          · rw [← hgx]; rfl⟩
        map_add' := fun x y => Subtype.ext (smul_add f x.1 y.1)
        map_smul' := fun c x => Subtype.ext (by
          change f • (c • x.1) = c • (f • x.1)
          exact smul_comm f c x.1) }
    have hμ_inj : Function.Injective μ := fun x y h => by
      apply Subtype.ext
      exact hreg (congrArg Subtype.val h)
    have hker_eq : LinearMap.ker φ = LinearMap.range μ := by
      ext ⟨x, hx⟩
      rcases hx with ⟨g, hg, hgx⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
          have h1 : qmap x = 0 := congrArg Subtype.val h0
          rw [← hgx] at h1
          exact h1
        have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
        rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
        rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
        have hgd : weightedHomogeneousComponent b d g = g :=
          ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
        have hcomp : g = weightedHomogeneousComponent b d u +
            f * weightedHomogeneousComponent b (d - a) v := by
          rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_pos had]
        refine ⟨⟨(Submodule.mkQ I) (weightedHomogeneousComponent b (d - a) v),
          ⟨_, weightedHomogeneousComponent_mem _ _ _, rfl⟩⟩, Subtype.ext ?_⟩
        change f • Ideal.Quotient.mk I (weightedHomogeneousComponent b (d - a) v) = x
        rw [← hgx]
        change Ideal.Quotient.mk I (f * weightedHomogeneousComponent b (d - a) v) = Ideal.Quotient.mk I g
        rw [hcomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hI u huI d), zero_add]
      · rintro ⟨⟨y, ⟨v, hv, hyv⟩⟩, hEq⟩
        apply Subtype.ext
        have hxEq : x = f • y := (congrArg Subtype.val hEq).symm
        change qmap x = 0
        rw [hxEq, ← hyv]
        change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) (f * v) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f})
          (Ideal.mul_mem_right v _ (Ideal.subset_span (Set.mem_singleton f)))
    have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = Module.finrank ℚ (PI (d - a)) := by
      rw [hker_eq]
      exact LinearMap.finrank_range_of_inj hμ_inj
    rw [hker_dim] at hrank_null
    exact hrank_null
  · have hker_bot : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, hx⟩ h0
      rcases hx with ⟨g, hg, hgx⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
        have h1 : qmap x = 0 := congrArg Subtype.val h0
        rw [← hgx] at h1
        exact h1
      have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
      rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
      rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
      have hgd : weightedHomogeneousComponent b d g = g :=
        ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
      have hcomp : g = weightedHomogeneousComponent b d u := by
        rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_neg had, add_zero]
      change x = 0
      rw [← hgx]
      change Ideal.Quotient.mk I g = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hcomp]
      exact hI u huI d
    rw [hker_bot, finrank_bot, add_zero] at hrank_null
    simpa using hrank_null

private lemma finite_weight_eq {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    Set.Finite {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  refine Set.Finite.subset (s := (DFunLike.coe ⁻¹' Set.pi Set.univ fun _ : Fin r => Set.Iic d)) ?_ ?_
  · have hbij : Set.Finite (Set.pi Set.univ fun _ : Fin r => Set.Iic d) :=
      Set.Finite.pi fun _ => Set.finite_Iic d
    exact hbij.preimage (fun e₁ _ e₂ _ h => Finsupp.ext (congrFun h))
  · intro e he j _
    change e j ≤ d
    have he' : Finsupp.weight b e = d := he
    have h1 : e j * b j ≤ Finsupp.weight b e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      by_cases hj : j ∈ e.support
      · exact Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) hj
      · have h0 : e j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [h0]
    have h2 : e j ≤ e j * b j := Nat.le_mul_of_pos_right (e j) (hb j)
    omega

private lemma finrank_weightedHomogeneousSubmodule {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) =
      Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  let s : Set (Fin r →₀ ℕ) := {e : Fin r →₀ ℕ | Finsupp.weight b e = d}
  have : Finite s := (finite_weight_eq b hb d).to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  let e : weightedHomogeneousSubmodule ℚ b d ≃ₗ[ℚ] (s → ℚ) :=
    { toFun := fun p x => MvPolynomial.coeff x.1 p.1
      invFun := fun f => ⟨∑ x : s, MvPolynomial.monomial x.1 (f x), by
        rw [mem_weightedHomogeneousSubmodule]
        refine IsWeightedHomogeneous.sum _ _ _ fun x _ => ?_
        exact isWeightedHomogeneous_monomial b x.1 (f x) x.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext m
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases hm : Finsupp.weight b m = d
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro x _ hne
            have : x.1 ≠ m := fun h => hne (Subtype.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            by_contra hne
            exact hm (((mem_weightedHomogeneousSubmodule _ _ _ _).mp p.2) hne)
          · intro x _
            have : x.1 ≠ m := fun h => hm (h ▸ x.2)
            simp [this]
      right_inv := fun f => by
        ext x
        dsimp only
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne
          have : y.1 ≠ x.1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      map_add' := fun p q => by ext x; simp
      map_smul' := fun c p => by ext x; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

private lemma powerSeries_div_mul_one_sub_X_pow (c : ℕ) (hc : 0 < c) :
    PowerSeries.mk (fun d : ℕ => if c ∣ d then (1 : ℚ) else 0) *
      (1 - PowerSeries.X ^ c) = 1 := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff d
      (PowerSeries.mk (fun n : ℕ => if c ∣ n then (1 : ℚ) else 0) * PowerSeries.X ^ c) =
      if c ≤ d then (if c ∣ d - c then (1 : ℚ) else 0) else 0 := by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hcd : c ≤ d
    · rw [if_pos hcd, if_pos hcd, PowerSeries.coeff_mk]
    · rw [if_neg hcd, if_neg hcd]
  rw [hmul]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ c ≤ 0 := by omega
    simp [hnot]
  · rw [if_neg hd0]
    by_cases hcd : c ≤ d
    · rw [if_pos hcd]
      have hiff : c ∣ d ↔ c ∣ d - c := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          rw [Nat.mul_sub_left_distrib, mul_one, hq]
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hcd]
      by_cases hdvd : c ∣ d
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hcd]
      have hndvd : ¬ c ∣ d := fun ⟨q, hq⟩ => by
        rcases q with _ | q
        · omega
        · have : c ≤ c * (q + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos q)
          omega
      rw [if_neg hndvd, sub_zero]

private lemma powerSeries_weight_count_mul_prod :
    ∀ (r : ℕ) (b : Fin r → ℕ), (∀ j, 0 < b j) →
      PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) *
        ∏ j : Fin r, (1 - PowerSeries.X ^ b j) = 1 := by
  intro r
  induction r with
  | zero =>
    intro b _
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      have hcard : Nat.card {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} = 1 := by
        let _ : Unique {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} :=
          { default := ⟨0, by simp⟩
            uniq := fun ⟨e, _⟩ => Subtype.ext (Finsupp.ext fun i => Fin.elim0 i) }
        exact Nat.card_unique
      rw [hcard]; simp
    · have hempty : IsEmpty {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} :=
        ⟨fun ⟨e, he⟩ => by
          have h0 : e = 0 := Finsupp.ext fun i => Fin.elim0 i
          have he' : Finsupp.weight b e = d := he
          rw [h0, map_zero] at he'
          exact hd he'.symm⟩
      have hcard0 : Nat.card {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} = 0 := by
        let _ : Fintype {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} := Fintype.ofIsEmpty
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      rw [if_neg hd, hcard0]; simp
  | succ r ih =>
    intro b hb
    let b' : Fin r → ℕ := fun j => b j.succ
    have hb' : ∀ j, 0 < b' j := fun j => hb j.succ
    have hsplit : PowerSeries.mk (fun d : ℕ =>
        (Nat.card {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d} : ℚ)) =
      PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
        PowerSeries.mk (fun d : ℕ =>
          (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) := by
      ext d
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      let S := {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d}
      have hfinS : Finite S := (finite_weight_eq b hb d).to_subtype
      let _ : Fintype S := Fintype.ofFinite S
      have hcardS : (Nat.card S : ℚ) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (if b 0 ∣ x.1 then (1 : ℚ) else 0) *
            (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} : ℚ) := by
        -- Partition S by x.1 = e 0 * b 0
        have hpart : S.ncard = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            (if b 0 ∣ x.1 then Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} else 0) := by
          let _ : ∀ x : ℕ × ℕ, Fintype {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} := fun x =>
            @Fintype.ofFinite _ (finite_weight_eq b' hb' x.2).to_subtype
          rw [Set.ncard_eq_toFinset_card S (finite_weight_eq b hb d)]
          let fiber (x : ℕ × ℕ) : Finset (Fin (r + 1) →₀ ℕ) :=
            (finite_weight_eq b hb d).toFinset.filter fun e => e 0 * b 0 = x.1
          have hdisj : (Finset.HasAntidiagonal.antidiagonal d : Set (ℕ × ℕ)).PairwiseDisjoint fiber := by
            intro x hx y hy hxy
            change Disjoint (fiber x) (fiber y)
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [fiber, Finset.mem_filter] at he1 he2
            have hx1 : x.1 = y.1 := he1.2.symm.trans he2.2
            have hx_s : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            have hy_s : y.1 + y.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
            exact hxy (Prod.ext hx1 (by omega))
          have hbiU : (finite_weight_eq b hb d).toFinset = (Finset.HasAntidiagonal.antidiagonal d).biUnion fiber := by
            ext e
            simp only [Finset.mem_biUnion, fiber, Finset.mem_filter, Set.Finite.mem_toFinset,
              Finset.HasAntidiagonal.mem_antidiagonal]
            constructor
            · intro he
              have hle : e 0 * b 0 ≤ d := by
                have h1 : e 0 * b 0 ≤ Finsupp.weight b e := by
                  rw [Finsupp.weight_apply, Finsupp.sum]
                  by_cases h0 : (0 : Fin (r + 1)) ∈ e.support
                  · exact Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) h0
                  · simp [Finsupp.notMem_support_iff.mp h0]
                have he' : Finsupp.weight b e = d := he
                omega
              exact ⟨(e 0 * b 0, d - e 0 * b 0), Nat.add_sub_of_le hle, he, rfl⟩
            · rintro ⟨x, _, he, _⟩; exact he
          rw [hbiU, Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          split_ifs with hdvd
          · rcases hdvd with ⟨q, hq⟩
            rw [Nat.card_eq_fintype_card]
            symm
            refine Finset.card_bij (s := Finset.univ) (t := fiber x)
              (fun e' _ => Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) ?_ ?_ ?_
            · intro e' _
              simp only [fiber, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              have h0val : (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) 0 = q := by
                simp
              have hw : Finsupp.weight b (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) =
                  q * b 0 + Finsupp.weight b' e'.1 := by
                rw [Finsupp.weight_apply, Finsupp.weight_apply,
                  Finsupp.sum_fintype _ _ (fun _ => by simp),
                  Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                simp [b']
              refine ⟨?_, ?_⟩
              · rw [hw, mul_comm q (b 0), ← hq, e'.2, hx_sum]
              · rw [h0val, mul_comm, ← hq]
            · intro e₁ _ e₂ _ hEq
              apply Subtype.ext; ext j
              have := congrArg (fun f : Fin (r + 1) →₀ ℕ => f j.succ) hEq
              simpa using this
            · intro e he
              simp only [fiber, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
              have he0 : e 0 = q := by
                have hmul : e 0 * b 0 = q * b 0 := by rw [he.2, hq, mul_comm]
                exact Nat.eq_of_mul_eq_mul_right (hb 0) hmul
              let e' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e j.succ)
              have hw' : Finsupp.weight b' e' = x.2 := by
                have hw : Finsupp.weight b e = e 0 * b 0 + Finsupp.weight b' e' := by
                  rw [Finsupp.weight_apply, Finsupp.weight_apply,
                    Finsupp.sum_fintype _ _ (fun _ => by simp),
                    Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                  simp [b', e']
                omega
              refine ⟨⟨e', hw'⟩, Finset.mem_univ _, ?_⟩
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [he0]
              · intro j; simp [e']
          · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            simp only [fiber, Finset.mem_filter] at he
            exact hdvd ⟨e 0, by rw [← he.2, mul_comm]⟩
        have hnc : Nat.card S = S.ncard := (Set.ncard_def S).symm
        rw [hnc, hpart, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      exact hcardS
    rw [hsplit, Fin.prod_univ_succ]
    calc (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
            PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ))) *
            ((1 - PowerSeries.X ^ b 0) * ∏ i : Fin r, (1 - PowerSeries.X ^ b' i))
        = (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) * (1 - PowerSeries.X ^ b 0)) *
          (PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) *
            ∏ i : Fin r, (1 - PowerSeries.X ^ b' i)) := by ring
      _ = 1 * 1 := by rw [powerSeries_div_mul_one_sub_X_pow (b 0) (hb 0), ih b' hb']
      _ = 1 := one_mul 1

lemma character_of_regular_seq {r : ℕ} (a b : Fin r → ℕ)
    (hb : ∀ j, 0 < b j)
    (f : Fin r → MvPolynomial (Fin r) ℚ)
    (hf_hom : ∀ i, IsWeightedHomogeneous b (f i) (a i))
    (hf_reg : ∀ k (hk : k < r),
      IsSMulRegular
        (MvPolynomial (Fin r) ℚ ⧸ Ideal.span { x : MvPolynomial (Fin r) ℚ | ∃ i : Fin r, i.1 < k ∧ f i = x })
        (f ⟨k, hk⟩))
    (P : ℚ[X])
    (hP : P * ∏ j : Fin r, (1 - Polynomial.X ^ b j) = ∏ i : Fin r, (1 - Polynomial.X ^ a i)) :
    ∀ d : ℕ, P.coeff d =
      (Module.finrank ℚ (Submodule.map
        ((Submodule.mkQ (Ideal.span {x : MvPolynomial (Fin r) ℚ | ∃ i : Fin r, i.1 < r ∧ f i = x})).restrictScalars ℚ)
        (weightedHomogeneousSubmodule ℚ b d)) : ℚ) := by
  let S := MvPolynomial (Fin r) ℚ
  let Iof (k : ℕ) : Ideal S := Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }
  let piece (k d : ℕ) : Submodule ℚ (S ⧸ Iof k) :=
    Submodule.map ((Submodule.mkQ (Iof k)).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b d)
  let H (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun d => (Module.finrank ℚ (piece k d) : ℚ)
  have hI_hom : ∀ k, IsWHomogIdeal b (Iof k) := by
    intro k p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hik, rfl⟩ d
      by_cases hda : d = a i
      · rw [hda, (hf_hom i).weightedHomogeneousComponent_same]
        exact Ideal.subset_span ⟨i, hik, rfl⟩
      · rw [(hf_hom i).weightedHomogeneousComponent_ne d hda]
        exact Submodule.zero_mem _
    · intro d; simp
    · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
    · intro c x _ hx d
      rw [smul_eq_mul, whomog_comp_mul]
      exact (Iof k).sum_mem fun y _ => Ideal.mul_mem_left _ _ (hx y.2)
  have hstep : ∀ k (hk : k < r), H (k + 1) = (1 - PowerSeries.X ^ a ⟨k, hk⟩) * H k := by
    intro k hk
    have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk⟩} = Iof (k + 1) := by
      simp only [Iof, ← Ideal.span_union]
      congr 1; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨⟨k, hk⟩, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i.1 < k
        · exact Or.inl ⟨i, hik, rfl⟩
        · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
    ext d
    rw [PowerSeries.coeff_mk, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul']
    have hdim := finrank_piece_step b hb (Iof k) (Iof (k + 1)) (hI_hom k) (f ⟨k, hk⟩) (a ⟨k, hk⟩)
      (hf_hom ⟨k, hk⟩) hsup.symm (hf_reg k hk) d
    split_ifs with had
    · rw [PowerSeries.coeff_mk]
      have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) +
          (Module.finrank ℚ (piece k (d - a ⟨k, hk⟩)) : ℚ) =
          (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
    · have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) = (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
  have hind : ∀ k (hk : k ≤ r),
      H k = (∏ i : Fin k, (1 - PowerSeries.X ^ a ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) * H 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k (by omega), ih (by omega), Fin.prod_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      ring
  have hHr : H r = (∏ i : Fin r, (1 - PowerSeries.X ^ a i)) * H 0 := by
    have := hind r le_rfl
    simpa using this
  have hH0 : H 0 = PowerSeries.mk (fun d => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) := by
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hbot : Iof 0 = ⊥ := by simp [Iof]
    have hinj : Function.Injective ((Submodule.mkQ (Iof 0)).restrictScalars ℚ) := by
      intro x y h
      have h0 : x - y ∈ Iof 0 := (Submodule.Quotient.eq _).mp h
      rw [hbot] at h0
      exact sub_eq_zero.mp h0
    have hdim : Module.finrank ℚ (piece 0 d) = Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) := by
      let e := LinearEquiv.ofInjective (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
        (weightedHomogeneousSubmodule ℚ b d).subtype) (hinj.comp Subtype.val_injective)
      have hrange : LinearMap.range (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
          (weightedHomogeneousSubmodule ℚ b d).subtype) = piece 0 d := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Subtype.exists, piece, Submodule.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [← hrange, ← LinearEquiv.finrank_eq e]
    rw [hdim, finrank_weightedHomogeneousSubmodule b hb d]
  have hprod_ps : (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      ∏ i : Fin r, (1 - PowerSeries.X ^ a i) := by
    have hmap := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hP
    simpa [map_mul, map_prod, map_sub, map_one, map_pow] using hmap
  have hHr_mul : H r * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) := by
    rw [hHr, mul_assoc, hH0, powerSeries_weight_count_mul_prod r b hb, mul_one, hprod_ps]
  have hden_unit : IsUnit (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : PowerSeries.constantCoeff (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hb j).ne', sub_zero]
    rw [h1]
    exact isUnit_one
  have hEq : H r = (P : PowerSeries ℚ) := hden_unit.mul_left_inj.mp hHr_mul
  intro d
  have hcd := congrArg (PowerSeries.coeff d) hEq
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcd
  exact hcd.symm


end StuckyFormalization.ReusedHilbert

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pderiv_psum_succ (i : ι) (k : ℕ) :
    pderiv i (psum ι ℚ (k + 1)) = (k + 1 : MvPolynomial ι ℚ) * X i ^ k := by
  unfold psum
  rw [map_sum, sum_eq_single i]
  · simp [pderiv_pow]
  · intro j hj hji
    simp [pderiv_pow, Pi.single_apply, hji, hji.symm]
  · simp

theorem gradient_invariantCoefficient_psum (c : ℚ) (r k : ℕ) :
    gradientDerivation (invariantCoefficient (ι := ι) c (r + 1)) (psum ι ℚ (k + 1)) =
      C ((-c) * ((k : ℚ) + 1)) * singularMoment c r k := by
  rw [gradientDerivation_apply, singularMoment, mul_sum]
  simp_rw [partial_invariantCoefficient_succ, pderiv_psum_succ]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul, map_add, map_one, map_natCast]
  ring

theorem gradientSym_psum_mem_tail (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) (r : ℕ) (hr : b ≤ r) (k : ℕ) :
    gradientDerivationSym (invariantCoefficientSym (ι := ι) c (r + 1))
      ⟨psum ι ℚ k, psum_isSymmetric ι ℚ k⟩ ∈ tailSymmetricIdeal c b := by
  cases k with
  | zero =>
      have hz : (⟨psum ι ℚ 0, psum_isSymmetric ι ℚ 0⟩ : symmetricSubalgebra ι ℚ) =
          algebraMap ℚ (symmetricSubalgebra ι ℚ) (Fintype.card ι : ℚ) := by
        apply Subtype.ext
        simp [psum]
      rw [hz, Derivation.map_algebraMap]
      exact Ideal.zero_mem _
  | succ k =>
      have hm := singularMomentSym_mem_tail (ι := ι) c b hb hc hc0 k r hr
      have he : gradientDerivationSym (invariantCoefficientSym (ι := ι) c (r + 1))
          ⟨psum ι ℚ (k + 1), psum_isSymmetric ι ℚ (k + 1)⟩ =
          algebraMap ℚ (symmetricSubalgebra ι ℚ) ((-c) * ((k : ℚ) + 1)) *
            singularMomentSym c r k := by
        apply Subtype.ext
        exact gradient_invariantCoefficient_psum c r k
      rw [he]
      exact Ideal.mul_mem_left _ _ hm

theorem gradientSym_mem_tail (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) (r : ℕ) (hr : b ≤ r)
    (p : symmetricSubalgebra ι ℚ) :
    gradientDerivationSym (invariantCoefficientSym c (r + 1)) p ∈ tailSymmetricIdeal c b := by
  let B := derivationModIdealSubalgebra
    (gradientDerivationSym (invariantCoefficientSym (ι := ι) c (r + 1))) (tailSymmetricIdeal c b)
  have hB : B = ⊤ := by
    apply symmetric_subalgebra_eq_top_of_psums
    intro k
    exact gradientSym_psum_mem_tail c b hb hc hc0 r hr k
  have hm : p ∈ B := by rw [hB]; trivial
  exact hm

theorem totalDerivativeSym_generator_mem_tail (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) (r : ℕ) (hr : b ≤ r) :
    totalDerivativeSym (invariantCoefficientSym (ι := ι) c (r + 1)) ∈ tailSymmetricIdeal c b := by
  have hm := singularMomentSym_mem_tail (ι := ι) c b hb hc hc0 0 r hr
  have he : totalDerivativeSym (invariantCoefficientSym (ι := ι) c (r + 1)) =
      algebraMap ℚ (symmetricSubalgebra ι ℚ) (-c) * singularMomentSym c r 0 := by
    apply Subtype.ext
    change totalDerivative (invariantCoefficient c (r + 1)) = C (-c) * singularMoment c r 0
    rw [← totalDunkl_of_symmetric c _ (invariantCoefficient_symmetric c _),
      totalDunkl_invariantCoefficient_succ]
  rw [he]
  exact Ideal.mul_mem_left _ _ hm

theorem derivation_span_stable {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : Derivation ℚ R R) (S : Set R)
    (hgen : ∀ p ∈ S, D p ∈ Ideal.span S) :
    ∀ p, p ∈ Ideal.span S → D p ∈ Ideal.span S := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => exact hgen p hp
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add p q hp hq ihp ihq => rw [map_add]; exact Ideal.add_mem _ ihp ihq
  | smul r p hp ih =>
      change D (r * p) ∈ Ideal.span S
      rw [D.leibniz]
      simpa only [smul_eq_mul] using (Ideal.span S).add_mem
        ((Ideal.span S).mul_mem_left r ih) ((Ideal.span S).mul_mem_right (D r) hp)

theorem totalDerivativeSym_tail_stable (c : ℚ) (b : ℕ) (hb : 0 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) :
    ∀ p, p ∈ tailSymmetricIdeal (ι := ι) c b →
      totalDerivativeSym p ∈ tailSymmetricIdeal c b := by
  apply derivation_span_stable
  rintro _ ⟨⟨r, hr⟩, rfl⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact totalDerivativeSym_generator_mem_tail c b hb hc hc0 s (by omega)


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rename_uncenteredLaplacian (τ : Equiv.Perm ι) (c : ℚ) (p : MvPolynomial ι ℚ) :
    uncenteredLaplacian c (rename τ p) = rename τ (uncenteredLaplacian c p) := by
  rw [uncenteredLaplacian_apply, uncenteredLaplacian_apply, map_sum]
  calc
    _ = ∑ i : ι, dunkl c (τ i) (dunkl c (τ i) (rename τ p)) := (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [rename_dunkl]

lemma uncenteredLaplacian_symmetric (c : ℚ) (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    (uncenteredLaplacian c p).IsSymmetric := by
  intro τ
  rw [← rename_uncenteredLaplacian, hp τ]

lemma centeredLaplacian_symmetric (c : ℚ) (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    (centeredLaplacian c p).IsSymmetric := by
  intro τ
  rw [← rename_centeredLaplacian, hp τ]

noncomputable def uncenteredLaplacianSym (c : ℚ) : Module.End ℚ (symmetricSubalgebra ι ℚ) :=
  restrictSymmetricLinear (uncenteredLaplacian c) (uncenteredLaplacian_symmetric c)

noncomputable def centeredLaplacianSym (c : ℚ) : Module.End ℚ (symmetricSubalgebra ι ℚ) :=
  restrictSymmetricLinear (centeredLaplacian c) (centeredLaplacian_symmetric c)

lemma gradientDerivationSym_comm (p q : symmetricSubalgebra ι ℚ) :
    gradientDerivationSym p q = gradientDerivationSym q p := by
  apply Subtype.ext
  change gradientDerivation p.1 q.1 = gradientDerivation q.1 p.1
  rw [gradientDerivation_apply, gradientDerivation_apply]
  apply sum_congr rfl
  intro i hi
  ring

lemma uncenteredLaplacianSym_mul (c : ℚ) (p q : symmetricSubalgebra ι ℚ) :
    uncenteredLaplacianSym c (p * q) = p * uncenteredLaplacianSym c q +
      q * uncenteredLaplacianSym c p + 2 * gradientDerivationSym p q := by
  apply Subtype.ext
  change uncenteredLaplacian c (p.1 * q.1) = p.1 * uncenteredLaplacian c q.1 +
    q.1 * uncenteredLaplacian c p.1 + 2 * gradientDerivation p.1 q.1
  rw [gradientDerivation_apply]
  exact uncenteredLaplacian_mul_symmetric c p.1 q.1 p.2 q.2

theorem uncenteredLaplacianSym_generator_mem_tail (c : ℚ) (b : ℕ) (hb : 1 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) (r : ℕ) (hr : b < r) :
    uncenteredLaplacianSym (ι := ι) c (invariantCoefficientSym c r) ∈ tailSymmetricIdeal c b := by
  let s := r - 2
  have hs : 0 < s := by omega
  have hsr : s + 2 = r := by omega
  have hformula := uncenteredLaplacian_invariantCoefficient (ι := ι) c hc0 s hs
  rw [hsr, hc] at hformula
  have he : uncenteredLaplacianSym (ι := ι) c (invariantCoefficientSym c r) =
      algebraMap ℚ (symmetricSubalgebra ι ℚ) (((s : ℚ) + 1 - b) * ((s : ℚ) - b)) *
        invariantCoefficientSym c s := by
    apply Subtype.ext
    exact hformula
  rw [he]
  by_cases hsb : b < s
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨s, hsb⟩, rfl⟩)
  · have hcase : s + 1 = b ∨ s = b := by omega
    have hz : (((s : ℚ) + 1 - b) * ((s : ℚ) - b)) = 0 := by
      rcases hcase with hcase | hcase
      · have hq : (s : ℚ) + 1 = b := by exact_mod_cast hcase
        rw [hq, sub_self, zero_mul]
      · have hq : (s : ℚ) = b := by exact_mod_cast hcase
        rw [hq, sub_self, mul_zero]
    rw [hz, map_zero, zero_mul]
    exact Ideal.zero_mem _

theorem uncenteredLaplacianSym_tail_stable (c : ℚ) (b : ℕ) (hb : 1 < b)
    (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0) :
    ∀ p, p ∈ tailSymmetricIdeal (ι := ι) c b →
      uncenteredLaplacianSym c p ∈ tailSymmetricIdeal c b := by
  let I := tailSymmetricIdeal (ι := ι) c b
  have hall : ∀ q, q ∈ I → ∀ p : symmetricSubalgebra ι ℚ,
      uncenteredLaplacianSym c (p * q) ∈ I := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
        rcases hq with ⟨⟨r, hr⟩, rfl⟩
        intro p
        rw [uncenteredLaplacianSym_mul, gradientDerivationSym_comm]
        apply I.add_mem
        · exact I.add_mem (I.mul_mem_left p (uncenteredLaplacianSym_generator_mem_tail c b hb hc hc0 r hr))
            (I.mul_mem_right _ (Ideal.subset_span ⟨⟨r, hr⟩, rfl⟩))
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          exact I.mul_mem_left 2 (gradientSym_mem_tail c b (by omega) hc hc0 s (by omega) p)
    | zero => intro p; rw [mul_zero, map_zero]; exact I.zero_mem
    | add p q hp hq ihp ihq =>
        intro r
        rw [mul_add, map_add]
        exact I.add_mem (ihp r) (ihq r)
    | smul r p hp ih =>
        intro s
        change uncenteredLaplacianSym c (s * (r * p)) ∈ I
        rw [← mul_assoc]
        exact ih (s * r)
  intro p hp
  simpa only [one_mul] using hall p hp 1

lemma centeredLaplacianSym_eq (c : ℚ) (ha : 0 < Fintype.card ι) (p : symmetricSubalgebra ι ℚ) :
    centeredLaplacianSym c p = uncenteredLaplacianSym c p -
      algebraMap ℚ (symmetricSubalgebra ι ℚ) (1 / (Fintype.card ι : ℚ)) *
        totalDerivativeSym (totalDerivativeSym p) := by
  apply Subtype.ext
  change centeredLaplacian c p.1 = uncenteredLaplacian c p.1 -
    C (1 / (Fintype.card ι : ℚ)) * totalDerivative (totalDerivative p.1)
  rw [centeredLaplacian_eq_uncentered_apply c ha,
    totalDunkl_of_symmetric c p.1 p.2,
    totalDunkl_of_symmetric c _ (totalDerivative_symmetric p.1 p.2)]
  rfl

theorem centeredLaplacianSym_tail_stable (c : ℚ) (b : ℕ) (ha : 0 < Fintype.card ι)
    (hb : 1 < b) (hc : c * Fintype.card ι = b) (hc0 : c ≠ 0)
    (p : symmetricSubalgebra ι ℚ) (hp : p ∈ tailSymmetricIdeal c b) :
    centeredLaplacianSym c p ∈ tailSymmetricIdeal c b := by
  rw [centeredLaplacianSym_eq c ha]
  exact Ideal.sub_mem _ (uncenteredLaplacianSym_tail_stable c b hb hc hc0 p hp)
    (Ideal.mul_mem_left _ _ (totalDerivativeSym_tail_stable c b (by omega) hc hc0 _
      (totalDerivativeSym_tail_stable c b (by omega) hc hc0 p hp)))

lemma centeredLaplacian_diagonal_mul (c : ℚ) (p : MvPolynomial ι ℚ) :
    centeredLaplacian c (diagonal * p) = diagonal * centeredLaplacian c p := by
  simp only [centeredLaplacian_apply]
  simp_rw [centeredDunkl_diagonal_mul]
  rw [← mul_sum]

theorem centeredLaplacianSym_symmetricTail_stable (b : ℕ) (ha : 0 < Fintype.card ι)
    (hb : 1 < b) (p : symmetricSubalgebra ι ℚ) (hp : p ∈ symmetricTailIdeal b) :
    centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p ∈ symmetricTailIdeal b := by
  let c : ℚ := (b : ℚ) / Fintype.card ι
  have hc := singular_parameters (ι := ι) b ha (by omega : 0 < b)
  have heq : symmetricTailIdeal (ι := ι) b = tailSymmetricIdeal c b ⊔ Ideal.span {diagonalSym} := by
    exact Ideal.span_union _ _
  rw [heq] at hp ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hp
  rw [← huv, map_add]
  have hleft : tailSymmetricIdeal (ι := ι) c b ≤ tailSymmetricIdeal c b ⊔ Ideal.span {diagonalSym} := le_sup_left
  have hright : Ideal.span {diagonalSym (ι := ι)} ≤ tailSymmetricIdeal c b ⊔ Ideal.span {diagonalSym} := le_sup_right
  apply Ideal.add_mem
  · exact hleft (centeredLaplacianSym_tail_stable c b ha hb hc.1 hc.2 u hu)
  · apply hright
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have hmul : centeredLaplacianSym (ι := ι) c (diagonalSym * w) =
        diagonalSym * centeredLaplacianSym c w := by
      apply Subtype.ext
      exact centeredLaplacian_diagonal_mul c w.1
    rw [hmul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))


end StuckyFormalization


namespace StuckyFormalization

open MvPolynomial Finset Module

variable {σ V : Type*} [Fintype σ] [DecidableEq σ]
  [AddCommGroup V] [Module ℚ V]

lemma weightedComponent_zero_of_notMem (w : σ → ℕ) (p : MvPolynomial σ ℚ)
    (d : ℕ) (hd : d ∉ p.support.image (Finsupp.weight w)) :
    weightedHomogeneousComponent w d p = 0 := by
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_zero]
  split_ifs with he
  · by_contra hne
    exact hd (mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, he⟩)
  · rfl

lemma sum_weightedComponent_over (w : σ → ℕ) (p : MvPolynomial σ ℚ)
    (s : Finset ℕ) (hs : p.support.image (Finsupp.weight w) ⊆ s) :
    (∑ d ∈ s, weightedHomogeneousComponent w d p) = p := by
  calc
    _ = ∑ᶠ d : ℕ, weightedHomogeneousComponent w d p := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro d hd
      by_contra hds
      apply hd
      exact weightedComponent_zero_of_notMem w p d (fun hm => hds (hs hm))
    _ = p := sum_weightedHomogeneousComponent w p

/-- Homogeneous representatives span each eigenvalue in any quotient on
    which polynomial degree induces the given diagonal action. -/
theorem eigenspace_eq_map_homogeneous (w : σ → ℕ)
    (F : MvPolynomial σ ℚ →ₗ[ℚ] V) (hF : Function.Surjective F) (T : Module.End ℚ V)
    (hgrad : ∀ d p, p ∈ weightedHomogeneousSubmodule ℚ w d → T (F p) = (d : ℚ) • F p)
    (n : ℕ) :
    T.eigenspace (n : ℚ) = (weightedHomogeneousSubmodule ℚ w n).map F := by
  classical
  apply le_antisymm
  · intro v hv
    obtain ⟨p, hp⟩ := hF v
    let s := insert n (p.support.image (Finsupp.weight w))
    let vf : ℕ → V := fun j => F (weightedHomogeneousComponent w j p)
    let wf : ℕ → V := fun j => if j = n then v else 0
    have hs : p.support.image (Finsupp.weight w) ⊆ s := subset_insert _ _
    have hn : n ∈ s := mem_insert_self _ _
    have hsumv : (∑ j ∈ s, vf j) = v := by
      change (∑ j ∈ s, F (weightedHomogeneousComponent w j p)) = v
      rw [← map_sum, sum_weightedComponent_over w p s hs, hp]
    have hsumw : (∑ j ∈ s, wf j) = v := by simp [wf, hn]
    have hind : iSupIndep (fun j : ℕ => T.eigenspace (j : ℚ)) :=
      T.eigenspaces_iSupIndep.comp Nat.cast_injective
    have hmem : ∀ j ∈ s, vf j ∈ T.eigenspace (j : ℚ) ∧ wf j ∈ T.eigenspace (j : ℚ) := by
      intro j hj
      constructor
      · apply Module.End.mem_eigenspace_iff.mpr
        exact hgrad j _ (weightedHomogeneousComponent_mem _ _ _)
      · by_cases he : j = n
        · subst j
          simpa only [wf, if_pos rfl] using hv
        · simp only [wf, if_neg he]
          exact Submodule.zero_mem _
    have he := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind s vf wf hmem
      (hsumv.trans hsumw.symm) n hn
    change F (weightedHomogeneousComponent w n p) = (if n = n then v else 0) at he
    rw [if_pos rfl] at he
    exact ⟨_, weightedHomogeneousComponent_mem _ _ _, he⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hgrad n p hp)


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma esymm_homogeneous (k : ℕ) : (esymm ι ℚ k).IsHomogeneous k := by
  unfold esymm
  apply IsHomogeneous.sum
  intro s hs
  have hp := IsHomogeneous.prod s (fun i : ι => (X i : MvPolynomial ι ℚ)) (fun _ => 1)
    (fun i hi => isHomogeneous_X (R := ℚ) i)
  simpa only [sum_const, smul_eq_mul, mul_one, Finset.mem_powersetCard_univ.mp hs] using hp

lemma eulerDerivation_symmetric (p : MvPolynomial ι ℚ) (hp : p.IsSymmetric) :
    (eulerDerivation p).IsSymmetric := by
  intro τ
  rw [← rename_euler, hp τ]

noncomputable def eulerSym : Derivation ℚ (symmetricSubalgebra ι ℚ) (symmetricSubalgebra ι ℚ) :=
  restrictSymmetricDerivation eulerDerivation eulerDerivation_symmetric

lemma euler_homogeneous (p : MvPolynomial ι ℚ) (d : ℕ) (hp : p.IsHomogeneous d) :
    eulerDerivation p = (d : ℚ) • p := by
  rw [euler_apply]
  simpa only [← Nat.cast_smul_eq_nsmul ℚ] using hp.sum_X_mul_pderiv

lemma esymmAlgHom_image_homogeneous (N : ℕ) (d : ℕ)
    (p : MvPolynomial (Fin N) ℚ)
    (hp : p ∈ weightedHomogeneousSubmodule ℚ (fun i : Fin N => i.1 + 1) d) :
    ((esymmAlgHom ι ℚ N p).1).IsHomogeneous d := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨m, hm, rfl⟩ := hp
      change ((esymmAlgHom ι ℚ N (monomial m 1)).1).IsHomogeneous d
      rw [esymmAlgHom_apply, aeval_monomial]
      simp only [map_one, one_mul]
      have hprod := IsHomogeneous.prod m.support
        (fun i : Fin N => (esymm ι ℚ (i.1 + 1)) ^ m i)
        (fun i => (i.1 + 1) * m i)
        (fun i hi => (esymm_homogeneous (ι := ι) (i.1 + 1)).pow (m i))
      have hdegree : (∑ i ∈ m.support, (i.1 + 1) * m i) = d := by
        change Finsupp.weight (fun i : Fin N => i.1 + 1) m = d at hm
        simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using hm
      simpa only [Finsupp.prod, hdegree] using hprod
  | zero => simpa only [map_zero, Subalgebra.coe_zero] using isHomogeneous_zero ι ℚ d
  | add p q hp hq ihp ihq =>
      simpa only [map_add, Subalgebra.coe_add] using ihp.add ihq
  | smul r p hp ih =>
      simpa only [map_smul, Subalgebra.coe_smul, mem_homogeneousSubmodule] using
        (homogeneousSubmodule ι ℚ d).smul_mem r ih

lemma elementary_homogeneous_eigen (N d : ℕ) (p : MvPolynomial (Fin N) ℚ)
    (hp : p ∈ weightedHomogeneousSubmodule ℚ (fun i : Fin N => i.1 + 1) d) :
    eulerSym (esymmAlgHom ι ℚ N p) = (d : ℚ) • esymmAlgHom ι ℚ N p := by
  apply Subtype.ext
  exact euler_homogeneous _ d (esymmAlgHom_image_homogeneous N d p hp)

theorem elementary_preimage_homogeneous (N : ℕ) (hN : Fintype.card ι = N)
    (p : symmetricSubalgebra ι ℚ) (d : ℕ) (hp : p.1.IsHomogeneous d) :
    (esymmAlgEquiv ι ℚ hN).symm p ∈
      weightedHomogeneousSubmodule ℚ (fun i : Fin N => i.1 + 1) d := by
  have heig : p ∈ Module.End.eigenspace
      (eulerSym.toLinearMap : Module.End ℚ (symmetricSubalgebra ι ℚ)) (d : ℚ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    exact euler_homogeneous p.1 d hp
  have hmap := eigenspace_eq_map_homogeneous (fun i : Fin N => i.1 + 1)
    (esymmAlgHom ι ℚ N).toLinearMap (esymmAlgHom_surjective (σ := ι) ℚ hN.le)
    eulerSym.toLinearMap (elementary_homogeneous_eigen (ι := ι) N) d
  rw [hmap] at heig
  obtain ⟨q, hq, hqp⟩ := heig
  have heq : q = (esymmAlgEquiv ι ℚ hN).symm p := by
    apply (esymmAlgEquiv ι ℚ hN).injective
    rw [AlgEquiv.apply_symm_apply]
    change esymmAlgHom ι ℚ N q = p
    exact hqp
  exact heq ▸ hq


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def symmetricParameter (b : ℕ) (i : Fin (Fintype.card ι)) : symmetricSubalgebra ι ℚ :=
  if i.1 = 0 then diagonalSym else
    invariantCoefficientSym ((b : ℚ) / Fintype.card ι) (b + i.1)

def parameterDegree (b : ℕ) (i : Fin (Fintype.card ι)) : ℕ :=
  if i.1 = 0 then 1 else b + i.1

lemma symmetricParameter_range (b : ℕ) (ha : 0 < Fintype.card ι) :
    Set.range (symmetricParameter (ι := ι) b) =
      Set.range (fun i : Fin (Fintype.card ι - 1) => invariantCoefficientSym (ι := ι)
        ((b : ℚ) / Fintype.card ι) (b + 1 + i.1)) ∪ {diagonalSym} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 = 0
    · simp only [symmetricParameter, if_pos hi]
      exact Or.inr (Set.mem_singleton _)
    · apply Or.inl
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      simp only [symmetricParameter, if_neg hi]
      congr 1
      omega
  · rintro (⟨i, rfl⟩ | hp)
    · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
      simp only [symmetricParameter, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      congr 1
      omega
    · rcases hp with rfl
      exact ⟨⟨0, ha⟩, by simp [symmetricParameter]⟩

lemma finiteTailIdeal_eq_parameter_image (b : ℕ) (ha : 0 < Fintype.card ι) :
    finiteTailIdeal (ι := ι) b =
      Ideal.span (((symmetricSubalgebra ι ℚ).val) '' Set.range (symmetricParameter b)) := by
  rw [symmetricParameter_range b ha]
  unfold finiteTailIdeal finiteTailRelations
  congr 1
  simp only [Set.image_union, ← Set.range_comp, Set.image_singleton]
  rfl

theorem symmetricTailIdeal_eq_parameter_span (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b) :
    symmetricTailIdeal (ι := ι) b = Ideal.span (Set.range (symmetricParameter b)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (⟨⟨r, hr⟩, rfl⟩ | hp)
    · apply (mem_symmetric_span_iff _ _).mpr
      rw [← finiteTailIdeal_eq_parameter_image b ha]
      exact invariantCoefficient_mem_finiteTailIdeal b ha hb r hr
    · rcases hp with rfl
      exact Ideal.subset_span ⟨⟨0, ha⟩, by simp [symmetricParameter]⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.1 = 0
    · rw [symmetricParameter, if_pos hi]
      exact diagonalSym_mem b
    · rw [symmetricParameter, if_neg hi]
      exact invariantCoefficientSym_mem b (b + i.1) (by omega)

lemma diagonal_homogeneous : (diagonal : MvPolynomial ι ℚ).IsHomogeneous 1 := by
  unfold diagonal
  exact IsHomogeneous.sum _ _ 1 (fun i hi => isHomogeneous_X (R := ℚ) i)

lemma symmetricParameter_homogeneous (b : ℕ) (i : Fin (Fintype.card ι)) :
    ((symmetricParameter (ι := ι) b i).1).IsHomogeneous (parameterDegree b i) := by
  by_cases hi : i.1 = 0
  · simpa only [symmetricParameter, parameterDegree, if_pos hi, diagonalSym] using
      (diagonal_homogeneous (ι := ι))
  · simpa only [symmetricParameter, parameterDegree, if_neg hi, invariantCoefficientSym] using
      invariantCoefficient_homogeneous (ι := ι) ((b : ℚ) / Fintype.card ι) (b + i.1)

noncomputable def elementaryEquiv : MvPolynomial (Fin (Fintype.card ι)) ℚ ≃ₐ[ℚ]
    symmetricSubalgebra ι ℚ := esymmAlgEquiv ι ℚ rfl

noncomputable def polynomialParameter (b : ℕ) (i : Fin (Fintype.card ι)) :
    MvPolynomial (Fin (Fintype.card ι)) ℚ :=
  (elementaryEquiv (ι := ι)).symm (symmetricParameter b i)

lemma polynomialParameter_homogeneous (b : ℕ) (i : Fin (Fintype.card ι)) :
    (polynomialParameter (ι := ι) b i).IsWeightedHomogeneous (fun j => j.1 + 1) (parameterDegree b i) := by
  exact elementary_preimage_homogeneous _ rfl _ _ (symmetricParameter_homogeneous b i)

noncomputable def parameterIdeal (b : ℕ) : Ideal (MvPolynomial (Fin (Fintype.card ι)) ℚ) :=
  Ideal.span (Set.range (polynomialParameter (ι := ι) b))

lemma parameterIdeal_image (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b) :
    (parameterIdeal (ι := ι) b).map (elementaryEquiv (ι := ι)).toRingEquiv.toRingHom = symmetricTailIdeal b := by
  rw [symmetricTailIdeal_eq_parameter_span b ha hb]
  unfold parameterIdeal
  rw [Ideal.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1
  funext i
  exact AlgEquiv.apply_symm_apply _ _

theorem parameter_quotient_finite (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b)
    (hc : (Fintype.card ι).Coprime b) :
    Module.Finite ℚ (MvPolynomial (Fin (Fintype.card ι)) ℚ ⧸ parameterIdeal (ι := ι) b) := by
  letI := symmetric_tail_quotient_finite (ι := ι) b ha hc
  let e := Ideal.quotientEquivAlg (parameterIdeal (ι := ι) b) (symmetricTailIdeal b)
    elementaryEquiv (parameterIdeal_image b ha hb).symm
  exact Module.Finite.equiv e.symm.toLinearEquiv


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Ideal IsLocalRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma parameterDegree_pos (b : ℕ) (hb : 0 < b) (i : Fin (Fintype.card ι)) :
    0 < parameterDegree b i := by
  unfold parameterDegree
  split_ifs <;> omega

lemma polynomialParameter_mem_origin (b : ℕ) (hb : 0 < b) (i : Fin (Fintype.card ι)) :
    polynomialParameter (ι := ι) b i ∈ ParameterSequence.coordinateOrigin (Fintype.card ι) := by
  change constantCoeff (polynomialParameter (ι := ι) b i) = 0
  have h := (polynomialParameter_homogeneous (ι := ι) b i).coeff_eq_zero 0
    (by simpa using (Nat.ne_of_gt (parameterDegree_pos b hb i)).symm)
  exact h

lemma parameterIdeal_le_origin (b : ℕ) (hb : 0 < b) :
    parameterIdeal (ι := ι) b ≤ ParameterSequence.coordinateOrigin (Fintype.card ι) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact polynomialParameter_mem_origin b hb i

lemma weighted_parameter_prefix_homogeneous (b k : ℕ) :
    ReusedHilbert.IsWHomogIdeal (fun i : Fin (Fintype.card ι) => i.1 + 1)
      (Ideal.span {x | ∃ i : Fin (Fintype.card ι), i.1 < k ∧ polynomialParameter b i = x}) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨i, hi, rfl⟩ := hp
      intro d
      by_cases hd : d = parameterDegree b i
      · rw [hd, (polynomialParameter_homogeneous b i).weightedHomogeneousComponent_same]
        exact Ideal.subset_span ⟨i, hi, rfl⟩
      · rw [(polynomialParameter_homogeneous b i).weightedHomogeneousComponent_ne d hd]
        exact Ideal.zero_mem _
  | zero => intro d; simp
  | add p q hp hq ihp ihq => intro d; rw [map_add]; exact Ideal.add_mem _ (ihp d) (ihq d)
  | smul r p hp ih =>
      intro d
      rw [smul_eq_mul, ReusedHilbert.whomog_comp_mul]
      exact Ideal.sum_mem _ (fun ij hij => Ideal.mul_mem_left _ _ (ih ij.2))

theorem polynomialParameter_prefix_regular (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b)
    (hc : (Fintype.card ι).Coprime b) :
    ∀ k (hk : k < Fintype.card ι),
      IsSMulRegular (MvPolynomial (Fin (Fintype.card ι)) ℚ ⧸
        Ideal.span {x | ∃ i : Fin (Fintype.card ι), i.1 < k ∧ polynomialParameter b i = x})
          (polynomialParameter b ⟨k, hk⟩) := by
  let N := Fintype.card ι
  let R := MvPolynomial (Fin N) ℚ
  let m := ParameterSequence.coordinateOrigin N
  let A := ParameterSequence.LocalPolynomial N
  let ιmap : R →+* A := algebraMap R A
  let f : Fin N → A := fun i => ιmap (polynomialParameter (ι := ι) b i)
  letI := parameter_quotient_finite (ι := ι) b ha hb hc
  have hrad := ParameterSequence.localized_radical_eq_maximal m (parameterIdeal (ι := ι) b)
    (parameterIdeal_le_origin b hb)
  have hparam : Ideal.span (Set.range f) = (parameterIdeal (ι := ι) b).map ιmap := by
    rw [parameterIdeal, Ideal.map_span, ← Set.range_comp]
    rfl
  have hdepth : ∃ xs : List A, xs.length = N ∧ (∀ x ∈ xs, x ∈ maximalIdeal A) ∧
      RingTheory.Sequence.IsRegular A xs :=
    ⟨ParameterSequence.localCoordinates N, ParameterSequence.localCoordinates_length N,
      ParameterSequence.localCoordinates_mem_maximal N, ParameterSequence.localCoordinates_regular N⟩
  have hfmem : ∀ i, f i ∈ maximalIdeal A := by
    intro i
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A m _).mpr
      (polynomialParameter_mem_origin b hb i)
  have hfrad : ∀ p : Ideal A, p.IsPrime → Ideal.span (Set.range f) ≤ p → p = maximalIdeal A := by
    intro p hp hfp
    have hmp : maximalIdeal A ≤ p := by
      rw [← hrad]
      exact hp.isRadical.radical_le_iff.mpr (hparam ▸ hfp)
    exact ((maximalIdeal.isMaximal A).eq_of_le hp.ne_top hmp).symm
  have hloc := ReusedDepth.isRegular_prefix_of_only_maximalPrime hdepth f hfmem hfrad
  intro k hk
  let I : Ideal R := Ideal.span {x | ∃ i : Fin N, i.1 < k ∧ polynomialParameter b i = x}
  have hI : ReusedHilbert.IsWHomogIdeal (fun i : Fin N => i.1 + 1) I :=
    weighted_parameter_prefix_homogeneous b k
  have hIimage : I.map ιmap = Ideal.span {x | ∃ i : Fin N, i.1 < k ∧ f i = x} := by
    dsimp only [I]
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have hlocal : IsSMulRegular (A ⧸ I.map ιmap) (ιmap (polynomialParameter b ⟨k, hk⟩)) := by
    rw [hIimage]
    exact hloc k hk
  exact ReusedHilbert.local_to_global_isSMulRegular (fun i : Fin N => i.1 + 1) (fun i => by omega)
    I hI (polynomialParameter b ⟨k, hk⟩) m (ReusedHilbert.ker_constantCoeff_eq_irrelevant N) hlocal


end StuckyFormalization



namespace StuckyQ

open Polynomial Finset

noncomputable def qint (k : ℕ) : ℚ[X] := ∑ i ∈ range k, X ^ i
noncomputable def qfact (k : ℕ) : ℚ[X] := ∏ i ∈ Icc 1 k, qint i
noncomputable def C (m n : ℕ) : ℚ[X] :=
  qfact (m + n) / (qfact m * qfact n) / qint (m + n)

@[simp] lemma qint_zero : qint 0 = 0 := by simp [qint]
@[simp] lemma qint_one : qint 1 = 1 := by simp [qint]

lemma qint_succ (n : ℕ) : qint (n + 1) = qint n + X ^ n := by
  simp [qint, sum_range_succ]

lemma qint_add (m n : ℕ) : qint (m + n) = qint m + X ^ m * qint n := by
  simp only [qint, sum_range_add, pow_add, mul_sum]

lemma qint_const {n : ℕ} (hn : 0 < n) : (qint n).coeff 0 = 1 := by
  classical
  simp [qint, coeff_sum, coeff_X_pow, sum_ite_eq', hn.ne']

lemma qint_ne_zero {n : ℕ} (hn : 0 < n) : qint n ≠ 0 := by
  intro h
  have := qint_const hn
  rw [h, coeff_zero] at this
  exact zero_ne_one this

@[simp] lemma qfact_zero : qfact 0 = 1 := by simp [qfact]
@[simp] lemma qfact_one : qfact 1 = 1 := by simp [qfact]

lemma qfact_succ (n : ℕ) : qfact (n + 1) = qfact n * qint (n + 1) := by
  exact prod_Icc_succ_top (by omega) qint

lemma qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  classical
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact qint_ne_zero (by have := (mem_Icc.mp hi).1; omega)

lemma C_comm (m n : ℕ) : C m n = C n m := by
  simp only [C, add_comm m n, mul_comm (qfact m) (qfact n)]

lemma C_one_left {n : ℕ} (hn : 0 < n) : C 1 n = 1 := by
  rw [C, qfact_one, one_mul, add_comm 1 n, qfact_succ,
    mul_div_cancel_left₀ _ (qfact_ne_zero n)]
  exact EuclideanDomain.div_self (qint_ne_zero (by omega))

lemma C_one_right {n : ℕ} (hn : 0 < n) : C n 1 = 1 := by
  rw [C_comm]
  exact C_one_left hn

/-- The `q`-integers inherit coprimality. This is a subtraction-form Euclidean
    argument, so no factor `X` is inverted. -/
theorem qint_coprime (m n : ℕ) (h : m.Coprime n) : IsCoprime (qint m) (qint n) := by
  induction s : m + n using Nat.strong_induction_on generalizing m n with
  | h total ih =>
      by_cases hm : m = 0
      · subst m
        have hn : n = 1 := by simpa using h
        simpa only [hn, qint_zero, qint_one] using
          (isCoprime_one_right : IsCoprime (0 : ℚ[X]) 1)
      by_cases hn : n = 0
      · subst n
        have hm : m = 1 := by simpa using h
        simpa only [hm, qint_zero, qint_one] using
          (isCoprime_one_left : IsCoprime (1 : ℚ[X]) 0)
      by_cases hmn : m ≤ n
      · have hc : m.Coprime (n - m) := (Nat.coprime_sub_self_right hmn).mpr h
        have hlt : m + (n - m) < total := by omega
        have hx := ih (m + (n - m)) hlt m (n - m) hc rfl
        have hadd : n = (n - m) + m := by omega
        rw [hadd, qint_add]
        exact hx.add_mul_right_right _
      · have hc : (m - n).Coprime n :=
          (Nat.coprime_sub_self_left (by omega)).mpr h
        have hlt : m - n + n < total := by omega
        have hx := ih (m - n + n) hlt (m - n) n hc rfl
        have hadd : m = (m - n) + n := by omega
        rw [hadd, qint_add]
        exact hx.add_mul_right_left _


end StuckyQ

namespace StuckyQ

open Polynomial

noncomputable def gaussian : ℕ → ℕ → ℚ[X]
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, n + 1 => gaussian m (n + 1) + X ^ (m + 1) * gaussian (m + 1) n
termination_by m n => m + n

theorem gaussian_factorial (m n : ℕ) :
    gaussian m n * (qfact m * qfact n) = qfact (m + n) := by
  induction m, n using gaussian.induct with
  | case1 n => simp [gaussian]
  | case2 m => simp [gaussian]
  | case3 m n ih₁ ih₂ =>
    have h₁ : gaussian m (n + 1) * (qfact (m + 1) * qfact (n + 1)) =
        qfact (m + (n + 1)) * qint (m + 1) := by
      rw [qfact_succ m]
      calc
        _ = (gaussian m (n + 1) * (qfact m * qfact (n + 1))) * qint (m + 1) := by ring
        _ = _ := by rw [ih₁]
    have h₂ : gaussian (m + 1) n * (qfact (m + 1) * qfact (n + 1)) =
        qfact ((m + 1) + n) * qint (n + 1) := by
      rw [qfact_succ n]
      calc
        _ = (gaussian (m + 1) n * (qfact (m + 1) * qfact n)) * qint (n + 1) := by ring
        _ = _ := by rw [ih₂]
    rw [gaussian, add_mul, mul_assoc (X ^ _), h₁, h₂]
    have hs : m + (n + 1) = (m + 1) + n := by omega
    rw [hs]
    calc
      _ = qfact ((m + 1) + n) * (qint (m + 1) + X ^ (m + 1) * qint (n + 1)) := by ring
      _ = qfact ((m + 1) + n) * qint ((m + 1) + (n + 1)) := by
        rw [← qint_add (m + 1) (n + 1)]
      _ = qfact ((m + 1) + (n + 1)) := by
        simpa only [Nat.add_assoc] using (qfact_succ ((m + 1) + n)).symm

theorem factorial_div_eq_gaussian (m n : ℕ) :
    qfact (m + n) / (qfact m * qfact n) = gaussian m n := by
  rw [← gaussian_factorial m n,
    mul_div_cancel_right₀ _ (mul_ne_zero (qfact_ne_zero m) (qfact_ne_zero n))]

theorem C_eq_gaussian_div (m n : ℕ) :
    C m n = gaussian m n / qint (m + n) := by
  rw [C, factorial_div_eq_gaussian]

theorem gaussian_cross (m n : ℕ) :
    qint (m + 1) * gaussian (m + 1) n =
      qint ((m + 1) + n) * gaussian m n := by
  apply mul_left_cancel₀ (mul_ne_zero (qfact_ne_zero m) (qfact_ne_zero n))
  calc
    _ = gaussian (m + 1) n * (qfact (m + 1) * qfact n) := by rw [qfact_succ]; ring
    _ = qfact ((m + 1) + n) := gaussian_factorial _ _
    _ = qfact (m + n) * qint ((m + 1) + n) := by
      rw [show (m + 1) + n = (m + n) + 1 by omega, qfact_succ]
    _ = _ := by rw [← gaussian_factorial m n]; ring

theorem qint_total_dvd_gaussian {m n : ℕ} (hm : 0 < m) (hc : m.Coprime n) :
    qint (m + n) ∣ gaussian m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hcop : IsCoprime (qint (k + 1 + n)) (qint (k + 1)) :=
    qint_coprime _ _ (Nat.coprime_self_add_left.mpr hc.symm)
  apply hcop.dvd_of_dvd_mul_left
  rw [gaussian_cross k n]
  exact dvd_mul_right _ _

theorem qint_mul_C {m n : ℕ} (hm : 0 < m) (hc : m.Coprime n) :
    qint (m + n) * C m n = gaussian m n := by
  rw [C_eq_gaussian_div]
  exact EuclideanDomain.mul_div_cancel' (qint_ne_zero (by omega))
    (qint_total_dvd_gaussian hm hc)


end StuckyQ


namespace StuckyQ

open Polynomial Finset

lemma qfact_add (m n : ℕ) : qfact (m + n) = qfact m * ∏ i ∈ range n, qint (m + 1 + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, qfact_succ, ih, prod_range_succ]
      rw [show m + n + 1 = m + 1 + n by omega]
      ring

lemma qfact_eq_prod_fin (a : ℕ) : qfact a = ∏ i : Fin a, qint (i.1 + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [qfact_succ, ih, Fin.prod_univ_castSucc]
      rfl

theorem C_mul_qfact {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) :
    C a b * qfact a = ∏ i : Fin (a - 1), qint (b + 1 + i.1) := by
  have hfact : C a b * (qfact a * qfact b) = qfact (a + b - 1) := by
    apply mul_left_cancel₀ (qint_ne_zero (by omega : 0 < a + b))
    calc
      _ = (qint (a + b) * C a b) * (qfact a * qfact b) := by ring
      _ = qfact (a + b) := by rw [qint_mul_C ha hc, gaussian_factorial]
      _ = _ := by
        have hs : a + b = (a + b - 1) + 1 := by omega
        nth_rw 1 [hs]
        rw [qfact_succ]
        rw [← hs]
        ring
  apply mul_right_cancel₀ (qfact_ne_zero b)
  calc
    _ = qfact (a + b - 1) := by simpa only [mul_assoc] using hfact
    _ = qfact b * ∏ i ∈ range (a - 1), qint (b + 1 + i) := by
      rw [show a + b - 1 = b + (a - 1) by omega, qfact_add]
    _ = _ := by rw [Finset.prod_range]; ring

lemma one_sub_X_pow (n : ℕ) : (1 - X ^ n : ℚ[X]) = (1 - X) * qint n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [qint_succ, pow_succ]
      linear_combination ih

theorem catalan_factor_identity {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) :
    C a b * (∏ i : Fin a, (1 - X ^ (i.1 + 1))) =
      (1 - X) * ∏ i : Fin (a - 1), (1 - X ^ (b + 1 + i.1)) := by
  simp_rw [one_sub_X_pow]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin, ← qfact_eq_prod_fin]
  have hp : (1 - X : ℚ[X]) * (1 - X) ^ (a - 1) = (1 - X) ^ a := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    _ = (1 - X) ^ a * (C a b * qfact a) := by ring
    _ = _ := by rw [C_mul_qfact ha hc, ← hp]; ring


end StuckyQ


namespace StuckyFormalization

open Polynomial LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [AddCommGroup M] [Module ℚ M] [LieRingModule L M] [LieModule ℚ L M]
  [Module.Finite ℚ M] {h e f : L}

theorem unimodal_of_rational_weight_character (t : IsSl2Triple h e f)
    (p : ℚ[X]) (E : ℚ) (hE : 0 ≤ E)
    (hchar : ∀ i, p.coeff i =
      (finrank ℚ (WeightSpace (M := M) h ((i : ℚ) - E)) : ℚ)) :
    Unimodal ((1 + X) * p) := by
  refine ⟨⌊E⌋₊ + 1, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
        rw [coeff_one_add_X_mul_zero, coeff_one_add_X_mul_succ, hchar 1]
        have : (0 : ℚ) ≤ (finrank ℚ (WeightSpace (M := M) h ((1 : ℚ) - E)) : ℚ) := by positivity
        linarith
    | succ j =>
        rw [coeff_one_add_X_mul_succ, coeff_one_add_X_mul_succ]
        change p.coeff (j + 1) + p.coeff j ≤ p.coeff (j + 2) + p.coeff (j + 1)
        have hμ : (j : ℚ) - E < 0 := by
          have hj : j < ⌊E⌋₊ := by omega
          have hj' : (j : ℚ) < (⌊E⌋₊ : ℕ) := by exact_mod_cast hj
          linarith [Nat.floor_le hE]
        have hs : ((j + 2 : ℕ) : ℚ) - E = ((j : ℚ) - E) + 2 := by push_cast; ring
        have hle : p.coeff j ≤ p.coeff (j + 2) := by
          rw [hchar, hchar, hs]
          exact_mod_cast weight_finrank_le_of_neg (M := M) t ((j : ℚ) - E) hμ
        linarith
  · intro i hi
    cases i with
    | zero => omega
    | succ j =>
        rw [coeff_one_add_X_mul_succ, coeff_one_add_X_mul_succ]
        change p.coeff (j + 2) + p.coeff (j + 1) ≤ p.coeff (j + 1) + p.coeff j
        have hμ : (0 : ℚ) < ((j + 2 : ℕ) : ℚ) - E := by
          have hj : ⌊E⌋₊ ≤ j := by omega
          have hj' : ((⌊E⌋₊ : ℕ) : ℚ) ≤ j := by exact_mod_cast hj
          push_cast
          linarith [Nat.lt_floor_add_one E]
        have hs : ((((j + 2 : ℕ) : ℚ) - E) - 2) = (j : ℚ) - E := by push_cast; ring
        have hle : p.coeff (j + 2) ≤ p.coeff j := by
          rw [hchar, hchar]
          have hh := weight_finrank_le_of_pos (M := M) t (((j + 2 : ℕ) : ℚ) - E) hμ
          rw [hs] at hh
          exact_mod_cast hh
        linarith

end StuckyFormalization

namespace StuckyFormalization

lemma eigenspace_shift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) (s μ : ℚ) :
    (T + s • LinearMap.id).eigenspace (μ + s) = T.eigenspace μ := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change T v + s • v = (μ + s) • v ↔ T v = μ • v
  rw [add_smul, add_right_cancel_iff]


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eulerSym_invariantCoefficient (c : ℚ) (r : ℕ) :
    eulerSym (invariantCoefficientSym (ι := ι) c r) =
      (r : symmetricSubalgebra ι ℚ) * invariantCoefficientSym c r := by
  apply Subtype.ext
  change eulerDerivation (invariantCoefficient c r) =
    (r : MvPolynomial ι ℚ) * invariantCoefficient c r
  have h := euler_homogeneous (invariantCoefficient (ι := ι) c r) r
    (invariantCoefficient_homogeneous c r)
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast] using h

theorem symmetricTailIdeal_euler_stable (b : ℕ) :
    ∀ p, p ∈ symmetricTailIdeal (ι := ι) b → eulerSym p ∈ symmetricTailIdeal b := by
  apply derivation_span_stable
  rintro _ (⟨⟨r, hr⟩, rfl⟩ | hp)
  · rw [eulerSym_invariantCoefficient]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨⟨r, hr⟩, rfl⟩))
  · rcases hp with rfl
    have he : eulerSym (diagonalSym (ι := ι)) = diagonalSym := by
      apply Subtype.ext
      exact euler_diagonal
    rw [he]
    exact diagonalSym_mem b

theorem symmetricTailIdeal_ne_top (b : ℕ) (hb : 0 < b) : symmetricTailIdeal (ι := ι) b ≠ ⊤ := by
  let CC : symmetricSubalgebra ι ℚ →+* ℚ :=
    (MvPolynomial.constantCoeff : MvPolynomial ι ℚ →+* ℚ).comp (symmetricSubalgebra ι ℚ).val.toRingHom
  have hle : symmetricTailIdeal (ι := ι) b ≤ RingHom.ker CC := by
    apply Ideal.span_le.mpr
    rintro _ (⟨⟨r, hr⟩, rfl⟩ | hp)
    · change constantCoeff (invariantCoefficient ((b : ℚ) / Fintype.card ι) r) = 0
      exact (invariantCoefficient_homogeneous (ι := ι) _ r).coeff_eq_zero (d := 0) (by simp; omega)
    · rcases hp with rfl
      change constantCoeff (diagonal : MvPolynomial ι ℚ) = 0
      simp [diagonal]
  intro htop
  have hmem : (1 : symmetricSubalgebra ι ℚ) ∈ symmetricTailIdeal b := by rw [htop]; trivial
  have hz := hle hmem
  change CC 1 = 0 at hz
  rw [map_one] at hz
  exact one_ne_zero hz

noncomputable def symmetricTailSubmodule (b : ℕ) : Submodule ℚ (symmetricSubalgebra ι ℚ) :=
  (symmetricTailIdeal (ι := ι) b).restrictScalars ℚ

abbrev SymmetricQuotient (b : ℕ) := symmetricSubalgebra ι ℚ ⧸ symmetricTailSubmodule (ι := ι) b

theorem symmetricQuotient_finite (b : ℕ) (ha : 0 < Fintype.card ι)
    (hc : (Fintype.card ι).Coprime b) : Module.Finite ℚ (SymmetricQuotient (ι := ι) b) :=
  symmetric_tail_quotient_finite b ha hc

noncomputable def symQuotientEuler (b : ℕ) : Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  (symmetricTailSubmodule (ι := ι) b).mapQ (symmetricTailSubmodule b) (eulerSym (ι := ι)).toLinearMap
    (fun p hp => symmetricTailIdeal_euler_stable b p hp)

noncomputable def commMultiplyLinear {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) : Module.End ℚ R where
  toFun p := r * p
  map_add' := mul_add r
  map_smul' s p := by simpa only [RingHom.id_apply] using mul_smul_comm s r p

noncomputable def symQuotientMultiply (b : ℕ) (r : symmetricSubalgebra ι ℚ) :
    Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  (symmetricTailSubmodule b).mapQ (symmetricTailSubmodule b) (commMultiplyLinear r)
    (fun p hp => Ideal.mul_mem_left _ r hp)

noncomputable def symQuotientLaplacian (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  (symmetricTailSubmodule b).mapQ (symmetricTailSubmodule b)
    (centeredLaplacianSym ((b : ℚ) / Fintype.card ι))
    (fun p hp => centeredLaplacianSym_symmetricTail_stable b ha hb p hp)

@[simp] lemma symQuotientEuler_mk (b : ℕ) (p : symmetricSubalgebra ι ℚ) :
    symQuotientEuler b (Submodule.Quotient.mk p) = Submodule.Quotient.mk (eulerSym p) := rfl

@[simp] lemma symQuotientMultiply_mk (b : ℕ) (r p : symmetricSubalgebra ι ℚ) :
    symQuotientMultiply b r (Submodule.Quotient.mk p) = Submodule.Quotient.mk (r * p) := rfl

@[simp] lemma symQuotientLaplacian_mk (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b)
    (p : symmetricSubalgebra ι ℚ) :
    symQuotientLaplacian b ha hb (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p) := rfl

noncomputable def quadraticSym : symmetricSubalgebra ι ℚ := ⟨quadratic, rename_quadratic⟩

noncomputable def symQuotientH (b : ℕ) : Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  symQuotientEuler (ι := ι) b + centerShift (ι := ι) b • LinearMap.id

noncomputable def symQuotientE (b : ℕ) : Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  (-1 / 2 : ℚ) • symQuotientMultiply (ι := ι) b quadraticSym

noncomputable def symQuotientF (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    Module.End ℚ (SymmetricQuotient (ι := ι) b) :=
  (1 / 2 : ℚ) • symQuotientLaplacian (ι := ι) b ha hb


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

local instance stuckyEndLieRing2 {V : Type*} [AddCommGroup V] [Module ℚ V] :
    LieRing (Module.End ℚ V) := LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eulerSym_mul (p q : symmetricSubalgebra ι ℚ) :
    eulerSym (p * q) = p * eulerSym q + eulerSym p * q := by
  simpa only [smul_eq_mul, mul_comm q] using eulerSym.leibniz p q

lemma eulerSym_quadratic : eulerSym (quadraticSym (ι := ι)) = 2 * quadraticSym := by
  apply Subtype.ext
  exact euler_quadratic

lemma eulerSym_centeredLaplacian_comm (c : ℚ) (p : symmetricSubalgebra ι ℚ) :
    eulerSym (centeredLaplacianSym c p) =
      centeredLaplacianSym c (eulerSym p) - 2 * centeredLaplacianSym c p := by
  apply Subtype.ext
  exact euler_centeredLaplacian_comm c p.1

theorem symQuotientEuler_quadratic_comm (b : ℕ) :
    ⁅symQuotientEuler (ι := ι) b, symQuotientMultiply (ι := ι) b quadraticSym⁆ =
      2 • symQuotientMultiply (ι := ι) b quadraticSym := by
  apply LinearMap.ext
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ p =>
    simp only [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, symQuotientEuler_mk, symQuotientMultiply_mk, two_smul]
    change (symmetricTailSubmodule b).mkQ (eulerSym (quadraticSym * p)) -
      (symmetricTailSubmodule b).mkQ (quadraticSym * eulerSym p) =
      (symmetricTailSubmodule b).mkQ (quadraticSym * p) + (symmetricTailSubmodule b).mkQ (quadraticSym * p)
    rw [← map_sub]
    have h : eulerSym (quadraticSym * p) - quadraticSym * eulerSym p =
        quadraticSym * p + quadraticSym * p := by rw [eulerSym_mul, eulerSym_quadratic]; ring
    rw [h, map_add]

theorem symQuotientEuler_laplacian_comm (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    ⁅symQuotientEuler (ι := ι) b, symQuotientLaplacian b ha hb⁆ =
      -(2 • symQuotientLaplacian b ha hb) := by
  apply LinearMap.ext
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ p =>
    simp only [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, two_smul, LinearMap.add_apply, symQuotientEuler_mk,
      symQuotientLaplacian_mk]
    change (symmetricTailSubmodule b).mkQ (eulerSym (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p)) -
      (symmetricTailSubmodule b).mkQ (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) (eulerSym p)) =
      -((symmetricTailSubmodule b).mkQ (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p) +
        (symmetricTailSubmodule b).mkQ (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p))
    rw [← map_sub]
    have h : eulerSym (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p) -
        centeredLaplacianSym ((b : ℚ) / Fintype.card ι) (eulerSym p) =
        -(centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p +
          centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p) := by
      rw [eulerSym_centeredLaplacian_comm]
      ring
    rw [h, map_neg, map_add]

lemma symQuotient_id_lie (b : ℕ) (T : Module.End ℚ (SymmetricQuotient (ι := ι) b)) :
    ⁅(LinearMap.id : Module.End ℚ (SymmetricQuotient (ι := ι) b)), T⁆ = 0 := by
  apply LinearMap.ext
  intro v
  simp [Ring.lie_def]

theorem symQuotientH_E_comm (b : ℕ) :
    ⁅symQuotientH (ι := ι) b, symQuotientE (ι := ι) b⁆ = 2 • symQuotientE (ι := ι) b := by
  unfold symQuotientH symQuotientE
  rw [add_lie, end_smul_lie, end_lie_smul, symQuotient_id_lie, smul_zero, add_zero,
    symQuotientEuler_quadratic_comm]
  simp only [two_smul, smul_add]

theorem symQuotientH_F_comm (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    ⁅symQuotientH (ι := ι) b, symQuotientF b ha hb⁆ = -(2 • symQuotientF b ha hb) := by
  unfold symQuotientH symQuotientF
  rw [add_lie, end_smul_lie, end_lie_smul, symQuotient_id_lie, smul_zero, add_zero,
    symQuotientEuler_laplacian_comm]
  simp only [two_smul, smul_add, smul_neg]


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset

local instance stuckyEndLieRing3 {V : Type*} [AddCommGroup V] [Module ℚ V] :
    LieRing (Module.End ℚ V) := LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma symmetric_radial_identity (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b)
    (p : symmetricSubalgebra ι ℚ) :
    centeredLaplacianSym ((b : ℚ) / Fintype.card ι) (quadraticSym * p) -
        quadraticSym * centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p =
      4 * eulerSym p - 4 * algebraMap ℚ (symmetricSubalgebra ι ℚ) (1 / (Fintype.card ι : ℚ)) *
        diagonalSym * totalDerivativeSym p +
          algebraMap ℚ (symmetricSubalgebra ι ℚ) (4 * centerShift (ι := ι) b) * p := by
  let c : ℚ := (b : ℚ) / Fintype.card ι
  have hca : C c * (Fintype.card ι : MvPolynomial ι ℚ) = (b : MvPolynomial ι ℚ) := by
    simpa only [c, map_mul, map_natCast] using
      congr_arg (C : ℚ →+* MvPolynomial ι ℚ) (singular_parameters b ha hb).1
  have hs4 : 4 * centerShift (ι := ι) b =
      2 * ((Fintype.card ι : ℚ) - 1) * (1 - b) := by
    unfold centerShift
    ring
  have hK : 2 * ((Fintype.card ι : MvPolynomial ι ℚ) - 1) *
      (1 - C c * (Fintype.card ι : MvPolynomial ι ℚ)) = C (4 * centerShift (ι := ι) b) := by
    rw [hca, hs4]
    norm_num only [map_mul, map_sub, map_one, map_natCast, map_ofNat]
  apply Subtype.ext
  change centeredLaplacian c (quadratic * p.1) - quadratic * centeredLaplacian c p.1 =
    4 * eulerDerivation p.1 - 4 * inverseCard * diagonal * totalDerivative p.1 +
      C (4 * centerShift (ι := ι) b) * p.1
  rw [centeredLaplacian_quadratic_comm ha, hK,
    totalDunkl_of_symmetric c p.1 p.2]

lemma symQuotientMk_algebraMap_mul (b : ℕ) (r : ℚ) (p : symmetricSubalgebra ι ℚ) :
    (symmetricTailSubmodule b).mkQ (algebraMap ℚ (symmetricSubalgebra ι ℚ) r * p) =
      r • (symmetricTailSubmodule b).mkQ p := by
  simpa only [Algebra.smul_def] using (symmetricTailSubmodule (ι := ι) b).mkQ.map_smul r p

theorem symQuotientLaplacian_quadratic_end_comm (b : ℕ)
    (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    ⁅symQuotientLaplacian (ι := ι) b ha hb, symQuotientMultiply (ι := ι) b quadraticSym⁆ =
      (4 : ℚ) • symQuotientH (ι := ι) b := by
  apply LinearMap.ext
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ p =>
    simp only [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      symQuotientLaplacian_mk, symQuotientMultiply_mk, symQuotientH, LinearMap.add_apply,
      symQuotientEuler_mk, LinearMap.id_apply]
    have hz : (symmetricTailSubmodule b).mkQ
        (4 * algebraMap ℚ (symmetricSubalgebra ι ℚ) (1 / (Fintype.card ι : ℚ)) *
          diagonalSym * totalDerivativeSym p) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero (symmetricTailSubmodule (ι := ι) b)).mpr
      change _ ∈ symmetricTailIdeal b
      have hm := Ideal.mul_mem_left (symmetricTailIdeal (ι := ι) b)
        (4 * algebraMap ℚ (symmetricSubalgebra ι ℚ) (1 / (Fintype.card ι : ℚ)) * totalDerivativeSym p)
        (diagonalSym_mem b)
      convert hm using 1 <;> ring
    change (symmetricTailSubmodule b).mkQ
        (centeredLaplacianSym ((b : ℚ) / Fintype.card ι) (quadraticSym * p)) -
      (symmetricTailSubmodule b).mkQ (quadraticSym *
        centeredLaplacianSym ((b : ℚ) / Fintype.card ι) p) =
      (4 : ℚ) • ((symmetricTailSubmodule b).mkQ (eulerSym p) +
        centerShift (ι := ι) b • (symmetricTailSubmodule b).mkQ p)
    rw [← map_sub, symmetric_radial_identity b ha (by omega), map_add, map_sub, hz, sub_zero]
    have h4 : (4 : symmetricSubalgebra ι ℚ) = algebraMap ℚ (symmetricSubalgebra ι ℚ) 4 :=
      (map_ofNat _ _).symm
    rw [h4, symQuotientMk_algebraMap_mul, symQuotientMk_algebraMap_mul,
      smul_add, smul_smul]

end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset
local instance stuckyEndLieRing4 {V : Type*} [AddCommGroup V] [Module ℚ V] :
    LieRing (Module.End ℚ V) := LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem symQuotientE_F_comm (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 1 < b) :
    ⁅symQuotientE (ι := ι) b, symQuotientF b ha hb⁆ = symQuotientH b := by
  have hrev : ⁅symQuotientMultiply (ι := ι) b quadraticSym, symQuotientLaplacian b ha hb⁆ =
      (-4 : ℚ) • symQuotientH (ι := ι) b := by
    calc
      _ = -⁅symQuotientLaplacian (ι := ι) b ha hb, symQuotientMultiply (ι := ι) b (quadraticSym (ι := ι))⁆ := (lie_skew _ _).symm
      _ = _ := by
        rw [symQuotientLaplacian_quadratic_end_comm]
        exact (neg_smul (4 : ℚ) (symQuotientH (ι := ι) b)).symm
  unfold symQuotientE symQuotientF
  rw [end_smul_lie, end_lie_smul, hrev, smul_smul, smul_smul]
  norm_num

theorem symQuotientH_ne_zero (b : ℕ) (ha : 1 < Fintype.card ι) (hb : 1 < b) :
    symQuotientH (ι := ι) b ≠ 0 := by
  have hs : centerShift (ι := ι) b ≠ 0 := by
    unfold centerShift
    apply div_ne_zero
    · apply mul_ne_zero
      · have h : (1 : ℚ) < Fintype.card ι := by exact_mod_cast ha
        linarith
      · have h : (1 : ℚ) < b := by exact_mod_cast hb
        linarith
    · norm_num
  have hone : (symmetricTailSubmodule (ι := ι) b).mkQ (1 : symmetricSubalgebra ι ℚ) ≠ 0 := by
    intro h
    have hmem : (1 : symmetricSubalgebra ι ℚ) ∈ symmetricTailIdeal (ι := ι) b :=
      (Submodule.Quotient.mk_eq_zero (symmetricTailSubmodule (ι := ι) b)).mp h
    exact symmetricTailIdeal_ne_top b (lt_trans Nat.zero_lt_one hb)
      ((Ideal.eq_top_iff_one _).mpr hmem)
  intro h
  have hv := congr_arg (fun T : Module.End ℚ (SymmetricQuotient (ι := ι) b) =>
    T ((symmetricTailSubmodule b).mkQ (1 : symmetricSubalgebra ι ℚ))) h
  change (symmetricTailSubmodule b).mkQ (eulerSym (1 : symmetricSubalgebra ι ℚ)) +
    centerShift (ι := ι) b • (symmetricTailSubmodule b).mkQ (1 : symmetricSubalgebra ι ℚ) = 0 at hv
  rw [Derivation.map_one_eq_zero, map_zero, zero_add] at hv
  have hz := congrArg (fun v : SymmetricQuotient (ι := ι) b =>
    (centerShift (ι := ι) b)⁻¹ • v) hv
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_zero] at hz
  exact hone hz

theorem symQuotient_sl2 (b : ℕ) (ha : 1 < Fintype.card ι) (hb : 1 < b) :
    IsSl2Triple (symQuotientH (ι := ι) b) (symQuotientE b)
      (symQuotientF b (lt_trans Nat.zero_lt_one ha) hb) where
  h_ne_zero := symQuotientH_ne_zero b ha hb
  lie_e_f := symQuotientE_F_comm b _ _
  lie_h_e_nsmul := symQuotientH_E_comm b
  lie_h_f_nsmul := symQuotientH_F_comm b _ _


end StuckyFormalization

namespace StuckyFormalization

open MvPolynomial Finset Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma parameter_degree_product (b : ℕ) (ha : 0 < Fintype.card ι) :
    (∏ i : Fin (Fintype.card ι), (1 - (Polynomial.X : Polynomial ℚ) ^ parameterDegree b i)) =
      (1 - Polynomial.X) * ∏ j : Fin (Fintype.card ι - 1),
        (1 - Polynomial.X ^ (b + 1 + j.1)) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold parameterDegree
  rw [hN, Fin.prod_univ_succ]
  simp only [Fin.val_zero, if_pos rfl, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, if_true, if_false, Nat.add_sub_cancel, Nat.succ_sub_one, pow_one]
  congr 1
  apply prod_congr rfl
  intro i hi
  have he : b + (i.1 + 1) = b + 1 + i.1 := by omega
  exact congrArg (fun k : ℕ => 1 - (Polynomial.X : Polynomial ℚ) ^ k) he

lemma parameter_factor_identity (b : ℕ) (ha : 0 < Fintype.card ι)
    (hc : (Fintype.card ι).Coprime b) :
    StuckyQ.C (Fintype.card ι) b *
        (∏ i : Fin (Fintype.card ι), (1 - (Polynomial.X : Polynomial ℚ) ^ (i.1 + 1))) =
      ∏ i : Fin (Fintype.card ι), (1 - Polynomial.X ^ parameterDegree b i) := by
  rw [parameter_degree_product (ι := ι) b ha]
  exact StuckyQ.catalan_factor_identity ha hc

noncomputable def fullParameterIdeal (b : ℕ) : Ideal (MvPolynomial (Fin (Fintype.card ι)) ℚ) :=
  Ideal.span {x | ∃ i : Fin (Fintype.card ι), i.1 < Fintype.card ι ∧ polynomialParameter b i = x}

lemma fullParameterIdeal_eq (b : ℕ) : fullParameterIdeal (ι := ι) b = parameterIdeal b := by
  unfold fullParameterIdeal parameterIdeal
  congr 1
  ext x
  exact ⟨fun ⟨i, hi, hix⟩ => ⟨i, hix⟩, fun ⟨i, hix⟩ => ⟨i, i.2, hix⟩⟩

noncomputable def parameterQuotientLinearEquiv (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b) :
    (MvPolynomial (Fin (Fintype.card ι)) ℚ ⧸ fullParameterIdeal (ι := ι) b) ≃ₗ[ℚ]
      SymmetricQuotient (ι := ι) b :=
  (Ideal.quotientEquivAlg (fullParameterIdeal (ι := ι) b) (symmetricTailIdeal b)
    elementaryEquiv (by
      rw [fullParameterIdeal_eq]
      exact (parameterIdeal_image (ι := ι) b ha hb).symm)).toLinearEquiv

@[simp] lemma parameterQuotientLinearEquiv_mk (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b)
    (p : MvPolynomial (Fin (Fintype.card ι)) ℚ) :
    parameterQuotientLinearEquiv b ha hb (Submodule.Quotient.mk p) =
      (symmetricTailSubmodule b).mkQ (elementaryEquiv p) := rfl

noncomputable def elementaryQuotientMap (b : ℕ) :
    MvPolynomial (Fin (Fintype.card ι)) ℚ →ₗ[ℚ] SymmetricQuotient (ι := ι) b :=
  (symmetricTailSubmodule b).mkQ.comp (elementaryEquiv (ι := ι)).toLinearEquiv.toLinearMap

lemma elementaryQuotientMap_surjective (b : ℕ) : Function.Surjective (elementaryQuotientMap (ι := ι) b) :=
  (symmetricTailSubmodule b).mkQ_surjective.comp (elementaryEquiv (ι := ι)).surjective

lemma elementaryQuotientMap_homogeneous (b d : ℕ)
    (p : MvPolynomial (Fin (Fintype.card ι)) ℚ)
    (hp : p ∈ weightedHomogeneousSubmodule ℚ (fun i : Fin (Fintype.card ι) => i.1 + 1) d) :
    symQuotientEuler (ι := ι) b (elementaryQuotientMap (ι := ι) b p) = (d : ℚ) • elementaryQuotientMap (ι := ι) b p := by
  change (symmetricTailSubmodule b).mkQ (eulerSym (elementaryEquiv p)) =
    (d : ℚ) • (symmetricTailSubmodule b).mkQ (elementaryEquiv p)
  have he : elementaryEquiv (ι := ι) p = esymmAlgHom ι ℚ (Fintype.card ι) p := rfl
  rw [he, elementary_homogeneous_eigen (Fintype.card ι) d p hp, map_smul]

theorem catalan_euler_character (b : ℕ) (ha : 0 < Fintype.card ι) (hb : 0 < b)
    (hc : (Fintype.card ι).Coprime b) (d : ℕ) :
    (StuckyQ.C (Fintype.card ι) b).coeff d =
      (finrank ℚ ((symQuotientEuler (ι := ι) b).eigenspace (d : ℚ)) : ℚ) := by
  let N := Fintype.card ι
  let R := MvPolynomial (Fin N) ℚ
  let qmap : R →ₗ[ℚ] R ⧸ fullParameterIdeal (ι := ι) b :=
    (Submodule.mkQ (fullParameterIdeal (ι := ι) b)).restrictScalars ℚ
  let P : Submodule ℚ (R ⧸ fullParameterIdeal (ι := ι) b) :=
    (weightedHomogeneousSubmodule ℚ (fun i : Fin N => i.1 + 1) d).map qmap
  let e := parameterQuotientLinearEquiv (ι := ι) b ha hb
  have hcoeff : (StuckyQ.C N b).coeff d = (finrank ℚ P : ℚ) :=
    ReusedHilbert.character_of_regular_seq (parameterDegree (ι := ι) b) (fun i : Fin N => i.1 + 1)
      (fun i => by omega) (polynomialParameter (ι := ι) b) (polynomialParameter_homogeneous (ι := ι) b)
      (polynomialParameter_prefix_regular (ι := ι) b ha hb hc) (StuckyQ.C N b)
      (parameter_factor_identity (ι := ι) b ha hc) d
  have hmap : P.map e.toLinearMap =
      (weightedHomogeneousSubmodule ℚ (fun i : Fin N => i.1 + 1) d).map (elementaryQuotientMap (ι := ι) b) := by
    change Submodule.map e.toLinearMap (Submodule.map qmap _) = _
    rw [← Submodule.map_comp]
    congr 1
  have heigen := eigenspace_eq_map_homogeneous (fun i : Fin N => i.1 + 1)
    (elementaryQuotientMap (ι := ι) b) (elementaryQuotientMap_surjective (ι := ι) b) (symQuotientEuler (ι := ι) b)
      (elementaryQuotientMap_homogeneous (ι := ι) b) d
  calc
    _ = (finrank ℚ P : ℚ) := hcoeff
    _ = (finrank ℚ (P.map e.toLinearMap) : ℚ) := by
      exact_mod_cast (e.finrank_map_eq P).symm
    _ = _ := by rw [hmap, ← heigen]


end StuckyFormalization

namespace StuckyFormalization

open Polynomial Module

local instance stuckyEndLieRing5 {V : Type*} [AddCommGroup V] [Module ℚ V] :
    LieRing (Module.End ℚ V) := LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rationalCatalan_nontrivial_unimodal (b : ℕ)
    (ha : 1 < Fintype.card ι) (hb : 1 < b) (hc : (Fintype.card ι).Coprime b) :
    Unimodal ((1 + X) * StuckyQ.C (Fintype.card ι) b) := by
  letI := symmetricQuotient_finite (ι := ι) b (by omega : 0 < Fintype.card ι) hc
  let E : ℚ := -centerShift (ι := ι) b
  have hE : 0 ≤ E := by
    have ha' : (1 : ℚ) < Fintype.card ι := by exact_mod_cast ha
    have hb' : (1 : ℚ) < b := by exact_mod_cast hb
    dsimp only [E, centerShift]
    nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr ha')) (le_of_lt (sub_pos.mpr hb'))]
  apply unimodal_of_rational_weight_character (M := SymmetricQuotient (ι := ι) b)
    (symQuotient_sl2 (ι := ι) b ha hb) (StuckyQ.C (Fintype.card ι) b) E hE
  intro i
  have hspace : WeightSpace (M := SymmetricQuotient (ι := ι) b) (symQuotientH (ι := ι) b) ((i : ℚ) - E) =
      (symQuotientEuler (ι := ι) b).eigenspace (i : ℚ) := by
    simp only [WeightSpace, LieModule.toEnd_module_end, LieHom.id_apply]
    have hs : (i : ℚ) - E = (i : ℚ) + centerShift (ι := ι) b := by dsimp only [E]; ring
    rw [hs, symQuotientH, eigenspace_shift]
  rw [hspace]
  exact catalan_euler_character (ι := ι) b (by omega) (by omega) hc i

lemma unimodal_one_add_X : Unimodal (1 + (X : ℚ[X])) := by
  refine ⟨1, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    norm_num [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  · intro i hi
    by_cases hi1 : i = 1
    · subst i
      norm_num [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    · have hi0 : i ≠ 0 := by omega
      have hs0 : i + 1 ≠ 0 := by omega
      have hs1 : i + 1 ≠ 1 := by omega
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, hi0, hi1, Ne.symm hi1, hs0, hs1, Ne.symm hs1]

theorem rationalCatalan_unimodal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    Unimodal ((1 + X) * StuckyQ.C m n) := by
  by_cases hm1 : m = 1
  · subst m
    rw [StuckyQ.C_one_left hn, mul_one]
    exact unimodal_one_add_X
  by_cases hn1 : n = 1
  · subst n
    rw [StuckyQ.C_one_right hm, mul_one]
    exact unimodal_one_add_X
  have ha : 1 < Fintype.card (Fin m) := by simpa using (show 1 < m by omega)
  have hb : 1 < n := by omega
  have hcop : (Fintype.card (Fin m)).Coprime n := by simpa using hc
  simpa only [Fintype.card_fin] using rationalCatalan_nontrivial_unimodal (ι := Fin m) n ha hb hcop


end StuckyFormalization


/-- Independent formalization of Stucky's published proof, Theorem 1.2 at k = 0. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01829.main := by
  change ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
    StuckyFormalization.Unimodal ((1 + Polynomial.X) * StuckyQ.C m n)
  exact StuckyFormalization.rationalCatalan_unimodal

