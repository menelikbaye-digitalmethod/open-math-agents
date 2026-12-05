import OMAReductions.R_Green1_green_1_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-! Every finite set of positive integers has a sum-free subset of size
n/3 plus a quantity tending to infinity. Based on Benjamin Bedert, Large
sum-free subsets of sets of integers via L¹-estimates, arXiv:2502.08624.
Credit: @sturdy4days. The high-dimensional argument uses a dissociated Riesz
product, and the low-dimensional argument uses the residue classes from §§7–8.
-/

section

-- Following B. Bedert, Large sum-free subsets of sets of integers via L1-estimates,
-- arXiv:2502.08624, §§2, 4–8. The two estimates concern finite
-- trigonometric polynomials. Their coefficients are given by the divisor sums
-- of the nonprincipal character modulo three.

section
open Finset
open scoped BigOperators

namespace BedertModel

end BedertModel
end

section
namespace Green1Circle

open Set MeasureTheory

end Green1Circle
end

section
open MeasureTheory
open scoped ENNReal

namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory
open scoped Classical
namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory
namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory Set
namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory
namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory
namespace GreenBedert

end GreenBedert
end

section
open MeasureTheory
open scoped Classical
namespace GreenBedert

end GreenBedert
end

section
namespace Green1Circle
open AddCircle MeasureTheory

end Green1Circle
end

section
namespace Green1Circle
open AddCircle MeasureTheory

end Green1Circle
end

section
open Set MeasureTheory
open scoped Real BigOperators

namespace GreenArcFourierP

lemma coe_mem_arc_iff {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (t : UnitAddCircle) ∈ (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)) ↔ t ∈ Ioo (1 / 3) (2 / 3) := by
  refine ⟨?_, fun h ↦ ⟨t, h, rfl⟩⟩
  rintro ⟨s, ⟨hs, hs'⟩, he⟩
  have hst : s = t := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := (0 : ℝ)) (p := (1 : ℝ)) ⟨by linarith, by linarith⟩
    ⟨ht.1.le, by simpa using ht.2⟩).mp he
  exact hst ▸ (show s ∈ Ioo (1 / 3) (2 / 3) from ⟨hs, hs'⟩)

lemma coeff_eq_arc_integral (n : ℤ) :
    fourierCoeff ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) n = ∫ x in (1/3 : ℝ)..(2/3 : ℝ), fourier (-n) (x : UnitAddCircle) := by
  rw [fourierCoeff_eq_intervalIntegral ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) n 0]
  simp only [zero_add, div_one, one_smul]
  let g : ℝ → ℂ := fun x ↦ fourier (-n) (x : UnitAddCircle)
  let s : Set ℝ := Ioo (1/3) (2/3)
  calc
    _ = ∫ x in (0:ℝ)..1, s.indicator g x := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      by_cases h : x ∈ Ioo (1/3 : ℝ) (2/3)
      · simp only [indicator_of_mem ((coe_mem_arc_iff hx).mpr h), s, indicator_of_mem h, smul_eq_mul, mul_one, g]
      · simp only [indicator_of_notMem (mt (coe_mem_arc_iff hx).mp h), s, indicator_of_notMem h, smul_zero]
    _ = ∫ x in (1/3 : ℝ)..(2/3 : ℝ), g x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo]
      have hsub : s ⊆ Ioc (0 : ℝ) 1 := fun x ⟨hx, hx'⟩ ↦ ⟨by linarith, by linarith⟩
      rw [inter_eq_left.mpr hsub]

lemma coeff_arc (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) n =
      (fourier (-n) ((2/3 : ℝ) : UnitAddCircle) - fourier (-n) ((1/3 : ℝ) : UnitAddCircle)) /
        (-2 * (Real.pi : ℂ) * Complex.I * n) := by
  rw [coeff_eq_arc_integral]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1/3 : ℝ)) (b := (2/3 : ℝ))
    (fun x _ ↦ has_antideriv_at_fourier_neg (T := (1:ℝ)) inferInstance hn x)
    (((fourier (-n) : C(UnitAddCircle,ℂ)).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable ..)
  convert h using 1
  push_cast
  ring

end GreenArcFourierP

open Set MeasureTheory Complex
open scoped Real BigOperators

namespace GreenArcFourierP

lemma sin_third (n : ℤ) :
    Real.sin (2 * Real.pi * n / 3) = (Real.sqrt 3 / 2) * (fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) n := by
  have hn : n = n % 3 + 3 * (n / 3) := by omega
  have decomp : 2 * Real.pi * n / 3 =
      2 * Real.pi * (n % 3 : ℤ) / 3 + (n / 3 : ℤ) * (2 * Real.pi) := by
    conv_lhs => rw [hn]
    push_cast
    ring
  rw [decomp, Real.sin_add_int_mul_two_pi]
  have third : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with h | h | h
  · simp [h]
  · simp [h, third]
  · have e : 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
    norm_num [h, e, Real.sin_two_pi_sub, third]

lemma boundary_diff (n : ℤ) :
    fourier (-n) ((2 / 3 : ℝ) : UnitAddCircle) - fourier (-n) ((1 / 3 : ℝ) : UnitAddCircle) =
      (Real.sqrt 3 : ℂ) * ((fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) n : ℂ) * I := by
  let θ : ℝ := 2 * Real.pi * n / 3
  have s : Real.sin θ = Real.sqrt 3 / 2 * (fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) n := sin_third n
  rw [fourier_coe_apply, fourier_coe_apply]
  have e₁ : 2 * (Real.pi : ℂ) * I * (-n : ℤ) * ((2 / 3 : ℝ) : ℂ) / (1 : ℝ) =
      (θ : ℂ) * I + (-(n : ℂ)) * (2 * Real.pi * I) := by
    dsimp [θ]; push_cast; ring
  have e₂ : 2 * (Real.pi : ℂ) * I * (-n : ℤ) * ((1 / 3 : ℝ) : ℂ) / (1 : ℝ) =
      (-(θ : ℂ)) * I := by dsimp [θ]; push_cast; ring
  rw [e₁, e₂, Complex.exp_add]
  have ep : Complex.exp (-(n : ℂ) * (2 * Real.pi * I)) = 1 := by
    simpa only [Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-n)
  rw [ep, mul_one, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin, s]
  push_cast
  ring

lemma coeff_eq_chi (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) n = -(Real.sqrt 3 : ℂ) * ((fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) n : ℂ) / (2 * Real.pi * n) := by
  rw [coeff_arc n hn, boundary_diff]
  field_simp [Real.pi_ne_zero, hn, Complex.I_ne_zero]

end GreenArcFourierP

open Set MeasureTheory
open scoped Real BigOperators Classical

namespace GreenArcFourierP

lemma centered_coeff (n : ℤ) :
    fourierCoeff (fun x ↦ ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) x - (1 / 3 : ℂ)) n =
      -(Real.sqrt 3 : ℂ) * ((fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) n : ℂ) / (2 * Real.pi * n) := by
  have hm : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)) := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hi : Integrable ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) AddCircle.haarAddCircle := (integrable_const (1:ℂ)).indicator hm
  have hc : fourierCoeff (fun _ : UnitAddCircle ↦ -(1/3 : ℂ)) n =
      (-(1/3 : ℂ)) * (Pi.single (0:ℤ) 1 : ℤ → ℂ) n := by
    have h := fourierCoeff.const_mul (fun x : UnitAddCircle ↦ fourier 0 x) (-(1/3 : ℂ)) n
    change fourierCoeff (fun x : UnitAddCircle ↦ -(1/3 : ℂ) * fourier 0 x) n =
      -(1/3 : ℂ) * fourierCoeff (fourier 0 : C(UnitAddCircle,ℂ)) n at h
    rw [fourierCoeff_fourier] at h
    simpa only [fourier_zero, mul_one] using h
  have hadd := congrFun (fourierCoeff.add hi
    (integrable_const (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (-(1/3 : ℂ)))) n
  change fourierCoeff (fun x ↦ ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) x + -(1/3 : ℂ)) n =
    fourierCoeff ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) n + fourierCoeff (fun _ : UnitAddCircle ↦ -(1/3 : ℂ)) n at hadd
  simp_rw [sub_eq_add_neg]
  rw [hadd, hc]
  by_cases h : n = 0
  · subst n
    rw [coeff_eq_arc_integral]
    simp only [neg_zero, fourier_zero, intervalIntegral.integral_const,
      Pi.single_eq_same, mul_one, Int.cast_zero, mul_zero, div_zero]
    norm_num
  · rw [coeff_eq_chi n h, Pi.single_eq_of_ne h, mul_zero, add_zero]

lemma signal_coeff (B : Finset ℤ) (hB : ∀ b ∈ B, b ≠ 0) (n : ℤ) :
    fourierCoeff (fun x : UnitAddCircle ↦ ((∑ b ∈ B,
      ((if b • x ∈ (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)) then (1:ℝ) else 0) - 1/3) : ℝ) : ℂ)) n =
       ∑ b ∈ B, if b ∣ n then
         -(Real.sqrt 3 : ℂ) * ((fun m : ℤ ↦ (if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 : ℝ)) (n/b) : ℂ) / (2 * Real.pi * ((n/b : ℤ) : ℂ))
       else 0 := by
  have hm : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)) := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hi : Integrable ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) AddCircle.haarAddCircle := (integrable_const (1:ℂ)).indicator hm
  have h := Green1Circle.fourierCoeff_dilates (fun y ↦ ((((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℂ))) y - (1/3 : ℂ))
    (hi.sub (integrable_const _)) B hB n
  simp_rw [centered_coeff] at h
  rw [← h]
  congr 1
  funext y
  push_cast
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b • y ∈ (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 3 : ℝ) (2 / 3))
  · simp only [if_pos hb, Set.indicator_of_mem hb, Complex.ofReal_one]
  · simp only [if_neg hb, Set.indicator_of_notMem hb, Complex.ofReal_zero]

end GreenArcFourierP
end

section
namespace GreenOneFinalP


end GreenOneFinalP
end

section
namespace GreenOneFinalP
open Filter Finset


end GreenOneFinalP

namespace GreenOneFinalP
open Filter Finset



end GreenOneFinalP
end

end

section
/-! Bedert’s high-dimensional estimate for Green’s sum-free set problem.
We combine the Riesz-product estimate for dissociated characters with the finite Möbius sieve and the square-summable Fourier tail. Their logarithmic loss is overcome by the fourth-power threshold on additive dimension (Bedert, arXiv:2502.08624, Sections 4–5). The prime reciprocal estimate is credited separately below. -/

section

/-! Mertens' prime reciprocal estimate. This portion was proved by @senamakel in
Open Math Agents PR 2394 and included in the accepted proof of the positive-density
variant of Erdős 955 (public main c7ffad9b7e5d5341b55813cfb3b6d16b163fcf41). -/
open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith



theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp

/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring

/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

end OMALib.Mertens

namespace BedertSieve
open Finset

/-- The reciprocal weights in the divisor sifting operator form a finite Euler product. -/
theorem primorial_divisor_sum (Q : ℕ) :
    ∑ d ∈ (primorial Q).divisors, (1:ℝ)/d =
    ∏ p ∈ Nat.primesLE Q, (1 + (1:ℝ)/p) := by
  classical
  let S := Nat.primesLE Q
  let D := (primorial Q).divisors
  have primes (T : Finset ℕ) (h : T ⊆ S) :
      (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod (fun q hq => (Nat.mem_primesLE.mp (h hq)).2)
  have code (d : ℕ) (h : d ∈ D) : ∏ p ∈ d.primeFactors, p = d :=
    Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp h).1 (squarefree_primorial Q))
  rw [Finset.prod_one_add]
  refine Finset.sum_bij' (fun d _ => d.primeFactors) (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    apply Finset.mem_powerset.mpr
    rw [← primeFactors_primorial]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (primorial_ne_zero _)
  · intro T hT
    apply Nat.mem_divisors.mpr
    refine ⟨?_,primorial_ne_zero _⟩
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)
  · exact code
  · intro T hT
    exact primes T (Finset.mem_powerset.mp hT)
  · intro d hd
    simp only [one_div,Finset.prod_inv_distrib]
    rw [← Nat.cast_prod,code d hd]

/-- The loss of sifting all primes at most Q is logarithmic. -/
theorem primorial_divisor_bound : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 2 ≤ Q →
    ∑ d ∈ (primorial Q).divisors, (1:ℝ)/d ≤ C*Real.log Q := by
  obtain ⟨b,mer⟩ := OMALib.Mertens.mertens2
  refine ⟨Real.exp b,Real.exp_pos _,?_⟩
  intro Q hQ
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have logpos : 0 < Real.log Q := Real.log_pos (by linarith)
  have h := (abs_le.mp (mer Q hq)).2
  rw [Nat.floor_natCast] at h
  rw [primorial_divisor_sum]
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Q, Real.exp ((1:ℝ)/p) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p _
      simpa only [add_comm] using Real.add_one_le_exp ((1:ℝ)/p)
    _ = Real.exp (∑ p ∈ Nat.primesLE Q, (1:ℝ)/p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (b+Real.log (Real.log Q)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log logpos]

end BedertSieve

end

section

namespace GreenOneTail
open Finset AddCircle MeasureTheory

/-- One-sided tail estimate for a nonnegative sequence bounded by the reciprocal square. -/
theorem natural_tail (Q : ℕ) (pos : 0 < Q) (a : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ a i)
    (low : ∀ i ≤ Q, a i = 0) (cap : ∀ i, Q < i → a i ≤ ((i:ℝ)^2)⁻¹) :
    ∑' i, a i ≤ (Q:ℝ)⁻¹ := by
  classical
  apply Real.tsum_le_of_sum_le nonneg
  intro S
  let N := max Q (S.sup id)
  have sub : S.filter (fun i => Q < i) ⊆ Ioc Q N := by
    intro i hi
    obtain ⟨si,qi⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨qi,(show i ≤ S.sup id from le_sup (f := id) si).trans (le_max_right _ _)⟩
  calc
    _ = ∑ i ∈ S.filter (fun i => Q < i), a i := by
      symm
      apply sum_subset (filter_subset _ S)
      intro i si ni
      exact low _ (le_of_not_gt (fun qi => ni (mem_filter.mpr ⟨si,qi⟩)))
    _ ≤ ∑ i ∈ S.filter (fun i => Q < i), ((i:ℝ)^2)⁻¹ :=
      sum_le_sum (fun i hi => cap _ (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ Ioc Q N, ((i:ℝ)^2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (Q:ℝ)⁻¹ - (N:ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (Nat.ne_of_gt pos) (le_max_left _ _)
    _ ≤ _ := sub_le_self _ (by positivity)

/-- Two-sided Parseval tail on the standard circle with probability Haar measure. -/
theorem fourier_tail (Q : ℕ) (positive : 0 < Q) (h : UnitAddCircle → ℂ)
    (lp : MemLp h 2 haarAddCircle)
    (low : ∀ t : ℤ, t.natAbs ≤ Q → fourierCoeff h t = 0)
    (cap : ∀ t : ℤ, Q < t.natAbs → ‖fourierCoeff h t‖ ≤ 1/(t.natAbs:ℝ)) :
    (∫ x, ‖h x‖ ∂haarAddCircle) ≤ Real.sqrt (2/(Q:ℝ)) := by
  let μ : Measure UnitAddCircle := haarAddCircle
  let a (t : ℤ) := ‖fourierCoeff h t‖^2
  have small (t : ℤ) (ht : t.natAbs ≤ Q) : a t = 0 := by simp [a,low t ht]
  have bounded (t : ℤ) (ht : Q < t.natAbs) : a t ≤ ((t.natAbs:ℝ)^2)⁻¹ := by
    simpa only [a,one_div,inv_pow] using pow_le_pow_left₀ (norm_nonneg _) (cap t ht) 2
  have P := hasSum_sq_fourierCoeff (lp.toLp h)
  have co (t : ℤ) : fourierCoeff (lp.toLp h) t = fourierCoeff h t :=
    congrFun (fourierCoeff_congr_ae lp.coeFn_toLp) t
  have same : (∫ x, ‖lp.toLp h x‖^2 ∂μ) = ∫ x, ‖h x‖^2 ∂μ :=
    integral_congr_ae (lp.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  have parseval : HasSum a (∫ x, ‖h x‖^2 ∂μ) := by
    rw [← same]
    simpa only [a,co] using P
  obtain ⟨plus,minus⟩ := summable_int_iff_summable_nat_and_neg.mp parseval.summable
  have pp := natural_tail Q positive (fun k : ℕ => a k) (fun _ => sq_nonneg _)
      (fun i hh => small _ (by simpa using hh)) (fun i hh => by simpa using bounded (i:ℤ) (by simpa using hh))
  have mm := natural_tail Q positive (fun k : ℕ => a (-k)) (fun _ => sq_nonneg _)
      (fun i hh => small _ (by simpa using hh)) (fun i hh => by simpa using bounded (-(i:ℤ)) (by simpa using hh))
  have v := tsum_nat_add_neg parseval.summable
  rw [small 0 (by simp),add_zero,parseval.tsum_eq,plus.tsum_add minus] at v
  have sq_bound : (∫ x, ‖h x‖^2 ∂μ) ≤ 2/(Q:ℝ) := by rw [←v,div_eq_mul_inv];linarith
  let M := ∫ x, ‖h x‖ ∂μ
  have normI : Integrable (fun x => ‖h x‖) μ := (lp.integrable (by norm_num)).norm
  have normSq : Integrable (fun x => ‖h x‖^2) μ := (memLp_two_iff_integrable_sq_norm lp.aestronglyMeasurable).mp lp
  have variance : 0 ≤ ∫ x, (‖h x‖-M)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  simp only [sub_sq] at variance
  have linear : Integrable (fun x : UnitAddCircle => 2*‖h x‖*M) μ := (normI.const_mul 2).mul_const M
  have diff : Integrable (fun x : UnitAddCircle => ‖h x‖^2 - 2*‖h x‖*M) μ := normSq.sub linear
  rw [integral_add diff (integrable_const (M^2)),
    integral_sub normSq linear, integral_mul_const, integral_const_mul,
    integral_const] at variance
  have simplified : 0 ≤ (∫ x, ‖h x‖^2 ∂μ) - 2*M*M + M^2 := by
    simpa only [μ,MeasureTheory.probReal_univ,one_smul,M] using variance
  have m_sq : M^2 ≤ ∫ x, ‖h x‖^2 ∂μ := by nlinarith
  exact Real.le_sqrt_of_sq_le (m_sq.trans sq_bound)

end GreenOneTail

end

section

namespace Green1Circle
open AddCircle MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Möbius inclusion-exclusion for the common divisors of two nonzero integers. -/
theorem moebius_common_divisors {M n : ℕ} (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if M.Coprime n then 1 else 0 := by
  have gne : M.gcd n ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hM))
  have eq : (M.divisors.filter fun d => d ∣ n) = (M.gcd n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hM, gne, ne_eq,
      not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, eq]
  have inv := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta (M.gcd n)
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at inv
  change _ = if M.gcd n = 1 then 1 else 0
  split_ifs with heq
  · rw [if_pos heq] at inv
    exact_mod_cast inv
  · rw [if_neg heq] at inv
    exact_mod_cast inv


end Green1Circle

end

section

namespace Green1Circle
open AddCircle MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The same sieve simultaneously at all positive, negative and zero indices.
The even Fourier sequence is recorded using the absolute frequency. -/
theorem fourierCoeff_sieve_signed (h : UnitAddCircle → ℂ) (hh : Integrable h haarAddCircle)
    (w : ℕ →* ℂ) (coeff : ∀ k : ℤ, fourierCoeff h k = w k.natAbs)
    {M : ℕ} (hM : M ≠ 0) (k : ℤ) :
    fourierCoeff (fun x : UnitAddCircle => ∑ d ∈ M.divisors,
        ((ArithmeticFunction.moebius d : ℂ) * w d) * h ((d:ℤ) • x)) k =
      if M.Coprime k.natAbs then w k.natAbs else 0 := by
  let a (d : ℕ) := (ArithmeticFunction.moebius d : ℂ) * w d
  let g (d : ℕ) (x : UnitAddCircle) := h ((d:ℤ) • x)
  have nz (d : ℕ) (hd : d ∈ M.divisors) : (d:ℤ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have integ (d : ℕ) (hd : d ∈ M.divisors) : Integrable (g d) haarAddCircle :=
    ((Measure.measurePreserving_zsmul haarAddCircle (nz d hd)).integrable_comp hh.aestronglyMeasurable).mpr hh
  have eq := congrFun (fourierCoeff.sum M.divisors (fun d => a d • g d)
      (fun d hd => (integ d hd).smul (a d))) k
  simp only [Finset.sum_apply, fourierCoeff.const_smul, smul_eq_mul] at eq
  calc
    _ = ∑ d ∈ M.divisors, a d * fourierCoeff (g d) k := by
      convert eq using 2
      ext x
      simp [g,a]
    _ = ∑ d ∈ M.divisors, (if d ∣ k.natAbs then (ArithmeticFunction.moebius d : ℂ) else 0)*(w k.natAbs) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [show fourierCoeff (g d) k = _ from fourierCoeff_dilate h hh (d:ℤ) k (nz d hd)]
      have equiv : ((d:ℤ) ∣ k) ↔ d ∣ k.natAbs := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      by_cases div : (d:ℤ) ∣ k
      · rw [if_pos div, if_pos (equiv.mp div), coeff, Int.natAbs_ediv_of_dvd div, Int.natAbs_natCast]
        dsimp [a]
        rw [mul_assoc, ← map_mul, Nat.mul_div_cancel' (equiv.mp div)]
      · simp [div, not_congr equiv |>.mp div]
    _ = _ := by
      rw [← Finset.sum_mul, moebius_common_divisors hM]
      split_ifs <;> simp

end Green1Circle

end

section

namespace GreenBourgain
open AddCircle MeasureTheory Set
open scoped Classical

def chi (k : ℤ) : ℝ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

lemma chi_mul (a b : ℤ) : chi (a*b) = chi a * chi b := by
  have ar : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  have br : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
  rw [show chi (a*b) = (if (a%3*(b%3))%3=0 then 0 else if (a%3*(b%3))%3=1 then 1 else -1 : ℝ)
    from by simp only [chi, ← Int.mul_emod]]
  rcases ar with h|h|h <;> rcases br with j|j|j <;> norm_num [chi,h,j]

lemma chi_neg (k : ℤ) : chi (-k) = -chi k := by
  simpa only [neg_one_mul, show chi (-1) = -1 from by norm_num [chi]] using chi_mul (-1) k

/-- Normalized Bedert coefficient at a nonnegative index (zero at the origin). -/
noncomputable def weight : ℕ →* ℂ where
  toFun n := (chi (n:ℤ) : ℂ)/(n:ℂ)
  map_one' := by norm_num [chi]
  map_mul' a b := by
    push_cast
    rw [chi_mul, Complex.ofReal_mul, div_mul_div_comm]

def arc : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo (1/3 : ℝ) (2/3)

noncomputable def base (x : UnitAddCircle) : ℂ :=
  (-(2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) *
    (arc.indicator (fun _ => (1 : ℂ)) x - 1/3)

lemma weight_bound (n : ℕ) : ‖weight n‖ ≤ 1/(n:ℝ) := by
  change ‖(chi (n:ℤ) : ℂ)/(n:ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold chi
  split_ifs <;> norm_num

lemma base_coeff (k : ℤ) : fourierCoeff base k = weight k.natAbs := by
  change fourierCoeff (fun x : UnitAddCircle =>
    (-(2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) *
    ((fun y : UnitAddCircle => arc.indicator (fun _ => (1:ℂ)) y - 1/3) x)) k = _
  rw [fourierCoeff.const_mul]
  have coeff := GreenArcFourierP.centered_coeff k
  change fourierCoeff (fun x => arc.indicator (fun _ => (1:ℂ)) x - 1/3) k =
    -(Real.sqrt 3 : ℂ) * (chi k : ℂ) / (2*Real.pi*k) at coeff
  rw [coeff]
  change _ = (chi (k.natAbs:ℤ):ℂ) / (k.natAbs:ℂ)
  have cases := Int.natAbs_eq k
  generalize k.natAbs = m at cases ⊢
  obtain h|h := cases
  · subst k
    push_cast
    field_simp [Real.pi_ne_zero, show (Real.sqrt 3 : ℝ) ≠ 0 by positivity]
  · subst k
    rw [chi_neg]
    push_cast
    field_simp [Real.pi_ne_zero, show (Real.sqrt 3 : ℝ) ≠ 0 by positivity]

lemma base_memLp : MemLp base 2 haarAddCircle := by
  have meas : MeasurableSet arc := Green1Circle.middle_measure.1
  exact (((memLp_const (1:ℂ)).indicator meas).sub (memLp_const (1/3:ℂ))).const_mul _

end GreenBourgain

end

section

namespace GreenBourgain
open AddCircle MeasureTheory

noncomputable def sieve (Q : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ d ∈ (primorial Q).divisors, ((ArithmeticFunction.moebius d : ℂ) * weight d) * base ((d:ℤ) • x)

noncomputable def head (x : UnitAddCircle) : ℂ := fourier 1 x + fourier (-1) x
noncomputable def tail (Q : ℕ) (x : UnitAddCircle) : ℂ := sieve Q x - head x

lemma sieve_coeff (Q : ℕ) (k : ℤ) :
    fourierCoeff (sieve Q) k = if (primorial Q).Coprime k.natAbs then weight k.natAbs else 0 :=
  Green1Circle.fourierCoeff_sieve_signed base (base_memLp.integrable (by norm_num)) weight base_coeff
    (primorial_pos Q).ne' k

lemma sieve_memLp (Q : ℕ) : MemLp (sieve Q) 2 haarAddCircle := by
  apply memLp_finsetSum
  intro d hd
  have nz : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  exact (base_memLp.comp_measurePreserving (Measure.measurePreserving_zsmul haarAddCircle nz)).const_mul _

lemma mode_memLp (k : ℤ) : MemLp (fourier k : C(UnitAddCircle,ℂ)) 2 haarAddCircle :=
  (fourier k).memLp haarAddCircle (𝕜' := ℂ)

lemma head_memLp : MemLp head 2 haarAddCircle := (mode_memLp 1).add (mode_memLp (-1))

lemma tail_memLp (Q : ℕ) : MemLp (tail Q) 2 haarAddCircle := (sieve_memLp Q).sub head_memLp

lemma tail_coeff (Q : ℕ) (k : ℤ) :
    fourierCoeff (tail Q) k =
      (if (primorial Q).Coprime k.natAbs then weight k.natAbs else 0)
        - ((Pi.single (1:ℤ) 1 : ℤ → ℂ) k + (Pi.single (-1:ℤ) 1 : ℤ → ℂ) k) := by
  have add := congrFun (fourierCoeff.add ((mode_memLp 1).integrable (by norm_num))
    ((mode_memLp (-1)).integrable (by norm_num))) k
  change fourierCoeff head k = fourierCoeff (fourier 1 : C(UnitAddCircle,ℂ)) k +
    fourierCoeff (fourier (-1) : C(UnitAddCircle,ℂ)) k at add
  rw [fourierCoeff_fourier, fourierCoeff_fourier] at add
  have neg : fourierCoeff (-head) k = -fourierCoeff head k := by
    change fourierCoeff (fun x => -(head x)) k = _
    simpa using fourierCoeff.const_mul head (-1) k
  have sub := congrFun (fourierCoeff.add ((sieve_memLp Q).integrable (by norm_num))
    (head_memLp.neg.integrable (by norm_num))) k
  change fourierCoeff (fun x => sieve Q x + -(head x)) k = fourierCoeff (sieve Q) k +
    fourierCoeff (-head) k at sub
  change fourierCoeff (fun x => sieve Q x - head x) k = _
  simpa only [sub_eq_add_neg, sieve_coeff, neg, add] using sub

lemma rough_none {Q n : ℕ} (lo : 2 ≤ n) (hi : n ≤ Q) : ¬ (primorial Q).Coprime n := by
  intro cop
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv : n.minFac ∣ primorial Q := hp.dvd_primorial_iff.mpr ((Nat.minFac_le (show 0 < n by omega)).trans hi)
  exact hp.ne_one (Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd dv (Nat.minFac_dvd n)))

lemma tail_low (Q : ℕ) (k : ℤ) (low : k.natAbs ≤ Q) : fourierCoeff (tail Q) k = 0 := by
  rw [tail_coeff]
  by_cases k0 : k = 0
  · subst k
    simp [weight,chi]
  by_cases k1 : k = 1
  · subst k
    simp
  by_cases km1 : k = -1
  · subst k
    simp
  have lo : 2 ≤ k.natAbs := by omega
  rw [if_neg (rough_none lo low)]
  simp [Pi.single_eq_of_ne k1, Pi.single_eq_of_ne km1]

lemma tail_high {Q : ℕ} (pos : 0 < Q) (k : ℤ) (high : Q < k.natAbs) :
    ‖fourierCoeff (tail Q) k‖ ≤ 1/(k.natAbs:ℝ) := by
  rw [tail_coeff, Pi.single_eq_of_ne (by omega : k ≠ 1), Pi.single_eq_of_ne (by omega : k ≠ -1),
    add_zero, sub_zero]
  split_ifs
  · exact weight_bound _
  · simp

end GreenBourgain

end

section

namespace GreenBourgain
open AddCircle MeasureTheory

noncomputable def mass (h : UnitAddCircle → ℂ) : ℝ := ∫ x, ‖h x‖ ∂haarAddCircle

lemma mass_nonnegative (h : UnitAddCircle → ℂ) : 0 ≤ mass h := integral_nonneg (fun _ => norm_nonneg _)

lemma mass_sum {ι : Type*} (B : Finset ι) (f : ι → UnitAddCircle → ℂ)
    (hi : ∀ b ∈ B, Integrable (f b) haarAddCircle) :
    mass (fun x => ∑ b ∈ B, f b x) ≤ ∑ b ∈ B, mass (f b) := by
  unfold mass
  rw [← integral_finsetSum B (fun b hb => (hi b hb).norm)]
  exact integral_mono (integrable_finsetSum B hi).norm
    (integrable_finsetSum B (fun b hb => (hi b hb).norm))
    (fun x => norm_sum_le _ _)

lemma mass_dilate (f : UnitAddCircle → ℂ) (hf : Integrable f haarAddCircle)
    (b : ℤ) (hb : b ≠ 0) : mass (fun x => f (b • x)) = mass f := by
  let μ : Measure UnitAddCircle := haarAddCircle
  have mp : MeasurePreserving (fun x : UnitAddCircle => b • x) μ μ :=
    Measure.measurePreserving_zsmul μ hb
  have meas : AEStronglyMeasurable (fun x => ‖f x‖) μ := hf.norm.aestronglyMeasurable
  exact (integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ meas)).symm.trans
    (by rw [mp.map_eq])

lemma mass_const (f : UnitAddCircle → ℂ) (c : ℂ) : mass (fun x => c * f x) = ‖c‖ * mass f := by
  simp only [mass, norm_mul, integral_const_mul]

lemma weight_moebius_bound (d : ℕ) :
    ‖(ArithmeticFunction.moebius d : ℂ) * weight d‖ ≤ 1/(d:ℝ) := by
  rw [norm_mul, Complex.norm_intCast]
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  exact (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans (by simpa using weight_bound d)

noncomputable def signal (B : Finset ℤ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ b ∈ B, f (b • x)

lemma signal_int (B : Finset ℤ) (nonzero : ∀ b ∈ B, b ≠ 0)
    (f : UnitAddCircle → ℂ) (hi : Integrable f haarAddCircle) : Integrable (signal B f) haarAddCircle :=
  integrable_finsetSum B (fun b hb => ((Measure.measurePreserving_zsmul haarAddCircle
    (nonzero b hb)).integrable_comp hi.aestronglyMeasurable).mpr hi)

lemma mass_signal (B : Finset ℤ) (nonzero : ∀ b ∈ B, b ≠ 0) (f : UnitAddCircle → ℂ)
    (hi : Integrable f haarAddCircle) : mass (signal B f) ≤ B.card * mass f := by
  calc _ ≤ ∑ b ∈ B, mass (fun x => f (b • x)) :=
          mass_sum B _ (fun b hb => ((Measure.measurePreserving_zsmul haarAddCircle
            (nonzero b hb)).integrable_comp hi.aestronglyMeasurable).mpr hi)
       _ = ∑ _ ∈ B, mass f := Finset.sum_congr rfl (fun b hb => mass_dilate f hi b (nonzero b hb))
       _ = _ := by simp

lemma mass_sieve_signal (B : Finset ℤ) (nonzero : ∀ b ∈ B, b ≠ 0) (Q : ℕ) :
    mass (signal B (sieve Q)) ≤
      (∑ d ∈ (primorial Q).divisors, 1/(d:ℝ)) * mass (signal B base) := by
  let ds := (primorial Q).divisors
  let a (d : ℕ) := (ArithmeticFunction.moebius d : ℂ) * weight d
  let S := signal B base
  have sint := signal_int B nonzero base (base_memLp.integrable (by norm_num))
  have nz (d : ℕ) (hd : d ∈ ds) : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have di (d : ℕ) (hd : d ∈ ds) : Integrable (fun x => S ((d:ℤ) • x)) haarAddCircle :=
    ((Measure.measurePreserving_zsmul haarAddCircle (nz d hd)).integrable_comp sint.aestronglyMeasurable).mpr sint
  have swapped : signal B (sieve Q) = fun x => ∑ d ∈ ds, a d * S ((d:ℤ) • x) := by
    funext x
    simp only [signal,sieve,ds,a,S,Finset.mul_sum,smul_smul]
    rw [Finset.sum_comm]
    congr! 5
    ring
  rw [swapped, Finset.sum_mul]
  calc _ ≤ ∑ d ∈ ds, mass (fun x => a d * S ((d:ℤ) • x)) := mass_sum ds _ (fun d hd => (di d hd).const_mul _)
       _ ≤ _ := by
         apply Finset.sum_le_sum
         intro d hd
         rw [mass_const, mass_dilate S sint _ (nz d hd)]
         exact mul_le_mul_of_nonneg_right (weight_moebius_bound _) (mass_nonnegative _)

end GreenBourgain

end

section

namespace GreenBourgain
open AddCircle MeasureTheory

lemma head_signal (B : Finset ℤ) (x : UnitAddCircle) :
    signal B head x = ∑ b ∈ B, (fourier b x + fourier (-b) x) := by
  simp only [signal,head,fourier_apply,smul_smul,one_mul,neg_one_mul]

lemma head_mass_ge_one (B : Finset ℤ) (hb : B.Nonempty) :
    1 ≤ mass (signal B head) := by
  obtain ⟨b, bin⟩ := hb
  let f (j : ℤ) (x : UnitAddCircle) := fourier j x + fourier (-j) x
  have hi (j : ℤ) : Integrable (f j) haarAddCircle :=
    ((mode_memLp j).add (mode_memLp (-j))).integrable (by norm_num)
  have cf (j : ℤ) : fourierCoeff (f j) b =
      (Pi.single j 1 : ℤ → ℂ) b + (Pi.single (-j) 1 : ℤ → ℂ) b := by
    have eq := congrFun (fourierCoeff.add ((mode_memLp j).integrable (by norm_num))
      ((mode_memLp (-j)).integrable (by norm_num))) b
    change fourierCoeff ((fourier j : C(UnitAddCircle,ℂ)) + (fourier (-j) : C(UnitAddCircle,ℂ)) : UnitAddCircle → ℂ) b = _
    simpa only [fourierCoeff_fourier, Pi.add_apply] using eq
  have cfB : fourierCoeff (signal B head) b =
      ∑ j ∈ B, ((if b=j then (1:ℝ) else 0)+(if b= -j then (1:ℝ) else 0) : ℝ) := by
    have eq := congrFun (fourierCoeff.sum B f (fun j _ => hi j)) b
    calc _ = fourierCoeff (∑ j ∈ B, f j) b := by
            congr 1
            funext x
            simp only [head_signal,Finset.sum_apply,f]
         _ = _ := by
            rw [eq]
            simp only [Finset.sum_apply,cf,Pi.single_apply,Complex.ofReal_sum,Complex.ofReal_add,
              apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have lower : (1:ℝ) ≤ ∑ j ∈ B, ((if b=j then (1:ℝ) else 0)+(if b= -j then (1:ℝ) else 0)) :=
    calc 1 ≤ (if b=b then (1:ℝ) else 0)+(if b= -b then (1:ℝ) else 0) := by simp only [if_true]; split_ifs <;> norm_num
         _ ≤ _ := Finset.single_le_sum (f := fun j => (if b=j then (1:ℝ) else 0)+(if b= -j then (1:ℝ) else 0))
           (fun j _ => by split_ifs <;> norm_num) bin
  have exactnorm : (1:ℝ) ≤ ‖fourierCoeff (signal B head) b‖ := by
    rw [cfB, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact lower
  apply exactnorm.trans
  unfold fourierCoeff mass
  simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using
    (norm_integral_le_integral_norm (μ := (haarAddCircle : Measure UnitAddCircle))
      (fun x => fourier (-b) x • signal B head x))

lemma head_mass_le (B : Finset ℤ) (nz : ∀ b ∈ B, b ≠ 0) (Q : ℕ) :
    mass (signal B head) ≤ mass (signal B (sieve Q)) + B.card * mass (tail Q) := by
  have si := signal_int B nz (sieve Q) ((sieve_memLp Q).integrable (by norm_num))
  have ti := signal_int B nz (tail Q) ((tail_memLp Q).integrable (by norm_num))
  have identity (x : UnitAddCircle) : signal B head x = signal B (sieve Q) x - signal B (tail Q) x := by
    simp only [signal,tail,Finset.sum_sub_distrib,sub_sub_cancel]
  calc
    _ ≤ ∫ x, (‖signal B (sieve Q) x‖ + ‖signal B (tail Q) x‖) ∂haarAddCircle :=
      integral_mono (signal_int B nz head (head_memLp.integrable (by norm_num))).norm (si.norm.add ti.norm)
        (fun x => by rw [identity]; exact norm_sub_le ..)
    _ = mass (signal B (sieve Q)) + mass (signal B (tail Q)) := integral_add si.norm ti.norm
    _ ≤ _ := add_le_add_right (mass_signal B nz _ ((tail_memLp Q).integrable (by norm_num))) _

end GreenBourgain

end

section

namespace GreenBourgain
open AddCircle MeasureTheory
open scoped Classical

/-- L¹ comparison between the first harmonics and the full middle-third signal
with a single logarithmic loss. The cutoff 8N² makes the rough tail at most 1/2. -/
theorem lift_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Finset ℤ, 2 ≤ B.card → (∀ b ∈ B, b ≠ 0) →
      mass (signal B head) ≤ C * Real.log B.card * mass (signal B base) := by
  obtain ⟨C,cp,loss⟩ := BedertSieve.primorial_divisor_bound
  refine ⟨10*C, by positivity, ?_⟩
  intro B big nz
  let N : ℕ := B.card
  let Q : ℕ := 8*N^2
  have hn : 2 ≤ N := big
  have hnR : (2:ℝ) ≤ N := by exact_mod_cast hn
  have npos : (0:ℝ) < N := by linarith
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith
  have split := head_mass_le B nz Q
  have sieve := mass_sieve_signal B nz Q
  have tailbd := GreenOneTail.fourier_tail Q (by omega) (tail Q) (tail_memLp Q)
    (tail_low Q) (tail_high (by omega))
  change mass (tail Q) ≤ _ at tailbd
  have sqrtQ : Real.sqrt (2/(Q:ℝ)) = 1/(2*N) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    dsimp [Q]
    push_cast
    field_simp
    ring
  have half : (N:ℝ)*mass (tail Q) ≤ 1/2 := by
    rw [sqrtQ] at tailbd
    calc _ ≤ (N:ℝ)*(1/(2*N)) := mul_le_mul_of_nonneg_left tailbd npos.le
         _ = _ := by field_simp
  have lg : Real.log (Q:ℝ) ≤ 5*Real.log N := by
    change Real.log ((8 * N^2 : ℕ):ℝ) ≤ _
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
       (show (8:ℝ) = 2^3 by norm_num), Real.log_pow]
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) hnR
    norm_num
    linarith
  have bound := (loss Q hQ).trans (mul_le_mul_of_nonneg_left lg cp.le)
  have hnorm := (sieve.trans (mul_le_mul_of_nonneg_right bound (mass_nonnegative _)))
  have nonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  have floor := head_mass_ge_one B nonempty
  change mass (signal B head) ≤ mass (signal B (GreenBourgain.sieve Q)) + (N:ℝ)*mass (tail Q) at split
  change mass (signal B head) ≤ _ * Real.log (N:ℝ) * _ 
  linarith

/-- Normalization of the first harmonic. -/
theorem head_cosine (B : Finset ℤ) :
    mass (signal B head) = 2 * ∫ x : UnitAddCircle, |∑ b ∈ B, (fourier b x).re| ∂haarAddCircle := by
  have eq (x : UnitAddCircle) : signal B head x = ((2 * ∑ b ∈ B, (fourier b x).re : ℝ):ℂ) := by
    rw [head_signal, Finset.mul_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [fourier_neg, Complex.add_conj]
  unfold mass
  simp_rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [integral_const_mul]

/-- Comparison with the unscaled real centered middle-third indicator. -/
theorem base_discrepancy (B : Finset ℤ) :
    mass (signal B base) = (2 * Real.pi / Real.sqrt 3) *
      ∫ x : UnitAddCircle, |∑ b ∈ B, ((if b • x ∈ arc then (1:ℝ) else 0)-1/3)| := by
  classical
  let c : ℝ := -(2 * Real.pi / Real.sqrt 3)
  have eq (x : UnitAddCircle) : signal B base x =
      ((c * ∑ b ∈ B, ((if b • x ∈ arc then (1:ℝ) else 0)-1/3) : ℝ):ℂ) := by
    simp only [signal, base, Complex.ofReal_mul, Complex.ofReal_sum, ← Finset.mul_sum]
    dsimp only [c]
    rw [Complex.ofReal_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    by_cases hx : b • x ∈ arc <;> simp [Set.indicator, hx]
  have svol : (volume : Measure UnitAddCircle) = haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [svol]
  unfold mass
  simp_rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, integral_const_mul]
  rw [show |c|=2*Real.pi/Real.sqrt 3 from by dsimp [c]; rw [abs_neg, abs_of_nonneg (by positivity)]]

/-- Bourgain's logarithmic lifting inequality, Bedert Proposition 4.2. -/
theorem bourgain_lift :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Finset ℤ, 2 ≤ B.card → (∀ b ∈ B, b ≠ 0) →
      (∫ x : UnitAddCircle, |∑ b ∈ B, (fourier b x).re| ∂haarAddCircle) ≤
      C * Real.log B.card * (∫ x : UnitAddCircle, |∑ b ∈ B,
        ((if b • x ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (1/3 : ℝ) (2/3) then (1:ℝ) else 0)-1/3)|) := by
  obtain ⟨C,cp,cmp⟩ := lift_normalized
  refine ⟨C*(Real.pi/Real.sqrt 3), by positivity, ?_⟩
  intro B big nz
  have h := cmp B big nz
  rw [head_cosine,base_discrepancy] at h
  change _ ≤ C * (Real.pi / Real.sqrt 3) * Real.log ↑B.card *
    (∫ x : UnitAddCircle, |∑ b ∈ B, ((if b • x ∈ arc then (1:ℝ) else 0)-1/3)|)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
  convert h using 1 <;> first | rfl | ring

end GreenBourgain

end

section

section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace GreenRudin

/-- The product of circle exponentials is the exponential at the sum of frequencies. -/
theorem prod_fourier (s : Finset ℤ) (f : ℤ → ℤ) (x : UnitAddCircle) :
    (∏ i∈s, fourier (f i) x) = fourier (∑ i∈s, f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,fourier_add]

/-- Every nonempty signed product supported on dissociated frequencies has zero
mean. Complex amplitudes allow arbitrary phases in the Riesz product. -/
theorem mixed_mean (D : Finset ℤ) (diss : AddDissociated (D : Set ℤ)) (ne : D.Nonempty)
    (u v : ℤ → ℂ) :
    (∫ x : UnitAddCircle, ∏ d∈D, (u d*fourier d x + v d*fourier (-d) x)
      ∂AddCircle.haarAddCircle) = 0 := by
  classical
  let f (s : Finset ℤ) := (∑ d∈s,d) - ∑ d∈D\s,d
  let c (s : Finset ℤ) := (∏ d∈s,u d)*(∏ d∈D\s,v d)
  have rep (x : UnitAddCircle) :
      (∏ d∈D, (u d*fourier d x + v d*fourier (-d) x)) =
      ∑ s∈D.powerset, c s * fourier (f s) x := by
    rw [Finset.prod_add]
    refine sum_congr rfl fun s _ => ?_
    simp only [prod_mul_distrib,prod_fourier,Finset.sum_neg_distrib (fun d : ℤ => d),c,f,sub_eq_add_neg,fourier_add]
    ring
  simp_rw [rep]
  rw [integral_finsetSum]
  · refine sum_eq_zero fun s hs => ?_
    have hin := mem_powerset.mp hs
    have nf : f s ≠ 0 := by
      intro h
      have eql : s=D\s := diss (coe_subset.mpr hin) (coe_subset.mpr sdiff_subset)
        (sub_eq_zero.mp h)
      obtain ⟨d,hd⟩ := ne
      by_cases hds : d∈s
      · exact (mem_sdiff.mp (eql ▸ hds)).2 hds
      · exact hds (eql.symm ▸ mem_sdiff.mpr ⟨hd,hds⟩)
    rw [integral_const_mul,integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index nf (by norm_num : 0 < (1:ℝ))),mul_zero]
  · intro s _
    exact (continuous_const.mul (fourier (f s)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Distinct dissociated frequencies give exactly the constant coefficient
after averaging a product of real parts of circle characters. -/
theorem riesz_mean (D : Finset ℤ) (diss : AddDissociated (D : Set ℤ)) (a : ℤ → ℝ) (z : ℤ → ℂ) :
    (∫ x : UnitAddCircle, ∏ d∈D, ((z d * fourier d x).re + a d)
      ∂AddCircle.haarAddCircle) = ∏ d∈D,a d := by
  classical
  have van (s : Finset ℤ) (hs : s⊆D) (ne : s.Nonempty) :
      (∫ x : UnitAddCircle, ∏ d∈s, (z d * fourier d x).re ∂AddCircle.haarAddCircle)=0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero]
    simp only [Complex.ofReal_prod,Complex.re_eq_add_conj,map_mul,←fourier_neg]
    convert mixed_mean s (diss.subset (coe_subset.mpr hs)) ne (fun d => z d/2)
      (fun d => conj (z d)/2) using 1
    apply integral_congr_ae
    filter_upwards with x
    exact prod_congr rfl fun d _ => by ring
  simp_rw [Finset.prod_add]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single ∅]
    · simp
    · intro s hs hn
      rw [integral_mul_const,van s (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hn),zero_mul]
    · simp
  · intro s _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_finsetProd _ fun d _ =>
      Complex.continuous_re.comp (continuous_const.mul (fourier d).continuous)).mul continuous_const

end GreenRudin

end

section

open MeasureTheory Finset

namespace GreenRudin

/-- The chord of the exponential between −r and r majorizes it on their interval. -/
theorem exp_chord (r y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (r*y) ≤ Real.sinh r*y+Real.cosh r := by
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  have h := convexOn_exp.2 (Set.mem_univ r) (Set.mem_univ (-r))
    (show 0≤(1+y)/2 by linarith) (show 0≤(1-y)/2 by linarith)
    (show (1+y)/2+(1-y)/2=1 by ring)
  simp only [smul_eq_mul] at h
  rwa [show (1+y)/2*r+(1-y)/2*(-r)=r*y by ring,
    show (1+y)/2*Real.exp r+(1-y)/2*Real.exp (-r)=Real.sinh r*y+Real.cosh r by
      rw [Real.cosh_eq,Real.sinh_eq]; ring] at h

/-- A dissociated exponential sum is subgaussian in every real projection,
with variance proxy equal to the sum of the squares of its weights. -/
theorem mgf_weighted (D : Finset ℤ) (hD : AddDissociated (D : Set ℤ))
    (w : ℤ → ℝ) (z : ℤ → ℂ) (phase : ∀ d∈D, ‖z d‖ ≤ 1) (r : ℝ) :
    (∫ x : UnitAddCircle, Real.exp (r*∑ d∈D,w d*(z d*fourier d x).re)
      ∂AddCircle.haarAddCircle) ≤ Real.exp ((∑ d∈D,(w d)^2)*r^2/2) := by
  classical
  let c (d : ℤ) := Real.cosh (r*w d)
  let v (d : ℤ) := (Real.sinh (r*w d):ℂ)*z d
  have yn (d : ℤ) (hd : d∈D) (x : UnitAddCircle) : |(z d*fourier d x).re|≤1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,show ‖fourier d x‖=1 from Circle.norm_coe _,mul_one]
    exact phase d hd
  have point (x : UnitAddCircle) : Real.exp (r*∑ d∈D,w d*(z d*fourier d x).re) ≤
      ∏ d∈D,((v d*fourier d x).re+c d) := by
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_le_prod (fun d _ => (Real.exp_pos _).le)
    intro d hd
    simpa only [← mul_assoc r, v, c, mul_assoc (Real.sinh (r*w d):ℂ),Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      exp_chord (r*w d) (z d*fourier d x).re (yn d hd x)
  calc
    _ ≤ (∫ x : UnitAddCircle, ∏ d∈D,((v d*fourier d x).re+c d) ∂AddCircle.haarAddCircle) := by
      apply integral_mono _ _ point
      · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun d _ =>
          continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (fourier d).continuous))))
      · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        exact continuous_finsetProd _ fun d _ =>
          (Complex.continuous_re.comp (continuous_const.mul (fourier d).continuous)).add continuous_const
    _ = ∏ d∈D, c d := riesz_mean D hD c v
    _ ≤ ∏ d∈D, Real.exp ((r*w d)^2/2) := by
      exact Finset.prod_le_prod (fun d _ => (Real.cosh_pos _).le) (fun d _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [←Real.exp_sum]
      congr 1
      rw [←Finset.sum_div,Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem mgf (D : Finset ℤ) (hD : AddDissociated (D : Set ℤ)) (r : ℝ) :
    (∫ x : UnitAddCircle, Real.exp (r*(∑ d∈D,(fourier d x).re)) ∂AddCircle.haarAddCircle) ≤
    Real.exp ((D.card:ℝ)*r^2/2) := by
  simpa [Finset.sum_const] using mgf_weighted D hD (fun _ => 1) (fun _ => 1) (by simp) r

end GreenRudin

end

section

open MeasureTheory
namespace GreenBedert

theorem young_entropy {u B : ℝ} (hu : 0 ≤ u) (bound : u ≤ B) (y : ℝ) :
    u*y ≤ u*Real.log B-u+Real.exp y := by
  rcases eq_or_lt_of_le hu with e | hp
  · simp [←e,(Real.exp_pos _).le]
  have h := Real.add_one_le_exp (y-Real.log u)
  rw [Real.exp_sub,Real.exp_log hp,le_div_iff₀ hp] at h
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hp bound) hu
  linarith

/-- The entropy bound in a compact probability space follows from scalar
Young duality without any differentiability of the density. -/
theorem entropy_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w y : X → ℝ) (B M : ℝ) (iw : Integrable w μ) (iwy : Integrable (fun x => w x*y x) μ)
    (ie : Integrable (fun x => Real.exp (y x)) μ)
    (density : (∫ x, w x ∂μ)=1) (bounds : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (mgf : (∫x, Real.exp (y x) ∂μ)≤ Real.exp M) :
    (∫x, w x*y x ∂μ) ≤ Real.log B + M := by
  have each (x) : w x*y x ≤ (Real.log B+M-1)*w x + Real.exp (-M)*Real.exp (y x) := by
    have h := young_entropy (bounds x).1 (bounds x).2 (y x-M)
    rw [sub_eq_add_neg,Real.exp_add] at h
    linarith
  have main := integral_mono iwy ((iw.const_mul _).add (ie.const_mul _)) each
  change _ ≤ (∫ x, (Real.log B+M-1)*w x + Real.exp (-M)*Real.exp (y x) ∂μ) at main
  rw [integral_add (iw.const_mul _) (ie.const_mul _),integral_const_mul,integral_const_mul,density,mul_one] at main
  have hx := mul_le_mul_of_nonneg_left mgf (Real.exp_pos (-M)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hx
  linarith

/-- A subgaussian dissociated sum with large correlation forces an L¹ norm
lower bound. Here d is the variance proxy and also the correlation lower bound. -/
theorem entropy_correlation (F T : UnitAddCircle → ℝ) (cF : Continuous F) (cT : Continuous T)
    (N d : ℝ) (bnd : ∀ x, |F x| ≤ N)
    (cor : d ≤ ∫ x, F x*T x ∂AddCircle.haarAddCircle)
    (mgf : ∀ r : ℝ, (∫ x, Real.exp (r*T x) ∂AddCircle.haarAddCircle) ≤ Real.exp (d*r^2/2))
    (positive : 0 < ∫ x, |F x| ∂AddCircle.haarAddCircle) :
    let L := ∫ x, |F x| ∂AddCircle.haarAddCircle
    d ≤ 2*L^2*Real.log (2*N/L) := by
  intro L
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let r := L⁻¹
  have lp : 0 < L := positive
  have rp : 0 < r := inv_pos.mpr lp
  have NL : L ≤ N := by
    have hh := integral_mono (μ:=μ) (cF.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const N) bnd
    simpa [Measure.real,μ] using hh
  have np : 0 < N := lp.trans_le NL
  let w (x : UnitAddCircle) := r*|F x|
  let y (x : UnitAddCircle) := r*|T x|
  have cw : Continuous w := continuous_const.mul cF.abs
  have cy : Continuous y := continuous_const.mul cT.abs
  have int (g : UnitAddCircle → ℝ) (hg : Continuous g) : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass : (∫x,w x ∂μ)=1 := by
    change (∫x,r*|F x| ∂μ)=1
    rw [integral_const_mul]; exact inv_mul_cancel₀ lp.ne'
  have bounds (x) : 0 ≤ w x ∧ w x ≤ r*N :=
    ⟨mul_nonneg rp.le (abs_nonneg _),mul_le_mul_of_nonneg_left (bnd x) rp.le⟩
  let t := d*r^2/2
  have both : (∫x, Real.exp (y x) ∂μ) ≤ Real.exp (Real.log 2+t) := by
    have neg (x) : Real.exp (y x) ≤ Real.exp (r*T x)+Real.exp ((-r)*T x) := by
      by_cases h : 0 ≤ T x
      · simp [y, abs_of_nonneg h, (Real.exp_pos _).le]
      · rw [show y x=(-r)*T x by simp [y,abs_of_nonpos (le_of_not_ge h)]]
        linarith [Real.exp_pos (r*T x)]
    have h1 : Integrable (fun x => Real.exp (r*T x)) μ := int _ ((continuous_const.mul cT).rexp : Continuous (fun x => Real.exp (r*T x)))
    have h2 : Integrable (fun x => Real.exp ((-r)*T x)) μ := int _ ((continuous_const.mul cT).rexp : Continuous (fun x => Real.exp ((-r)*T x)))
    have hi := integral_mono (int _ cy.rexp) (h1.add h2) neg
    change _ ≤ (∫x,Real.exp (r*T x)+Real.exp ((-r)*T x) ∂μ) at hi
    rw [integral_add h1 h2] at hi
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    have negmgf := mgf (-r)
    rw [neg_sq] at negmgf
    dsimp only [μ] at hi
    dsimp only [t,μ]; linarith [mgf r]
  have ent := entropy_bound μ w y (r*N) (Real.log 2+t) (int _ cw) (int _ (cw.mul cy)) (int _ cy.rexp) mass bounds both
  have abs_c : d ≤ ∫x, |F x| * |T x| ∂μ := cor.trans (integral_mono (int _ (cF.mul cT)) (int _ (cF.abs.mul cT.abs))
    (fun x => by simpa [abs_mul] using le_abs_self (F x*T x)))
  have eq : (∫ x, w x*y x ∂μ) = r^2*(∫x, |F x| * |T x| ∂μ) := by
    rw [←integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp [w,y]; ring))
  rw [eq] at ent
  have hlog : Real.log (2*N/L) = Real.log 2+Real.log (r*N) := by
    rw [← Real.log_mul (by norm_num) (mul_pos rp np).ne']; congr 1; dsimp [r]; ring
  rw [hlog]
  have r2 : L^2*r^2=1 := by dsimp [r]; field_simp
  have h := (mul_le_mul_of_nonneg_left abs_c (sq_nonneg r)).trans ent
  dsimp only [t] at h
  have last := mul_le_mul_of_nonneg_left h (sq_nonneg L)
  have hhalf : d ≤ L^2*(Real.log 2+Real.log (r*N))+d/2 := by
    calc d = L^2*(r^2*d) := by rw [←mul_assoc,r2,one_mul]
         _ ≤ _ := last
         _ = _ := by linear_combination d/2*r2
  linarith

end GreenBedert

end

section

open MeasureTheory
open scoped ComplexConjugate
namespace GreenBedert

theorem character_real_mean (k : ℤ) :
    (∫x : UnitAddCircle, (fourier k x).re ∂AddCircle.haarAddCircle) = if k=0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hi : Integrable (fourier k : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
      (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (∫x : UnitAddCircle, (fourier k x).re ∂AddCircle.haarAddCircle) =
        (∫x : UnitAddCircle, fourier k x ∂AddCircle.haarAddCircle).re from integral_re hi]
    rw [integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h (by norm_num : 0 < (1:ℝ)))]
    rfl

theorem cos_pair (a d : ℤ) :
    (∫ x : UnitAddCircle, (2*(fourier a x).re)*(fourier d x).re ∂AddCircle.haarAddCircle) =
      (if a=d then (1:ℝ) else 0)+(if a = -d then 1 else 0) := by
  have int (n : ℤ) : Integrable (fun x : UnitAddCircle => (fourier n x).re) AddCircle.haarAddCircle :=
    (Complex.continuous_re.comp (fourier n).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have formula (x : UnitAddCircle) : 2*(fourier a x).re*(fourier d x).re =
      (fourier (a-d) x).re+(fourier (a+d) x).re := by
    rw [sub_eq_add_neg,fourier_add,fourier_add,fourier_neg]
    simp [Complex.mul_re]; ring
  simp_rw [formula]
  rw [integral_add (int _) (int _),character_real_mean,character_real_mean]
  simp only [sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem dissociated_cosine_L1 (A D : Finset ℤ) (sub : D ⊆ A)
    (diss : AddDissociated (D : Set ℤ)) :
    (D.card:ℝ) ≤ 8*(∫x : UnitAddCircle, |∑ a∈A,(fourier a x).re| ∂AddCircle.haarAddCircle)^2 *
      Real.log (4*(A.card:ℝ)) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let f (x : UnitAddCircle) := ∑ a∈A,(fourier a x).re
  let F (x : UnitAddCircle) := ∑ a∈A,2*(fourier a x).re
  let T (x : UnitAddCircle) := ∑ d∈D,(fourier d x).re
  have cont (a : ℤ) : Continuous (fun x : UnitAddCircle => (fourier a x).re) :=
    Complex.continuous_re.comp (fourier a).continuous
  have cf : Continuous F := continuous_finsetSum _ (fun a _ => continuous_const.mul (cont a))
  have ct : Continuous T := continuous_finsetSum _ (fun d _ => cont d)
  have int (g : UnitAddCircle → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pair (a d : ℤ) : Integrable (fun x : UnitAddCircle => (2*(fourier a x).re)*(fourier d x).re) μ := int _ ((continuous_const.mul (cont a)).mul (cont d) :
    Continuous (fun x : UnitAddCircle => (2*(fourier a x).re)*(fourier d x).re))
  have cor : (D.card:ℝ) ≤ ∫x,F x*T x ∂μ := by
    have split (x) : F x*T x = ∑ d∈D, ∑ a∈A, (2*(fourier a x).re)*(fourier d x).re := by
      simp [F,T,Finset.mul_sum,Finset.sum_mul]
    simp_rw [split]
    rw [integral_finsetSum D (fun d _ => integrable_finsetSum A (fun a _ => pair a d))]
    simp_rw [integral_finsetSum A (fun a _ => pair a _)]
    change _ ≤ ∑ d∈D, ∑ a∈A, ∫x : UnitAddCircle,(2*(fourier a x).re)*(fourier d x).re ∂AddCircle.haarAddCircle
    simp_rw [cos_pair, Finset.sum_add_distrib]
    calc (D.card:ℝ) = ∑ _d∈D,(1:ℝ) := by simp
         _ ≤ _ := by
           rw [←Finset.sum_add_distrib]
           apply Finset.sum_le_sum
           intro d hd
           have hs : (∑ a∈A, if a=d then (1:ℝ) else 0) = 1 := by simp [sub hd]
           rw [hs]
           exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))
  have point (a : ℤ) (x : UnitAddCircle) : |(fourier a x).re| ≤ 1 := by
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [fourier_apply,Circle.norm_coe])
  have bound (S : Finset ℤ) (x : UnitAddCircle) : |∑ a∈S, (fourier a x).re| ≤ S.card := by
    calc _ ≤ ∑ a∈S, |(fourier a x).re| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _a∈S,(1:ℝ) := Finset.sum_le_sum (fun a _ => point a x)
         _ = _ := by simp
  have double (x) : F x = 2*f x := (Finset.mul_sum ..).symm
  have bdF (x) : |F x| ≤ 2*(A.card:ℝ) := by
    rw [double,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (bound A x) (by norm_num)
  let L := ∫ x, |F x| ∂μ
  by_cases dne : D.Nonempty
  · have dpos : 0<(D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr dne
    have hlow : (D.card:ℝ) ≤ D.card*L := by
      rw [show (D.card:ℝ)*L=∫x, (D.card:ℝ)*|F x| ∂μ by rw [integral_const_mul]]
      exact cor.trans (integral_mono (int _ (cf.mul ct)) (int _ (continuous_const.mul cf.abs)) (fun x => by
        calc F x*T x ≤ |F x*T x| := le_abs_self _
             _ = |T x| * |F x| := by rw [abs_mul,mul_comm]
             _ ≤ _ := mul_le_mul_of_nonneg_right (bound D x) (abs_nonneg _)))
    have oneL : 1 ≤ L := (le_of_mul_le_mul_left (by simpa using hlow : (D.card:ℝ)*1 ≤ D.card*L) dpos)
    have ent := entropy_correlation F T cf ct (2*A.card) D.card bdF cor (GreenRudin.mgf D diss) (zero_lt_one.trans_le oneL)
    change (D.card:ℝ) ≤ 2*L^2*Real.log _ at ent
    have apos : 0<(A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (dne.mono sub)
    have hlog : Real.log (2*(2*(A.card:ℝ))/L) ≤ Real.log (4*(A.card:ℝ)) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (zero_lt_one.trans_le oneL)]
      nlinarith [mul_nonneg apos.le (sub_nonneg.mpr oneL)]
    have dL : L = 2*∫x, |f x| ∂μ := by
      dsimp only [L]
      simp_rw [double,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      rw [integral_const_mul]
    calc _ ≤ 2*L^2*Real.log (4*(A.card:ℝ)) := ent.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
         _ = _ := by rw [dL]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp dne]; simp only [Finset.card_empty,Nat.cast_zero]
    by_cases ha : A.Nonempty
    · have ap : (1:ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ha
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

end GreenBedert

end

section

open MeasureTheory Filter Set
open scoped Real BigOperators Classical

namespace GreenBedert

/-- A dimension threshold of log⁴ dominates the log³ loss in the squared
discrepancy estimate for every fixed surplus. -/
theorem eventual_high_conversion (C : ℝ) (pC : 0 < C) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (L U : ℝ), 0 ≤ U →
      ⌈(Real.log (n:ℝ))^4⌉₊ < d →
      (d:ℝ) ≤ 8*U^2*Real.log (4*(n:ℝ)) →
      U ≤ C*Real.log (n:ℝ)*(1+L) → 2*(j:ℝ) < L := by
  have toInf : Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [toInf.eventually_ge_atTop (16*C^2*(1+2*(j:ℝ))^2),
    toInf.eventually_ge_atTop (Real.log 4),eventually_ge_atTop (2:ℕ)] with n large logn n2
  intro d L U nonneg thresh ent upper
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t := Real.log (n:ℝ)
  have tp : 0 < t := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have cut : t^4 < (d:ℝ) := (Nat.le_ceil (t^4)).trans_lt (by exact_mod_cast thresh)
  by_contra! fail
  have up : U ≤ C*t*(1+2*(j:ℝ)) := upper.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_pos pC tp).le)
  have ln : Real.log (4*(n:ℝ)) ≤ 2*t := by
    rw [Real.log_mul (by norm_num) np.ne']; dsimp [t]; linarith
  have contra : (d:ℝ) ≤ t^4 := calc
    _ ≤ 8*U^2*Real.log (4*(n:ℝ)) := ent
    _ ≤ 8*U^2*(2*t) := mul_le_mul_of_nonneg_left ln (by positivity)
    _ ≤ 8*(C*t*(1+2*(j:ℝ)))^2*(2*t) := by gcongr
    _ = (16*C^2*(1+2*(j:ℝ))^2)*t^3 := by ring
    _ ≤ t*t^3 := mul_le_mul_of_nonneg_right large (by positivity)
    _ = t^4 := by ring
  exact cut.not_ge contra

/-- The high-dimensional child follows from the logarithmic cost of extracting
the first cosine block of the middle-third indicator. -/
theorem high_child_of_cosine_bound
    (comparison : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℤ, 0∉B → B.card=n → (∀ b∈B,-b∉B) →
      let I := ((↑) : ℝ → UnitAddCircle) '' Ioo (1/3:ℝ) (2/3)
      (∫ x : UnitAddCircle, |∑ b∈B, (fourier b x).re| ∂AddCircle.haarAddCircle) ≤ C*Real.log (n:ℝ) *
        (1 + ∫x : UnitAddCircle, |∑ b∈B, ((if b•x∈I then (1:ℝ) else 0)-1/3)|)) :
    OMA.R_Green1_green_1_R1.H1 := by
  obtain ⟨C,pC,bound⟩ := comparison
  intro j
  filter_upwards [bound,eventual_high_conversion C pC j] with n up grow
  intro B nz card antisign k
  rintro ⟨D,sub,diss,lower⟩
  let I := ((↑) : ℝ → UnitAddCircle) '' Ioo (1/3:ℝ) (2/3)
  let F := fun x : UnitAddCircle => ∑ b∈B, ((if b•x∈I then (1:ℝ) else 0)-1/3)
  let U := ∫x : UnitAddCircle, |∑ b∈B, (fourier b x).re| ∂AddCircle.haarAddCircle
  have bne : ∀ b∈B, b≠0 := fun b hb eq => nz (eq ▸ hb)
  have hi : Integrable F := by
    apply integrable_finsetSum B
    intro b hb
    have set := Green1Circle.middle_measure.1.preimage (Green1Circle.dilation_preserves b (bne b hb)).measurable
    exact ((integrable_const (1:ℝ)).indicator set).sub (integrable_const _)
  have ent := dissociated_cosine_L1 B D sub diss
  rw [card] at ent
  have large := grow D.card (∫x,|F x|) U (integral_nonneg (fun _ => abs_nonneg _)) lower ent (up B nz card antisign)
  obtain ⟨K,c,bnd,size⟩ := finite_certificate F hi (2*j) large
  refine ⟨K,c,bnd,?_⟩
  dsimp only [F,I] at size
  simp_rw [GreenArcFourierP.signal_coeff B bne] at size
  exact size
end GreenBedert

end

end

/-- Bedert's high-dimensional branch. The Riesz-product entropy estimate and
Bourgain's cosine comparison force arbitrarily large arc discrepancy. -/
theorem GreenHigh.high_child : OMA.R_Green1_green_1_R1.H1 := by
  classical
  apply GreenBedert.high_child_of_cosine_bound
  obtain ⟨C,hC,h⟩ := GreenBourgain.bourgain_lift
  refine ⟨C,hC,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with n large
  intro B nz card _ I
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have bound := h B (by simpa only [card] using large) (fun b hb he => nz (he ▸ hb))
  rw [card] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hC.le hlog))
end

section
section
section

open Finset MeasureTheory
namespace BedertTest




end BedertTest

end

section

open Finset MeasureTheory
namespace BedertTest




end BedertTest

end

section

open Finset MeasureTheory
namespace BedertTest


end BedertTest

end

section

open Finset MeasureTheory AddCircle
namespace BedertTest





end BedertTest

end

section

open Finset MeasureTheory AddCircle
namespace BedertTest



end BedertTest

end

section

open AddCircle Finset MeasureTheory
namespace BedertTest



end BedertTest

end

section

open MeasureTheory Finset AddCircle
namespace BedertTest


end BedertTest

end

section
open Complex
namespace BedertTest


end BedertTest
end

section
open MeasureTheory Finset Polynomial AddCircle
namespace BedertTest



end BedertTest
end

section
open Finset MeasureTheory AddCircle Polynomial
namespace BedertTest


end BedertTest
end

section
open Finset MeasureTheory
namespace BedertTest




end BedertTest
end

section
open MeasureTheory Finset Polynomial AddCircle
namespace BedertTest



end BedertTest
end

section
open Finset MeasureTheory AddCircle
namespace BedertTest


end BedertTest
end

section
open Finset MeasureTheory
namespace BedertTest



end BedertTest
end

section
namespace GreenPackets



end GreenPackets
end

section
open MeasureTheory Finset AddCircle Polynomial
namespace BedertTest


end BedertTest
end

section
open MeasureTheory Finset AddCircle
namespace BedertTest


end BedertTest
end
end

section
section

end

section

namespace BedertSieve
open Finset Real




end BedertSieve
end

section

namespace BedertSieve
open Finset MeasureTheory AddCircle GreenBourgain
open scoped Classical




end BedertSieve
end

section

namespace BedertSieve
open Finset MeasureTheory AddCircle GreenBourgain
open scoped Classical


end BedertSieve
end

section

namespace GreenOneProjection
open AddCircle MeasureTheory Finset



end GreenOneProjection
end

section

namespace GreenOneProjection
open AddCircle MeasureTheory Finset

end GreenOneProjection
end

section

namespace GreenOneProjection
open MeasureTheory AddCircle ContinuousLinearMap
open scoped Convolution


end GreenOneProjection
end
end

section
namespace GreenOneProjection
open AddCircle MeasureTheory Finset ContinuousLinearMap
open scoped Convolution

end GreenOneProjection
end

section
namespace BedertSelection



end BedertSelection

namespace BedertSelection



end BedertSelection

namespace BedertSelection


end BedertSelection

namespace BedertSelection



end BedertSelection

namespace BedertSelection


end BedertSelection

namespace BedertSelection


end BedertSelection

open Finset

namespace BedertSelection



end BedertSelection

open Finset

namespace BedertSelection


end BedertSelection

open Finset

namespace BedertSelection


end BedertSelection

open Filter Finset Real

namespace BedertSelection


end BedertSelection

open Filter Finset Real

namespace BedertSelection


end BedertSelection

open Filter Finset Real

namespace BedertSelection


end BedertSelection
end

section
namespace BedertSelection


end BedertSelection

open Filter Finset Real

namespace BedertSelection


end BedertSelection
end

section
open Filter Real
namespace GreenLow


end GreenLow
end

section
open Filter Real
namespace GreenLow


end GreenLow
end

section
open Filter MeasureTheory Finset Set
open scoped Classical
namespace GreenLow


end GreenLow
end

section
open MeasureTheory Finset AddCircle
open scoped Classical
namespace GreenLow



end GreenLow
end

section
open Finset MeasureTheory AddCircle
open scoped Classical
namespace GreenLow




end GreenLow
end

section
open Finset MeasureTheory AddCircle
namespace GreenLow


end GreenLow
end

section
open Finset MeasureTheory AddCircle
open scoped Classical
namespace GreenLow






end GreenLow
end

section
open Finset MeasureTheory AddCircle
open scoped Classical
namespace GreenLow



end GreenLow
end

section
open Finset MeasureTheory AddCircle Filter Set
open scoped Classical
namespace GreenLow


end GreenLow
end

section
open Finset

namespace BedertSelection





end BedertSelection

open Finset

namespace BedertSelection


end BedertSelection

namespace BedertSelection
open Finset
open scoped Classical



end BedertSelection

namespace BedertSelection
open Finset
open scoped Classical


end BedertSelection

namespace BedertSelection
open Finset
open scoped Classical


end BedertSelection
end

section
namespace BedertSelection
open Finset
open scoped Classical


end BedertSelection
end

section
open Finset

namespace GreenLayers



end GreenLayers

open Finset
open scoped Classical

namespace GreenLayers



end GreenLayers

open Finset AddCircle
open scoped Classical

namespace GreenLayers



end GreenLayers

open MeasureTheory Finset AddCircle

namespace GreenLayers



end GreenLayers

open Finset
open scoped Classical

namespace GreenLayers


end GreenLayers

open Filter
namespace GreenLayers



end GreenLayers
end

section
open Finset
namespace GreenRough




end GreenRough
end

section
open Finset
open scoped Classical
namespace GreenDistribution


end GreenDistribution
end

section
open Finset
open scoped Classical
namespace GreenDistribution


end GreenDistribution
end

section
open Finset
open scoped Classical
namespace GreenDistribution



end GreenDistribution
end

section
open Finset
open scoped Classical
namespace GreenDistribution


end GreenDistribution
end

section
open Finset GreenLow
open scoped Classical
namespace GreenDistribution







end GreenDistribution
end

section
open Finset GreenLow
open scoped Classical
namespace GreenDistribution



end GreenDistribution
end

section
open Finset GreenLow
open scoped Classical
namespace GreenDistribution




end GreenDistribution
end

section
open Finset GreenLow
open scoped Classical
namespace GreenDistribution



end GreenDistribution
end

section
open Finset GreenLow Filter
open scoped Classical
namespace GreenDistribution


end GreenDistribution
end

end

theorem OMA.solution : OMA.R_Green1_green_1_R1.H1 := GreenHigh.high_child
