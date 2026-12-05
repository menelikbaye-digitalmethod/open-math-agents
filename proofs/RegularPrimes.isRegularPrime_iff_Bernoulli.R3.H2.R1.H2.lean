import OMAReductions.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1
import Mathlib
/-!
# Kummer criterion for regular primes
Relative class-number foundation: Hanan Beer (@hananzlt), PR #6699.
This file also proves the real cyclotomic unit index and independence modulo p.
The reflection reduction is adapted from PR #7356, and both parts are included below.
The mathematical formalization is reused from Riccardo Brasca (@riccardobrasca)
and the KummerCriterion contributors, and from the flt-regular contributors.
Contributors to the reused source history include Ruben Van de Velde,
Chris Birkbeck, Andrew Yang, and Kim Morrison. Original work is retained
under the Apache License, Version 2.0.
KummerCriterion source: https://github.com/riccardobrasca/KummerCriterion/tree/470de714f3de5a1ec8c0f6209502c1c5272c2c43
flt-regular source: https://github.com/leanprover-community/flt-regular/tree/bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b
Relative class-number reduction: @Tchikrazi.
Reuses the infrastructure of Hanan Beer (@hananzlt), PR6541.
The degree-one boundary is informed by @chris01-dev, R2.H1 (PR2526).
-/
-- Source: KummerCriterion.TotallyRealSubfield.ZetaPrime
section Module2
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
noncomputable def qt:Ideal (𝓞 K) :=
  Ideal.span {((zeta_spec p ℚ K).toInteger-1:𝓞 K)}
instance zetaPrime_isPrime: (qt p K).IsPrime:=
  (Ideal.span_singleton_prime
    (zeta_spec p ℚ K).zeta_sub_one_prime'.ne_zero).mpr
    (zeta_spec p ℚ K).zeta_sub_one_prime'
end CyclotomicSetup
end KummerCriterion
end
end Module2
-- Source: FltRegular.NumberTheory.Cyclotomic.UnitLemmas
-- Source: KummerCriterion.TotallyRealSubfield.Conjugation
-- Source: KummerCriterion.TotallyRealSubfield.FixedAssociate
-- Source: KummerCriterion.TotallyRealSubfield.ClassGroup
section Module6
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
include hp_odd in
theorem r0:IsCMField K :=
  Rat.isCMField (S:= {p}) _ ⟨p,by grind [hp.1.two_le]⟩
noncomputable def h :ℕ:=Fintype.card (ClassGroup (𝓞 K))
end CyclotomicSetup
end KummerCriterion
end
noncomputable section
open NumberField NumberField.IsCMField Algebra IsCyclotomicExtension
open scoped NumberField nonZeroDivisors
namespace KummerCriterion
section CyclotomicSetup
variable (p:ℕ) [hp:Fact p.Prime] (hp_odd:p ≠ 2)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
end CyclotomicSetup
end KummerCriterion
end
end Module6
-- Source: KummerCriterion.KummerCongruence.Characters
section Module7
noncomputable section
open Perfection PadicInt IsLocalRing
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
noncomputable def rc:ℤ_[p] ⧸ maximalIdeal ℤ_[p] ≃+*ZMod p :=
  PadicInt.residueField
instance maximalIdealQuotient_charP:CharP (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) p :=
  charP_of_injective_ringHom (f:= (rc p).symm.toRingHom)
    (rc p).symm.injective p
instance maximalIdealQuotient_finite:Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
  Finite.of_equiv _ (rc p).symm.toEquiv
noncomputable def r4:ZMod p →*₀ ℤ_[p] :=
  (Perfection.teichmuller₀ p (maximalIdeal ℤ_[p])).comp <|
    (PerfectionMap.id p (ℤ_[p] ⧸ maximalIdeal ℤ_[p])).equiv.toRingHom.toMonoidWithZeroHom.comp
      (rc p).symm.toRingHom.toMonoidWithZeroHom
variable {p}
@[simp]
lemma teichmuller_zero:r4 p 0=0:=map_zero _

@[simp]
lemma zi (a:ZMod p) : PadicInt.toZMod (r4 p a) = a:=by
  change PadicInt.toZMod
    (Perfection.teichmuller₀ p (maximalIdeal ℤ_[p])
      ((PerfectionMap.id p (ℤ_[p] ⧸ maximalIdeal ℤ_[p])).equiv
        ((rc p).symm a))) = a
  rw [PadicInt.toZMod_eq_residueField_comp_residue,RingHom.comp_apply]
  change PadicInt.residueField (Ideal.Quotient.mk _ _) = a
  rw [Perfection.mk_teichmuller₀,PerfectionMap.comp_equiv]
  exact (rc p).apply_symm_apply a
noncomputable def rp (p:ℕ) [Fact p.Prime] : DirichletCharacter ℤ_[p] p where
  toFun:=r4 p
  map_one':=map_one _
  map_mul':=map_mul _
  map_nonunit':=fun a ha=> by
    rw [show a =0 from by_contra fun hne=> ha (isUnit_iff_ne_zero.mpr hne),teichmuller_zero]
@[simp]
lemma rI (a:ZMod p) : rp p a=r4 p a:=rfl
end KummerCriterion
end
end Module7
-- Source: KummerCriterion.KummerCongruence.BernoulliGeneralized
section Module8
noncomputable section
open Polynomial
namespace KummerCriterion
variable {N:ℕ} {R:Type*} [CommRing R] [Algebra ℚ R]
variable (p:ℕ) [Fact p.Prime]
theorem u1 {p:ℕ} [hp:Fact p.Prime]
    (hp_odd:p ≠ 2) (k:ℕ) (hk:k < p-1) :
    ∃ z :ℤ_[p],(bernoulli k :ℚ_[p]) = (z:ℚ_[p]) :=by
  have hp:p.Prime:=hp.out
  have hp_gt:2 < p:=lt_of_le_of_ne hp.two_le (Ne.symm hp_odd)
  revert hk
  induction k using Nat.strong_induction_on with
  | _ k ih=>
  intro hk
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨1,by simp [_root_.bernoulli_zero]⟩
  have hkp1_lt:k+1 < p:=by omega
  have h_sum:=_root_.sum_bernoulli (k+1)
  rw [if_neg (by omega:k+1 ≠ 1),Finset.sum_range_succ] at h_sum
  have h_choose_k: (Nat.choose (k+1) k :ℚ) = (k+1:ℚ) :=by
    rw [Nat.choose_succ_self_right];push_cast;rfl
  rw [h_choose_k] at h_sum
  have h_bern_rat: ((k+1:ℕ) : ℚ) * _root_.bernoulli k =
      -∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℚ) * _root_.bernoulli j :=by
    push_cast;linarith [h_sum]
  have hj_wit: ∀ j,j < k-> ∃ z:ℤ_[p],(bernoulli j :ℚ_[p]) = (z:ℚ_[p]) :=
    fun j hj=> ih j hj (Nat.lt_of_lt_of_le hj (Nat.le_of_lt hk))
  let z_of:ℕ-> ℤ_[p] :=fun j =>
    if h :j < k then (hj_wit j h).choose else 0
  have hz_of: ∀ j,j < k-> (bernoulli j :ℚ_[p]) = ((z_of j :ℤ_[p]) : ℚ_[p]) :=by
    intro j hj;simp only [z_of,dif_pos hj];exact (hj_wit j hj).choose_spec
  let S :ℤ_[p] := ∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℤ_[p]) * z_of j
  have hS_coe: (S:ℚ_[p]) =
      ∑ j ∈ Finset.range k,(Nat.choose (k+1) j :ℚ_[p]) * (bernoulli j :ℚ_[p]) :=by
    simp only [S,PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun j hj=> ?_
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,hz_of j (Finset.mem_range.mp hj)]
  have h_kp1_unit:IsUnit ((k+1:ℕ) : ℤ_[p]) :=by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp1_lt)
  refine ⟨-(h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val*S,?_⟩
  have h_bern_Qp: ((k+1:ℕ) : ℚ_[p]) * ((_root_.bernoulli k :ℚ) : ℚ_[p]) =
      -∑ j ∈ Finset.range k,
        (Nat.choose (k+1) j :ℚ_[p]) * ((_root_.bernoulli j :ℚ) : ℚ_[p]) :=by
    have h_cast:=congrArg (fun q :ℚ=> (q:ℚ_[p])) h_bern_rat
    push_cast at h_cast ⊢
    exact h_cast
  rw [← hS_coe] at h_bern_Qp
  have h_coe_unit: ((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) = ((k+1:ℕ) : ℚ_[p]) :=rfl
  have h_unit_mul_inv: ((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) *
      ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) = 1:=by
    rw [← PadicInt.coe_mul,← Units.val_mul,mul_inv_cancel];rfl
  calc (bernoulli k :ℚ_[p])
      = (1:ℚ_[p]) * (bernoulli k :ℚ_[p]) :=by ring
    _= (((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) *
          ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p])) * (bernoulli k :ℚ_[p]) :=by
        rw [h_unit_mul_inv]
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) *
          (((h_kp1_unit.unit:ℤ_[p]) : ℚ_[p]) * (bernoulli k :ℚ_[p])) :=by ring
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) *
          (((k+1:ℕ) : ℚ_[p]) * (bernoulli k :ℚ_[p])) :=by rw [h_coe_unit]
    _= ((h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val:ℚ_[p]) * (- (S:ℚ_[p])) :=by
        rw [h_bern_Qp]
    _= ((-(h_kp1_unit.unit⁻¹: (ℤ_[p])ˣ).val*S:ℤ_[p]) : ℚ_[p]) :=by
        rw [PadicInt.coe_mul,PadicInt.coe_neg];ring
end KummerCriterion
end
end Module8
-- Source: KummerCriterion.GaussSum.Basic
-- Source: KummerCriterion.GaussSum.SignInvariant.Trace
-- Source: KummerCriterion.GaussSum.SignInvariant.Operator
-- Source: KummerCriterion.GaussSum.SignInvariant.BlockDeterminant
section Module12
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]

@[simp] theorem dirichletCharacter_apply_zero (χ:DirichletCharacter ℂ p) :
    χ (0:ZMod p) = 0:=
  MulChar.map_zero χ

end SignInvariant
end KummerCriterion
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]

end SignInvariant
end KummerCriterion
end
end
end Module12
-- Source: KummerCriterion.ZetaFactorisation.Basic
-- Source: KummerCriterion.HMinus.ClassNumberFormula
-- Source: KummerCriterion.HMinus.LValueReduction.Factors
-- Source: KummerCriterion.LValueAtOne.ComplexBounds
-- Source: KummerCriterion.LValueAtOne.DirichletBounds
-- Source: KummerCriterion.LValueAtOne.Sine
-- Source: KummerCriterion.LValueAtOne.Odd
-- Source: KummerCriterion.GaussSum.SignInvariant.Vandermonde
-- Source: KummerCriterion.GaussSum.SignInvariant.VandermondeScalar
-- Source: KummerCriterion.GaussSum.SignInvariant.VandermondeEndpoint
-- Source: KummerCriterion.GaussSum.SignInvariant.BranchChoice
section Module23
noncomputable section
namespace KummerCriterion
section SignInvariant
open scoped BigOperators ComplexConjugate
variable (p:ℕ) [hp:Fact p.Prime]
local instance (α:Sort*) : DecidableEq α :=Classical.decEq α

end SignInvariant
end KummerCriterion
end
end Module23
-- Source: KummerCriterion.HMinus.KplusLocalCharacters
section Module24
noncomputable section
open NumberField
open scoped BigOperators Pointwise
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
local instance (α:Sort*) : DecidableEq α :=Classical.decEq α
end KummerCriterion
end
end Module24
-- Source: KummerCriterion.HMinus.KplusPrimeArithmetic
section Module25
noncomputable section
open NumberField
open NumberField.IsCMField
open scoped BigOperators Pointwise
namespace KummerCriterion
variable (p:ℕ) [hp:Fact p.Prime]
variable {K:Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable [IsCMField K]
noncomputable def rP (hp_odd:p ≠ 2) : Gal(K/ℚ) :=by
  letI:IsCMField K :=r0 (p:=p) (K:=K) hp_odd
  exact
    { (complexConj K).toRingEquiv with
      commutes':=fun q => by
        exact map_ratCast ((complexConj K).toRingEquiv.toRingHom) q }
@[simp] private lemma complexConjRat_apply (hp_odd:p ≠ 2) (x:K) :
    rP (p:=p) (K:=K) hp_odd x =complexConj K x:=by
  rfl
end KummerCriterion
end
end Module25


/- The coefficient-count argument follows Mathlib's DedekindZeta.lean by Xavier Roblot (Apache 2.0). -/
noncomputable section
open Filter Ideal NumberField Topology Asymptotics
open scoped nonZeroDivisors

namespace OMA.KummerEuler
variable (K : Type*) [Field K] [NumberField K]

end OMA.KummerEuler


noncomputable section
open Filter NumberField IsDedekindDomain Topology
namespace OMA.KummerEuler
variable {K : Type*} [Field K] [NumberField K]
end OMA.KummerEuler

/- Adapted from KummerCriterion (Riccardo Brasca) and Tau Ceti contributors, Apache 2.0. -/
noncomputable section
open IsDedekindDomain NumberField
open scoped Topology nonZeroDivisors
namespace OMA.KummerEuler
variable {K : Type*} [Field K] [NumberField K]
noncomputable def rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ 𝔭.asIdeal)

end OMA.KummerEuler
namespace KummerCriterion
variable (K : Type*) [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L]
end KummerCriterion

open NumberField IsDedekindDomain
namespace OMA.KummerEuler

end OMA.KummerEuler

namespace KummerCriterion
end KummerCriterion



end
-- Source: KummerCriterion.ZetaFactorisation.NumberFieldEulerProduct
-- Source: KummerCriterion.ZetaFactorisation.EulerProduct
-- Source: KummerCriterion.HMinus.KplusEulerProduct
-- Source: KummerCriterion.LValueAtOne.Cosine
-- Source: KummerCriterion.LValueAtOne.Even
-- Source: KummerCriterion.HMinus.LValueReduction.LValues
-- Source: KummerCriterion.HMinus.LValueReduction.GaussGoal
-- Source: KummerCriterion.HMinus.LValueReduction.Assembly
-- Source: KummerCriterion.HMinus.LValueReduction.GaussPairing
-- Source: KummerCriterion.HMinus.LValueReduction.GaussProduct
-- Source: KummerCriterion.HMinus.LValueReduction.Teichmuller
-- Source: KummerCriterion.KummerCongruence.VonStaudtClausen
-- Source: KummerCriterion.KummerCongruence.Voronoi
-- Source: KummerCriterion.KummerCongruence.Kummer
-- Source: KummerCriterion.KummerCongruence.Bridge
-- Source: KummerCriterion.HMinus.PadicCorollaries
-- Source: KummerCriterion.HMinus.HMinusCriterion

open NumberField
open scoped NumberField

namespace OMAKummerR2H3

end OMAKummerR2H3


namespace OMA.RealIndex
open NumberField KummerCriterion
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
end OMA.RealIndex



/-
Weak reflection through the real cyclotomic-unit index and independence modulo p.
Reduction and interface adaptation: Hanan Beer (@hananzlt).
The route and adapted algebraic lemmas are due to Riccardo Brasca
(@riccardobrasca) and the KummerCriterion contributors, Apache-2.0,
at 470de714f3de5a1ec8c0f6209502c1c5272c2c43. The factorization and
relative Bernoulli inputs reuse the campaign's already checked integration
of that source and flt-regular at bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b.
Original reduction: @Noctluxis. Degree-one boundary integration reuses
Hanan Beer campaign PR6699; the approach was informed by @chris01-dev (PR2526).
The reused flt-regular history includes Ruben Van de Velde, Chris Birkbeck,
Andrew Yang, and Kim Morrison. All original Apache-2.0 attribution is retained.
-/


/- # Finite Fourier determinant for real cyclotomic units -/
-- Adapted from KummerCriterion CyclotomicUnits/DeletedFourier, d6f2d56, Apache-2.0.
noncomputable section

open scoped BigOperators

namespace KummerCriterion
namespace CyclotomicUnits

section FiniteGroup

variable {G : Type*} [CommGroup G] [Fintype G]

end FiniteGroup

end CyclotomicUnits
end KummerCriterion

-- Adapted from KummerCriterion d6f2d56 (Apache-2.0), restricted to the finite quotient.
namespace KummerCriterion
noncomputable section
open scoped BigOperators
open Classical
variable (p : ℕ) [hp : Fact p.Prime]
local instance (priority := low) {A : Type*} [Finite A] : Fintype A := Fintype.ofFinite A
end
end KummerCriterion
namespace OMA.RealIndex
noncomputable section
open Classical KummerCriterion
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]
end
end OMA.RealIndex

namespace OMA.RealIndex
noncomputable section
open Classical KummerCriterion KummerCriterion.CyclotomicUnits
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]

end
end OMA.RealIndex

namespace OMA.RealIndex
open NumberField KummerCriterion KummerCriterion.CyclotomicUnits
open scoped BigOperators
open Classical

end OMA.RealIndex



namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField BigOperators

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

end OMA.RealIndex


namespace OMA.RealIndex

open KummerCriterion
variable (p : ℕ) [hp : Fact p.Prime]

end OMA.RealIndex

namespace OMA.RealIndex
open NumberField KummerCriterion NumberField.IsCMField
open scoped NumberField
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

end
end OMA.RealIndex


namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField ComplexConjugate
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

end OMA.RealIndex


namespace OMA.RealIndex
open NumberField KummerCriterion
open scoped NumberField
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

end OMA.RealIndex


namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion KummerCriterion.CyclotomicUnits Matrix
open scoped NumberField BigOperators
open Classical

end OMA.RealIndex


namespace OMA.RealIndex
open NumberField NumberField.IsCMField KummerCriterion
open scoped NumberField BigOperators

end OMA.RealIndex


namespace OMA.KummerPort
end OMA.KummerPort
namespace OMA.KummerPort
open scoped BigOperators

end OMA.KummerPort
namespace KummerCriterion
open NumberField
open scoped BigOperators
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

end
end KummerCriterion


namespace KummerCriterion
open NumberField
open scoped BigOperators
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
end KummerCriterion


open NumberField
open scoped NumberField BigOperators
namespace OMA.KummerPort

-- 将节点 1 的系数补为其余系数之和的相反数，再使用普通的范德蒙德矩阵。
theorem exponents_zero_of_nonzero_rows {F : Type*} [Field F] {r : ℕ}
    (node : Fin (r + 1) → F) (inj : Function.Injective node) (first : node 0 = 1)
    (row e : Fin r → F) (nonzero : ∀ i, row i ≠ 0)
    (relations : ∀ i : Fin r, row i *
      (∑ j : Fin r, e j * (node j.succ ^ (i.val + 1) - 1)) = 0) :
    e = 0 := by
  let weights : Fin (r + 1) → F := Fin.cons (-(∑ j, e j)) e
  have moments : ∀ i : Fin (r + 1),
      (∑ j, weights j * node j ^ i.val) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [weights, Fin.sum_univ_succ]
    · have hz := (mul_eq_zero.mp (relations k)).resolve_left (nonzero k)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_eq_zero] at hz
      simp [weights, Fin.sum_univ_succ, first, hz]
  have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj moments
  funext j
  exact congrFun zero j.succ

-- 1², 2², …, ((p-1)/2)² 在素域中互异。
theorem half_square_nodes_injective (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective (fun i : Fin ((p - 1) / 2) =>
      ((i.val + 1 : ℕ) : ZMod p) ^ 2) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp2 := hp.out.two_le
  have small (a b : ℕ) (ha : a < p) (hb : b < p)
      (eq : (a : ZMod p) = (b : ZMod p)) : a = b := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg ZMod.val eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with heq | hneg
  · apply Fin.ext
    have := small _ _ (by omega) (by omega) heq
    omega
  · have hz : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hneg, neg_add_cancel]
    have := small _ 0 (by omega) (by omega) (hz.trans (Nat.cast_zero.symm))
    omega

end OMA.KummerPort
section
namespace OMA.CyclotomicResidue

open Polynomial
open scoped NumberField

variable (p : ℕ) [hp : Fact p.Prime]

theorem cyclotomic_mod_prime :
    cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
  apply mul_right_cancel₀ (show (X - 1 : (ZMod p)[X]) ≠ 0 from X_sub_C_ne_zero 1)
  have hpos := hp.out.pos
  rw [cyclotomic_prime_mul_X_sub_one, ← pow_succ, show p - 1 + 1 = p by omega,
    sub_pow_char, one_pow]

abbrev Residue := AdjoinRoot ((X : (ZMod p)[X]) ^ (p - 1))

noncomputable def epsilon : Residue p := AdjoinRoot.root _

theorem epsilon_nilpotent : epsilon p ^ (p - 1) = 0 := by
  simpa only [epsilon, ← AdjoinRoot.mk_X, ← map_pow] using
    (AdjoinRoot.mk_self (f := (X : (ZMod p)[X]) ^ (p - 1)))

theorem eval_at_one_add :
    aeval (1 + epsilon p) (cyclotomic p ℤ) = 0 := by
  rw [← aeval_map_algebraMap (A := ZMod p), map_cyclotomic, cyclotomic_mod_prime]
  simpa using epsilon_nilpotent p

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {ζ : K} (prim : IsPrimitiveRoot ζ p)

noncomputable def integerResidueMap : 𝓞 K →ₐ[ℤ] Residue p :=
  prim.integralPowerBasis.lift (1 + epsilon p) (by
    rw [prim.integralPowerBasis_gen, ← NumberField.RingOfIntegers.minpoly_coe]
    change aeval (1 + epsilon p) (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly prim hp.out.pos]
    exact eval_at_one_add p)

theorem integerResidueMap_generator :
    integerResidueMap p prim prim.toInteger = 1 + epsilon p := by
  unfold integerResidueMap
  conv_lhs => arg 2; rw [← prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ _

end OMA.CyclotomicResidue
end

section
open Polynomial
open scoped Polynomial

namespace OMA.KummerReflection

-- 同余以多项式整除表述。取导将截断的次数降低一，而 p 次幂的导数为零。
theorem derivative_dvd_of_pow_congruence {p : ℕ} [Fact p.Prime]
    (f g : (ZMod p)[X]) {n : ℕ} (h : X ^ (n+1) ∣ f - g ^ p) :
    X ^ n ∣ derivative f := by
  have hd : derivative (g ^ p) = 0 := by simp [derivative_pow]
  have heq : derivative f = derivative (f - g ^ p) := by simp [hd]
  rw [heq, X_pow_dvd_iff]
  intro k hk
  rw [coeff_derivative, X_pow_dvd_iff.mp h (k+1) (by omega), zero_mul]

-- 先清除有限和中的各个分母。这条恒等式也允许某个指数为零。
theorem cleared_log_derivative {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (F : ι → R[X]) (e : ι → ℕ) :
    derivative (∏ i ∈ s, F i ^ e i) * (∏ i ∈ s, F i) =
      (∏ i ∈ s, F i ^ e i) *
        ∑ i ∈ s, C (e i : R) * derivative (F i) * ∏ j ∈ s.erase i, F j := by
  rw [derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s F hi, ← Finset.mul_prod_erase s (fun j => F j ^ e j) hi]
  cases he : e i with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

theorem truncated_log_derivative {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → (ZMod p)[X]) (e : ι → ℕ) (g : (ZMod p)[X])
    (unit : ∀ i ∈ s, (F i).coeff 0 ≠ 0)
    (congrPower : X ^ (p-1) ∣ (∏ i ∈ s, F i ^ e i) - g ^ p) :
    X ^ (p-2) ∣ ∑ i ∈ s, C (e i : ZMod p) * derivative (F i) * ∏ j ∈ s.erase i, F j := by
  have hdeg : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := derivative_dvd_of_pow_congruence _ g ((hdeg ▸ congrPower) : X ^ (p-2+1) ∣ _)
  have hm := dvd_mul_of_dvd_left hd (∏ i ∈ s, F i)
  rw [cleared_log_derivative] at hm
  have hcop : IsCoprime (X : (ZMod p)[X]) (∏ i ∈ s, F i ^ e i) := by
    apply IsCoprime.prod_right
    intro i hi
    exact ((prime_X.coprime_iff_not_dvd).mpr (fun h => unit i hi (X_dvd_iff.mp h))).pow_right
  exact hcop.pow_left.dvd_of_dvd_mul_left hm

-- 分圆单位 (ζ^a-1)/(ζ-1) 在 ζ=1+X 的局部坐标中的整系数多项式表示。
noncomputable def cyclotomicUnitPolynomial (p a : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range a, (1 + X) ^ j

theorem cyclotomicUnitPolynomial_coeff_zero (p a : ℕ) :
    (cyclotomicUnitPolynomial p a).coeff 0 = (a : ZMod p) := by
  rw [coeff_zero_eq_eval_zero]
  simp [cyclotomicUnitPolynomial, Polynomial.eval_finsetSum]

end OMA.KummerReflection
end

section
namespace OMA.CyclotomicLog

open PowerSeries

variable {F : Type*} [Field F]

theorem substitution_preserves_order {N : ℕ} {D : Polynomial F} (t : PowerSeries F)
    (ht : constantCoeff t = 0) (hD : Polynomial.X ^ N ∣ D) :
    (X : PowerSeries F) ^ N ∣ Polynomial.aeval t D := by
  have ht' := pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) N
  obtain ⟨q, rfl⟩ := hD
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact ht'.trans (dvd_mul_right ..)

theorem derivative_aeval_series (t : PowerSeries F) (P : Polynomial F) :
    (@PowerSeries.derivative _ _) (Polynomial.aeval t P) =
      Polynomial.aeval t (Polynomial.derivative P) * (@PowerSeries.derivative _ _) t := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    set Q := Polynomial.C a * Polynomial.X ^ n
    change (@PowerSeries.derivative _ _) (Polynomial.aeval t Q) = _ at ih
    simp only [map_mul (Polynomial.aeval t), Derivation.leibniz, Polynomial.derivative_mul,
      map_add, Polynomial.aeval_X, Polynomial.derivative_X, mul_one, ih, smul_eq_mul]
    ring

theorem order_cleared_log_after_substitution {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Polynomial F) (e : ι → F) (t : PowerSeries F)
    (ht : constantCoeff t = 0) {N : ℕ}
    (units : ∀ i ∈ s, constantCoeff (Polynomial.aeval t (P i)) ≠ 0)
    (hD : Polynomial.X ^ N ∣
      ∑ i ∈ s, Polynomial.C (e i) * Polynomial.derivative (P i) *
        ∏ j ∈ s.erase i, P j) :
    (X : PowerSeries F) ^ (N+1) ∣
      ∑ i ∈ s, C (e i) * (X * (@PowerSeries.derivative _ _) (Polynomial.aeval t (P i)) *
        (Polynomial.aeval t (P i))⁻¹) := by
  let f := fun i => Polynomial.aeval t (P i)
  have hU : IsUnit (∏ i ∈ s, f i) :=
    IsUnit.prod_iff.mpr fun i hi => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (units i hi))
  apply hU.dvd_mul_right.mp
  have hd := substitution_preserves_order t ht hD
  simp only [map_sum, map_mul, map_prod, Polynomial.aeval_C, PowerSeries.algebraMap_apply] at hd
  have hg := dvd_mul_of_dvd_left hd ((@PowerSeries.derivative _ _) t)
  have hx := mul_dvd_mul_left X hg
  rw [← pow_succ'] at hx
  convert hx using 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s f hi, derivative_aeval_series]
  have hcancel := PowerSeries.inv_mul_cancel _ (units i hi)
  dsimp only [f] at *
  linear_combination (C (e i) * X * Polynomial.aeval t (Polynomial.derivative (P i)) *
    (@PowerSeries.derivative _ _) t * (∏ j ∈ s.erase i, Polynomial.aeval t (P j))) * hcancel

theorem coeff_sum_log_after_substitution {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Polynomial F) (e : ι → F) (t : PowerSeries F)
    (ht : constantCoeff t = 0) {N : ℕ}
    (units : ∀ i ∈ s, constantCoeff (Polynomial.aeval t (P i)) ≠ 0)
    (hD : Polynomial.X ^ N ∣
      ∑ i ∈ s, Polynomial.C (e i) * Polynomial.derivative (P i) *
        ∏ j ∈ s.erase i, P j) {n : ℕ} (hn : n ≤ N) :
    (∑ i ∈ s, e i * coeff n (X * (@PowerSeries.derivative _ _) (Polynomial.aeval t (P i)) *
      (Polynomial.aeval t (P i))⁻¹)) = 0 := by
  have h := X_pow_dvd_iff.mp (order_cleared_log_after_substitution s P e t ht units hD)
    n (Nat.lt_succ_of_le hn)
  simpa only [map_sum, coeff_C_mul] using h

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open PowerSeries

noncomputable def geometricExp (a : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range a, exp ℚ ^ i

theorem bernoulli_log_derivative (a : ℕ) :
    (rescale (a : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ) * geometricExp a =
      X * (@PowerSeries.derivative _ _) (geometricExp a) := by
  let E := exp ℚ
  let B := bernoulli'PowerSeries ℚ
  let S := geometricExp a
  have hgeom : S * (E - 1) = E ^ a - 1 := geom_sum_mul E a
  have hb : B * (E - 1) = X * E := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have hres : rescale (a : ℚ) B * (E ^ a - 1) = (a : ℚ⟦X⟧) * X * E ^ a := by
    have eq := congrArg (rescale (a : ℚ)) hb
    simpa only [map_mul, map_sub, map_one, rescale_X, ← exp_pow_eq_rescale_exp, map_natCast,
      E] using eq
  have dE : (@PowerSeries.derivative _ _) E = E := derivative_exp ℚ
  have dpow : (@PowerSeries.derivative _ _) (E ^ a) = (a : ℚ⟦X⟧) * E ^ a := by
    rw [derivative_pow, dE]
    cases a <;> simp [pow_succ, mul_assoc]
  have dh := congrArg (fun f : ℚ⟦X⟧ => (@PowerSeries.derivative _ _) f) hgeom
  simp only [Derivation.leibniz, map_sub, derivative_one, sub_zero, dE, dpow,
    smul_eq_mul] at dh
  have nonzero : E - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (coeff (R := ℚ) 1) (sub_eq_zero.mp h)
    simp [E, coeff_exp] at h1
  change (rescale (a : ℚ) B - B) * S = X * (@PowerSeries.derivative _ _) S
  apply mul_right_cancel₀ nonzero
  linear_combination (rescale (a : ℚ) B) * hgeom + hres - S * hb - X * dh

variable {p : ℕ} [hp : Fact p.Prime]

theorem factorial_unit_below {n : ℕ} (hn : n < p) :
    IsUnit (n.factorial : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hp.out.coprime_factorial_of_lt hn

noncomputable def integralExp (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  mk fun n => if h : n < p then ((factorial_unit_below h).unit⁻¹ : (ℤ_[p])ˣ).val else 0

theorem factorial_times_coeff_integralExp {n : ℕ} (hn : n < p) :
    (n.factorial : ℤ_[p]) * coeff n (integralExp p) = 1 := by
  simp only [integralExp, coeff_mk, dif_pos hn]
  change ((factorial_unit_below hn).unit : ℤ_[p]) *
    (((factorial_unit_below hn).unit⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) = 1
  simp

theorem coeff_integralExp_cast {n : ℕ} (hn : n < p) :
    ((coeff n (integralExp p) : ℤ_[p]) : ℚ_[p]) = coeff n (exp ℚ_[p]) := by
  have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) (factorial_times_coeff_integralExp hn)
  rw [map_mul, map_natCast, map_one] at h
  simpa [coeff_exp, one_div] using (eq_inv_of_mul_eq_one_right h)

theorem coeff_integralExp_reduced {n : ℕ} (hn : n < p) :
    coeff n (map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)) =
      (n.factorial : ZMod p)⁻¹ := by
  have h := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (factorial_times_coeff_integralExp hn)
  rw [map_mul, map_natCast, map_one] at h
  simpa using (eq_inv_of_mul_eq_one_right h)

theorem map_formal_derivative {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (g : PowerSeries R) :
    map f ((@PowerSeries.derivative _ _) g) = (@PowerSeries.derivative _ _) (map f g) := by
  ext n
  simp [coeff_derivative]

theorem reduce_truncated_log_relation (b s : PowerSeries ℤ_[p]) (N : ℕ)
    (h : (b * s).trunc N = (X * (@PowerSeries.derivative _ _) s).trunc N) :
    ((map PadicInt.toZMod b) * (map PadicInt.toZMod s)).trunc N =
      (X * (@PowerSeries.derivative _ _) (map PadicInt.toZMod s : PowerSeries (ZMod p))).trunc N := by
  have eq := congrArg (Polynomial.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) h
  simpa only [← trunc_map, map_mul, map_X, map_formal_derivative] using eq

theorem trunc_euler_derivative {R : Type*} [CommRing R] (g : PowerSeries R) (N : ℕ) :
    (X * (@PowerSeries.derivative _ _) g).trunc N = Polynomial.X * (g.trunc N).derivative := by
  ext n
  cases n with
  | zero => simp [coeff_trunc]
  | succ n =>
    simp [coeff_trunc, coeff_derivative, Polynomial.coeff_derivative]

-- 在同一截断精度内比较两个整系数提升，利用嵌入到 ℚ_p 的单射性下降等式。
theorem reduce_truncated_log_of_lifts (b s : PowerSeries ℤ_[p]) (B S : PowerSeries ℚ)
    (N : ℕ) (identity : B * S = X * (@PowerSeries.derivative _ _) S)
    (hb : (map (algebraMap ℤ_[p] ℚ_[p]) b).trunc N =
      (map (algebraMap ℚ ℚ_[p]) B).trunc N)
    (hs : (map (algebraMap ℤ_[p] ℚ_[p]) s).trunc N =
      (map (algebraMap ℚ ℚ_[p]) S).trunc N) :
    (map PadicInt.toZMod b * map PadicInt.toZMod s).trunc N =
      (X * (@PowerSeries.derivative _ _) (map PadicInt.toZMod s : PowerSeries (ZMod p))).trunc N := by
  apply reduce_truncated_log_relation
  apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.coe_injective
  simp only [← trunc_map, map_mul, map_X, map_formal_derivative]
  rw [← trunc_trunc_mul_trunc, hb, hs, trunc_trunc_mul_trunc,
    ← map_mul, identity, map_mul, map_X, map_formal_derivative, trunc_euler_derivative,
    trunc_euler_derivative, hs]

noncomputable def integralGeometricExp (p a : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  ∑ i ∈ Finset.range a, (integralExp p) ^ i

theorem trunc_geometric_lift (a N : ℕ) (hN : N ≤ p) :
    (map (algebraMap ℤ_[p] ℚ_[p]) (integralGeometricExp p a)).trunc N =
      (map (algebraMap ℚ ℚ_[p]) (geometricExp a)).trunc N := by
  have hx : (map (algebraMap ℤ_[p] ℚ_[p]) (integralExp p)).trunc N =
      (exp ℚ_[p]).trunc N := by
    ext n
    simp only [coeff_trunc]
    split_ifs with hn
    · exact coeff_integralExp_cast (p := p) (lt_of_lt_of_le hn hN)
    · rfl
  simp only [integralGeometricExp, geometricExp, map_sum, map_pow, map_exp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← trunc_trunc_pow, hx, trunc_trunc_pow]

theorem reduced_geometric_log_coeff {a n N : ℕ} (ha : 0 < a) (hap : a < p)
    (hn : n < N) (hN : N ≤ p) (β : PowerSeries ℤ_[p])
    (hlift : ∀ j < N, ((coeff j β : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p])) :
    let S := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralGeometricExp p a)
    coeff n (X * (@PowerSeries.derivative _ _) S * S⁻¹) =
      ((a : ZMod p) ^ n - 1) * PadicInt.toZMod (coeff n β) := by
  let b := rescale (a : ℤ_[p]) β - β
  let s := integralGeometricExp p a
  let S := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) s
  let B := rescale (a : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ
  have hb : (map (algebraMap ℤ_[p] ℚ_[p]) b).trunc N =
      (map (algebraMap ℚ ℚ_[p]) B).trunc N := by
    ext j
    simp only [coeff_trunc]
    split_ifs with hj
    · simp [b, B, coeff_rescale, bernoulli'PowerSeries]
      rw [hlift j hj]
      push_cast
      rfl
    · rfl
  have h := reduce_truncated_log_of_lifts b s B (geometricExp a) N
    (bernoulli_log_derivative a) hb (trunc_geometric_lift a N hN)
  change (map PadicInt.toZMod b * S).trunc N = (X * (@PowerSeries.derivative _ _) S).trunc N at h
  have hc : constantCoeff S ≠ 0 := by
    have hzero : coeff 0 (integralExp p) = 1 := by
      simpa using factorial_times_coeff_integralExp (p := p) (n := 0) hp.out.pos
    rw [coeff_zero_eq_constantCoeff_apply] at hzero
    have hm : constantCoeff (map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hzero, map_one]
    simp [S, s, integralGeometricExp, hm,
      ZMod.natCast_eq_zero_iff, Nat.not_dvd_of_pos_of_lt ha hap]
  have hh : (X * (@PowerSeries.derivative _ _) S * S⁻¹).trunc N = (map PadicInt.toZMod b).trunc N := by
    rw [← trunc_trunc_mul, ← h, trunc_trunc_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hc,
      mul_one]
  have eq := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) hh
  simpa [coeff_trunc, hn, b, S, s, coeff_rescale, sub_mul] using eq

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_bernoulli'_lift (hp2 : p ≠ 2) {j : ℕ} (hj : j < p - 1) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = (bernoulli' j : ℚ_[p]) := by
  obtain ⟨z, hz⟩ := KummerCriterion.u1 hp2 j hj
  by_cases h : j = 1
  · subst j
    refine ⟨-z, ?_⟩
    rw [PadicInt.coe_neg, ← hz]
    norm_num
  · exact ⟨z, hz.symm.trans (congrArg (fun q : ℚ => (q : ℚ_[p]))
        (bernoulli_eq_bernoulli'_of_ne_one h))⟩

noncomputable def integralBernoulli (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries ℤ_[p] :=
  mk fun j => if hj : j < p - 1 then
    (exists_bernoulli'_lift hp2 hj).choose * coeff j (integralExp p) else 0

theorem coeff_integralBernoulli_cast (hp2 : p ≠ 2) {j : ℕ} (hj : j < p - 1) :
    ((coeff j (integralBernoulli p hp2) : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p]) := by
  simp only [integralBernoulli, coeff_mk, dif_pos hj, PadicInt.coe_mul,
    (exists_bernoulli'_lift hp2 hj).choose_spec,
    coeff_integralExp_cast (p := p) (show j < p by omega), coeff_exp,
    div_eq_mul_inv, one_mul]
  exact (Rat.cast_mul ..).symm

theorem coeff_integralBernoulli_reduced_ne_zero (hp2 : p ≠ 2) {j : ℕ}
    (hj : j < p - 1) (hnum : ¬ (p : ℤ) ∣ (bernoulli' j).num) :
    PadicInt.toZMod (coeff j (integralBernoulli p hp2)) ≠ 0 := by
  let b := coeff j (integralBernoulli p hp2)
  let q := bernoulli' j
  have clearQ : q / (j.factorial : ℚ) * j.factorial * q.den = q.num := by
    rw [div_mul_cancel₀ _ (by positivity)]
    simp
  have clear : b * (j.factorial : ℤ_[p]) * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast, b,
      coeff_integralBernoulli_cast hp2 hj]
    exact_mod_cast clearQ
  have red := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) clear
  simp only [map_mul, map_natCast, map_intCast] at red
  intro hz
  change PadicInt.toZMod b = 0 at hz
  rw [hz, zero_mul, zero_mul] at red
  exact hnum ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp red.symm)

end OMA.CyclotomicLog
end

section
namespace OMA.KummerPort

-- 指数只取 2,…,(p−1)/2。第一个节点 1 用于消去每行的常数项。
theorem exponents_mod_prime_zero {p r : ℕ} [hp : Fact p.Prime] (size : 2 * (r + 1) = p - 1)
    (e : ℕ → ℕ) (row : Fin r → ZMod p) (nonzero : ∀ k, row k ≠ 0)
    (moments : ∀ k : Fin r,
      (∑ a ∈ (Finset.Icc 2 (r + 1)), (e a : ZMod p) *
        ((a : ZMod p) ^ (2 * (k.val + 1)) - 1) * row k) = 0) :
    ∀ a ∈ Finset.Icc 2 (r + 1), p ∣ e a := by
  let index := fun j : Fin r => j.val + 2
  let node := fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  have count : r + 1 = (p - 1) / 2 := by omega
  have injective : Function.Injective node :=
    (half_square_nodes_injective p).comp (Fin.cast_injective count)
  have first : node 0 = 1 := by simp [node]
  have himage : Finset.Icc 2 (r + 1) = Finset.univ.image index := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨⟨a - 2, by omega⟩, by dsimp [index]; omega⟩
    · rintro ⟨j, rfl⟩
      have := j.isLt
      dsimp [index]
      omega
  have index_inj : Function.Injective index := fun _ _ h =>
    Fin.ext (Nat.add_right_cancel h)
  have he := exponents_zero_of_nonzero_rows node injective first row
    (fun j => (e (index j) : ZMod p)) nonzero (by
      intro k
      have h := moments k
      rw [himage, Finset.sum_image (fun _ _ _ _ h => index_inj h)] at h
      rw [Finset.mul_sum]
      simpa only [node, index, Fin.val_succ, Nat.succ_eq_add_one, ← pow_mul,
        Nat.add_assoc, mul_comm (row k), mul_assoc] using h)
  intro a ha
  rw [himage, Finset.mem_image] at ha
  obtain ⟨j, _, rfl⟩ := ha
  exact (ZMod.natCast_eq_zero_iff ..).mp (congrFun he j)

end OMA.KummerPort
end

section
namespace OMA.CyclotomicLog

open PowerSeries OMA.KummerReflection OMA.CyclotomicResidue
open scoped NumberField

theorem coeff_exp_log_vanishes {p n : ℕ} [hp : Fact p.Prime]
    (hn : 2 ≤ n) (hnp : n < p - 1) :
    let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
    coeff n (X * (@PowerSeries.derivative _ _) E * E⁻¹) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  have hc : ∀ j < p, coeff j E = (j.factorial : ZMod p)⁻¹ :=
    fun _ hj => coeff_integralExp_reduced hj
  have hE : constantCoeff E ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc 0 hp.out.pos]
    simp
  have hd : (X : PowerSeries (ZMod p)) ^ (p - 2) ∣ (@PowerSeries.derivative _ _) E - E := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hp2 := hp.out.two_le
    have hsucc : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [map_sub, coeff_derivative, hc (j+1) (by omega), hc j (by omega),
      Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, sub_eq_zero]
    push_cast at hsucc ⊢
    field_simp
  have hm := mul_dvd_mul_left X (dvd_mul_of_dvd_left hd E⁻¹)
  have h2 := hp.out.two_le
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega] at hm
  have hsub : X * (((@PowerSeries.derivative _ _) E - E) * E⁻¹) = X * (@PowerSeries.derivative _ _) E * E⁻¹ - X := by
    rw [sub_mul, PowerSeries.mul_inv_cancel _ hE, mul_sub, mul_one, mul_assoc]
  rw [hsub] at hm
  have eq := X_pow_dvd_iff.mp hm n hnp
  simpa only [map_sub, coeff_X, if_neg (show n ≠ 1 by omega), sub_zero] using eq

theorem twisted_global_unit_moments {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (s : Finset ℕ) (e : ℕ → ℕ) (m : ℕ) (u : 𝓞 K)
    (indices : ∀ i ∈ s, 0 < i ∧ i < p)
    (global : prim.toInteger ^ m *
      (∏ i ∈ s, (∑ j ∈ Finset.range i, prim.toInteger ^ j) ^ e i) = u ^ p)
    {n : ℕ} (hn : 2 ≤ n) (hnp : n < p - 1) :
    let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
    ∑ i ∈ s, (e i : ZMod p) * coeff n
      (X * (@PowerSeries.derivative _ _) (∑ j ∈ Finset.range i, E ^ j) * (∑ j ∈ Finset.range i, E ^ j)⁻¹) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  have hE : constantCoeff E = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [E] using (coeff_integralExp_reduced (p := p) (n := 0) hp.out.pos)
  let P : Option ℕ → Polynomial (ZMod p) :=
    fun i => i.elim (1 + Polynomial.X) (cyclotomicUnitPolynomial p)
  let expn : Option ℕ → ℕ := fun i => i.elim m e
  let t := E - 1
  have ev0 : Polynomial.aeval t (P none) = E := by simp [P, t]
  have ev (i : ℕ) : Polynomial.aeval t (P (some i)) = ∑ j ∈ Finset.range i, E ^ j := by
    simp [P, t, cyclotomicUnitPolynomial, map_sum]
  have units : ∀ i ∈ s.insertNone, (P i).coeff 0 ≠ 0 := by
    rw [Finset.forall_mem_insertNone]
    refine ⟨by simp [P], ?_⟩
    intro i hi
    simpa [P, cyclotomicUnitPolynomial_coeff_zero, ZMod.natCast_eq_zero_iff] using
      (Nat.not_dvd_of_pos_of_lt (indices i hi).1 (indices i hi).2)
  let M := (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)
  obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective (g := M) (integerResidueMap p prim u)
  have hd := truncated_log_derivative s.insertNone P expn g units (by
    apply (AdjoinRoot.mk_eq_zero (f := M)).mp
    rw [Finset.prod_insertNone, map_sub, sub_eq_zero, map_mul, map_prod, map_pow, map_pow, hg]
    simpa only [P, expn, Option.elim_none, Option.elim_some, map_mul, map_prod, map_pow,
      map_sum, integerResidueMap_generator, cyclotomicUnitPolynomial, map_add, map_one,
      AdjoinRoot.mk_X, epsilon] using congrArg (integerResidueMap p prim) global)
  have hu : ∀ i ∈ s.insertNone, constantCoeff (Polynomial.aeval t (P i)) ≠ 0 := by
    rw [Finset.forall_mem_insertNone]
    refine ⟨by simp [ev0,hE], ?_⟩
    intro i hi
    rw [ev]
    simpa [hE, map_sum, ZMod.natCast_eq_zero_iff] using
      (Nat.not_dvd_of_pos_of_lt (indices i hi).1 (indices i hi).2)
  have hc := coeff_sum_log_after_substitution s.insertNone P (fun i => (expn i : ZMod p)) t
    (by simp [t,hE]) hu hd (show n ≤ p - 2 by omega)
  rw [Finset.sum_insertNone] at hc
  simpa only [ev0, ev, expn, Option.elim_none, Option.elim_some,
    coeff_exp_log_vanishes hn hnp, mul_zero, zero_add, E] using hc

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog
open PowerSeries
open scoped NumberField

theorem twisted_global_bernoulli_moments {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (s : Finset ℕ) (e : ℕ → ℕ) (twist : ℕ) (u : 𝓞 K)
    (indices : ∀ i ∈ s, 0 < i ∧ i < p)
    (global : prim.toInteger ^ twist * (∏ i ∈ s, (∑ j ∈ Finset.range i, prim.toInteger ^ j) ^ e i) = u ^ p)
    (β : PowerSeries ℤ_[p])
    (hlift : ∀ j < p - 1, ((coeff j β : ℤ_[p]) : ℚ_[p]) =
      ((bernoulli' j / j.factorial : ℚ) : ℚ_[p])) {n : ℕ} (hlo : 2 ≤ n) (hn : n < p - 1) :
    ∑ i ∈ s, (e i : ZMod p) * ((i : ZMod p) ^ n - 1) * PadicInt.toZMod (coeff n β) = 0 := by
  let E := map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (integralExp p)
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
    (twisted_global_unit_moments prim s e twist u indices global hlo hn)
  have h := reduced_geometric_log_coeff (indices i hi).1 (indices i hi).2 hn
    (Nat.sub_le p 1) β hlift
  simpa only [integralGeometricExp, map_sum, map_pow, mul_assoc, E] using
    congrArg (fun x : ZMod p => (e i : ZMod p) * x) h.symm

end OMA.CyclotomicLog

namespace OMA.CyclotomicLog

open scoped NumberField

-- 加入一个单位根幂因子后，所有偶数阶矩仍然为零。
theorem twisted_cyclotomic_exponents_divisible {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (e : ℕ → ℕ) (twist : ℕ) (u : 𝓞 K)
    (regularIndices : ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (relation : prim.toInteger ^ twist * (∏ a ∈ Finset.Icc 2 ((p - 1) / 2),
      (∑ j ∈ Finset.range a, prim.toInteger ^ j) ^ e a) = u ^ p) :
    ∀ a ∈ Finset.Icc 2 ((p - 1) / 2), p ∣ e a := by
  let r := (p - 3) / 2
  have hodd := hp.out.odd_of_ne_two hp2
  obtain ⟨m, hm⟩ := hodd
  have hpmin := hp.out.two_le
  have size : 2 * (r + 1) = p - 1 := by dsimp [r]; omega
  have count : (p - 1) / 2 = r + 1 := by omega
  rw [count] at relation ⊢
  let β := integralBernoulli p hp2
  let row (k : Fin r) := PadicInt.toZMod (PowerSeries.coeff (2 * (k.val + 1)) β)
  apply OMA.KummerPort.exponents_mod_prime_zero size e row
  · intro k
    have hk := k.isLt
    apply coeff_integralBernoulli_reduced_ne_zero hp2 (by omega)
    exact regularIndices _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨_, two_mul _⟩
  · intro k
    have hk := k.isLt
    exact twisted_global_bernoulli_moments prim _ e twist u
      (fun a ha => by obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp ha; constructor <;> omega)
      relation β (fun _ hj => coeff_integralBernoulli_cast hp2 hj) (by omega) (by omega)

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open scoped NumberField

-- 平方消去归一化中的二分之一指数，再用 ζ^p=1 将剩余扭曲吸收。
theorem normalized_cyclotomic_exponents_divisible {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (prim : IsPrimitiveRoot ζ p) (G : ℕ → 𝓞 K) (e : ℕ → ℕ) (u : 𝓞 K)
    (regularIndices : ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (normalized : ∀ a ∈ Finset.Icc 2 ((p - 1) / 2),
      prim.toInteger ^ (a - 1) * G a = (∑ j ∈ Finset.range a, prim.toInteger ^ j) ^ 2)
    (relation : (∏ a ∈ Finset.Icc 2 ((p - 1) / 2), G a ^ e a) = u ^ p) :
    ∀ a ∈ Finset.Icc 2 ((p - 1) / 2), p ∣ e a := by
  let s := Finset.Icc 2 ((p - 1) / 2)
  let M := ∑ a ∈ s, (a - 1) * e a
  have product : (∏ a ∈ s, (∑ j ∈ Finset.range a, prim.toInteger ^ j) ^ (2 * e a)) =
      prim.toInteger ^ M * u ^ p := by
    dsimp only [M]
    rw [← relation, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    rw [pow_mul, ← normalized a ha, mul_pow, ← pow_mul]
  have hz : prim.toInteger ^ ((p - 1) * M) * (prim.toInteger ^ M * u ^ p) = u ^ p := by
    have hp1 := hp.out.one_le
    rw [← mul_assoc, ← pow_add, show (p-1)*M + M = p*M by
      simpa only [Nat.add_mul, Nat.one_mul] using
        congrArg (· * M) (Nat.sub_add_cancel hp1), pow_mul,
      prim.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, one_mul]
  have h := twisted_cyclotomic_exponents_divisible hp2 prim (fun a => 2 * e a)
    ((p - 1) * M) u regularIndices (by rw [product]; exact hz)
  intro a ha
  rcases hp.out.dvd_mul.mp (h a ha) with htwo | he
  · exact False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp htwo))
  · exact he

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open NumberField NumberField.IsCMField NumberField.Units
open scoped NumberField

-- F_a(ζ)·σ(F_a(ζ)) 是 CPlusGenerator 在整环中的像。
-- 乘以 ζ^(a−1) 后，无需作除法即可将这个像替换为原始几何和的平方。
theorem real_generator_raw_square {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (z : torsion K) (a : ℕ) :
    let ζ : 𝓞 K := z.val.val
    let F := ∑ j ∈ Finset.range a, ζ ^ j
    ζ ^ (a - 1) * (F * ringOfIntegersComplexConj K F) = F ^ 2 := by
  dsimp only
  have hconj : ringOfIntegersComplexConj K z.val.val = (z.val⁻¹).val :=
    congrArg Units.val (unitsComplexConj_torsion K z)
  have hrev : z.val.val ^ (a - 1) *
      ringOfIntegersComplexConj K (∑ j ∈ Finset.range a, z.val.val ^ j) =
      ∑ j ∈ Finset.range a, z.val.val ^ j := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun j => z.val.val ^ j)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_pow, hconj]
    have he : a - 1 = (a - 1 - j) + j := by omega
    calc
      _ = z.val.val ^ ((a - 1 - j) + j) * z.val⁻¹.val ^ j :=
        congrArg (fun k => z.val.val ^ k * z.val⁻¹.val ^ j) he
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow]; simp
  linear_combination (∑ j ∈ Finset.range a, z.val.val ^ j) * hrev

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

open NumberField NumberField.IsCMField
open scoped NumberField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [NumberField K] {ζ : K}

noncomputable def primitiveTorsionUnit (prim : IsPrimitiveRoot ζ p) : NumberField.Units.torsion K := by
  let w := (prim.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero).unit
  refine ⟨w, ?_⟩
  rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨p, hp.out.pos, Units.ext ?_⟩
  change prim.toInteger ^ p = 1
  exact prim.toInteger_isPrimitiveRoot.pow_eq_one

theorem real_cyclotomic_exponents_divisible [IsCyclotomicExtension {p} ℚ K] [IsCMField K]
    (hp2 : p ≠ 2) (prim : IsPrimitiveRoot ζ p) (e : ℕ → ℕ) (u : 𝓞 K)
    (regularIndices : ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (relation : (∏ a ∈ Finset.Icc 2 ((p - 1) / 2),
      ((∑ j ∈ Finset.range a, prim.toInteger ^ j) *
        ringOfIntegersComplexConj K (∑ j ∈ Finset.range a, prim.toInteger ^ j)) ^ e a) = u ^ p) :
    ∀ a ∈ Finset.Icc 2 ((p - 1) / 2), p ∣ e a := by
  apply normalized_cyclotomic_exponents_divisible hp2 prim
    (fun a => (∑ j ∈ Finset.range a, prim.toInteger ^ j) *
      ringOfIntegersComplexConj K (∑ j ∈ Finset.range a, prim.toInteger ^ j))
    e u regularIndices _ relation
  intro a _
  exact real_generator_raw_square (primitiveTorsionUnit prim) a

end OMA.CyclotomicLog
end

section
namespace OMA.CyclotomicLog

variable {ι G : Type*} [CommGroup G]

theorem reduce_integer_exponents {p : ℕ} (hp : 0 < p)
    (s : Finset ι) (F : ι → G) (e : ι → ℤ) (u : G)
    (h : (∏ i ∈ s, F i ^ e i) = u ^ p) :
    ∃ v : G, (∏ i ∈ s, F i ^ ((e i % (p : ℤ)).toNat)) = v ^ p := by
  let q := fun i => e i / (p : ℤ)
  let r := fun i => (e i % (p : ℤ)).toNat
  have split (i : ι) : F i ^ e i = F i ^ r i * (F i ^ q i) ^ p := by
    have rem : (r i : ℤ) = e i % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
    have eq : e i = (r i : ℤ) + q i * (p : ℤ) := by
      rw [rem, mul_comm]
      exact (Int.emod_add_mul_ediv (e i) p).symm
    calc
      F i ^ e i = F i ^ ((r i : ℤ) + q i * (p : ℤ)) := congrArg _ eq
      _ = _ := by rw [zpow_add, zpow_mul]; simp
  let vq := ∏ i ∈ s, F i ^ q i
  have heq : (∏ i ∈ s, F i ^ r i) * vq ^ p = u ^ p := by
    simpa only [split, Finset.prod_mul_distrib, Finset.prod_pow, vq] using h
  exact ⟨u / vq, by simpa only [div_pow] using (eq_div_iff_mul_eq'.mpr heq)⟩

theorem integer_exponents_dvd_of_nat {p : ℕ} (hp : 0 < p)
    (s : Finset ι) (F : ι → G)
    (hnat : ∀ (r : ι → ℕ) (v : G),
      (∏ i ∈ s, F i ^ r i) = v ^ p → ∀ i ∈ s, p ∣ r i)
    (e : ι → ℤ) (u : G) (h : (∏ i ∈ s, F i ^ e i) = u ^ p) :
    ∀ i ∈ s, (p : ℤ) ∣ e i := by
  obtain ⟨v, hv⟩ := reduce_integer_exponents hp s F e u h
  intro i hi
  have hd := hnat _ v hv i hi
  have hx : (p : ℤ) ∣ (((e i % (p : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast hd
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))] at hx
  have he : e i = e i % p + p * (e i / p) := (Int.emod_add_mul_ediv (e i) p).symm
  exact he ▸ dvd_add hx (dvd_mul_right ..)

end OMA.CyclotomicLog
end
namespace OMA.CyclotomicLog
abbrev realGeneratorIndices (p : ℕ) := Finset.Icc 2 ((p - 1) / 2)
end OMA.CyclotomicLog
namespace OMA.CyclotomicLog
open NumberField NumberField.IsCMField
open scoped NumberField
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCMField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
theorem real_generator_integer_relations {A : (a : realGeneratorIndices p) → (𝓞 (maximalRealSubfield K))ˣ}
    (hp2 : p ≠ 2) (prim : IsPrimitiveRoot ζ p)
    (images : ∀ a, algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) (A a : 𝓞 _) =
        (∑ j ∈ Finset.range a.val, prim.toInteger ^ j) *
          ringOfIntegersComplexConj K (∑ j ∈ Finset.range a.val, prim.toInteger ^ j))
    (regular : ∀ k ∈ Finset.Icc 2 (p-3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    : ∀ (e : realGeneratorIndices p → ℤ) (u : (𝓞 (maximalRealSubfield K))ˣ),
      (∏ i, A i ^ e i) = u ^ p → ∀ i, (p : ℤ) ∣ e i := by
  classical
  intro e u he i
  apply integer_exponents_dvd_of_nat hp.out.pos Finset.univ A _ e u he i (Finset.mem_univ i)
  intro n v hv j _
  let n' : ℕ → ℕ := fun a => if h : a ∈ realGeneratorIndices p then n ⟨a,h⟩ else 0
  have get (i : realGeneratorIndices p) : n' i = n i := dif_pos i.property
  let φ := algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
  let f := φ.toMonoidHom.comp (Units.coeHom (𝓞 (maximalRealSubfield K)))
  have hmap := congrArg f hv
  simp only [map_prod, map_pow] at hmap
  simp_rw [show ∀ i, f (A i) = _ from images] at hmap
  have hx := real_cyclotomic_exponents_divisible hp2 prim n' (φ (v : 𝓞 _)) regular
  have heq : (∏ a ∈ realGeneratorIndices p,
      ((∑ t ∈ Finset.range a, prim.toInteger ^ t) *
        ringOfIntegersComplexConj K (∑ t ∈ Finset.range a, prim.toInteger ^ t)) ^ n' a) =
        φ (v : 𝓞 _) ^ p := by
    rw [← Finset.prod_coe_sort]
    simp only [get]
    exact hmap
  exact get j ▸ hx heq j.val j.property

end OMA.CyclotomicLog

namespace OMA.RealIndex
open NumberField NumberField.IsCMField OMA.CyclotomicLog
open scoped NumberField BigOperators

theorem independent : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.H2 := by
  intro p hp hp2 K L inst z m g images regular s e u rel
  classical
  have h2 : 2 < p := by have := hp.out.two_le; omega
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p,rfl,h2⟩
  let prim : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p ℚ K
  let f : realGeneratorIndices p ≃ Fin m :=
    { toFun := fun a => ⟨a.val - 2, by have := Finset.mem_Icc.mp a.property; dsimp [m]; omega⟩
      invFun := fun a => ⟨a.val + 2, Finset.mem_Icc.mpr (by have := a.isLt; dsimp [m] at this; omega)⟩
      left_inv := by intro a; apply Subtype.ext; have := Finset.mem_Icc.mp a.property; dsimp; omega
      right_inv := by intro a; apply Fin.ext; dsimp; omega }
  have hidx (a : realGeneratorIndices p) : (f a).val + 2 = a.val := by
    have := Finset.mem_Icc.mp a.property
    dsimp [f]
    omega
  let η := primitiveTorsionUnit prim
  have hconj : ringOfIntegersComplexConj K prim.toInteger = η.val⁻¹.val :=
    congrArg Units.val (unitsComplexConj_torsion K η)
  have hrec : algebraMap (𝓞 K) K η.val⁻¹.val = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    change algebraMap (𝓞 K) K η.val⁻¹.val * algebraMap (𝓞 K) K η.val.val = 1
    rw [← map_mul]
    simp
  have himg (a : realGeneratorIndices p) :
      algebraMap (𝓞 L) (𝓞 K) ((g (f a)) : 𝓞 L) =
        (∑ j ∈ Finset.range a.val, prim.toInteger ^ j) *
        ringOfIntegersComplexConj K (∑ j ∈ Finset.range a.val, prim.toInteger ^ j) := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
    rw [← IsScalarTower.algebraMap_apply, images, hidx]
    simp only [map_mul, map_sum, map_pow, hconj, hrec]
    rfl
  have reg (k : ℕ) (hk : k ∈ Finset.Icc 2 (p-3)) (heven : Even k) :
      ¬ (p : ℤ) ∣ (bernoulli' k).num := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, hj⟩ := heven
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    convert regular j (by omega) (by omega) using 1
    rw [show k = 2*j by omega]
  let sign : (𝓞 L)ˣ := (-1)^s
  have hsign : sign ^ p = sign := by
    change ((-1 : (𝓞 L)ˣ)^s)^p = _
    rw [← zpow_natCast, zpow_comm, zpow_natCast, (hp.out.odd_of_ne_two hp2).neg_one_pow]
  have rr : (∏ a : realGeneratorIndices p, g (f a) ^ e (f a)) = (sign⁻¹ * u)^p := by
    rw [mul_pow, inv_pow, hsign, rel]
    change _ = sign⁻¹ * (sign * _)
    rw [inv_mul_cancel_left]
    exact f.prod_comp (fun i => g i ^ e i)
  have result := real_generator_integer_relations hp2 prim himg reg (fun i => e (f i)) _ rr
  intro a
  simpa using result (f.symm a)

end OMA.RealIndex

theorem OMA.solution : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1.H2 := OMA.RealIndex.independent
