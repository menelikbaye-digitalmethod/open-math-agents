import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1
import Mathlib

/-! The odd-prime modular equations are due to Nicolas and Serre, Théorème 3.1,
<https://doi.org/10.1016/j.crma.2012.03.013>. Their Δ is the formal odd-square
series. The Eisenstein coefficients are from Ono and Swaminathan, §4.2,
<https://arxiv.org/html/2509.09553v4#S4.SS2>. The registered parent and its
power-series Frobenius calculation are due to @justusklocke-cloud (PR 18755).
Reducing a monic equation after a positive dilation preserves its leading coefficient.
The finite sum then descends through an Artin–Schreier equation. -/

open Finset Polynomial
open scoped LaurentSeries

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1

/-- The mod-two modular equation for an odd prime dilation of the odd-square
series, in the form proved by Nicolas and Serre in Theorem 3.1. -/
def H1 : Prop := by
  classical
  let J : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  exact ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval J).toRingHom (J.expand p hp.ne_zero) = 0

/-- The divisor sum obeys an Artin–Schreier equation whose right side is the
odd-square series. -/
def H2 : Prop := by
  classical
  let S : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)
  let J : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  exact S^2 + S = J

theorem algebraic_of_square_add {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (h : IsAlgebraic K (x^2 + x)) : IsAlgebraic K x := by
  let P : K[X] := X^2 + X
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have monic : P.Monic := monic_X_pow_add (by simp)
  apply IsAlgebraic.of_aeval P (by rw [hdeg]; decide)
  · rw [monic.leadingCoeff]
    exact one_mem _
  · simpa [P] using h

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1.H2 := by
  classical
  let sigmaSeries : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)
  let oddTheta : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  let eisenstein (D : ℕ) : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    ∑ d ∈ D.divisors, if d ∣ n then
      (∑ m ∈ (n/d).divisors, (m : ZMod 2)) +
        (if 3 ∣ n/d then ∑ m ∈ (n/d/3).divisors, (m : ZMod 2) else 0)
    else 0
  let thetaField := IntermediateField.adjoin (ZMod 2) {(oddTheta : (ZMod 2)⸨X⸩)}
  intro equations arithmetic D _ _ _
  change IsAlgebraic thetaField ((eisenstein D : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)
  have algebraic_dilation_step (m p : ℕ) (hm : m ≠ 0) (hp : p ≠ 0)
      (P : Polynomial (Polynomial (ZMod 2))) (monic : P.Monic)
      (root : P.eval₂ (Polynomial.aeval oddTheta).toRingHom (oddTheta.expand p hp) = 0)
      (known : IsAlgebraic thetaField ((oddTheta.expand m hm : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)) :
      IsAlgebraic thetaField ((oddTheta.expand (m*p) (Nat.mul_ne_zero hm hp) :
        PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) := by
    let A := algebraicClosure thetaField ((ZMod 2)⸨X⸩)
    let h := (algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)).comp
      (PowerSeries.expand m hm (R := ZMod 2)).toRingHom
    let x : A := ⟨h oddTheta, mem_algebraicClosure_iff.mpr known⟩
    let f := (algebraMap thetaField A).comp (algebraMap (ZMod 2) thetaField)
    let g := Polynomial.eval₂RingHom f x
    have coeff_eq : (algebraMap A ((ZMod 2)⸨X⸩)).comp g =
        h.comp (Polynomial.aeval oddTheta).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c
        change (algebraMap A _) (Polynomial.eval₂ f x (Polynomial.C c)) =
          h (Polynomial.aeval oddTheta (Polynomial.C c))
        rw [Polynomial.eval₂_C, Polynomial.aeval_C]
        fin_cases c
        · change (algebraMap A _) (f 0) = h (algebraMap _ _ 0)
          simp
        · change (algebraMap A _) (f 1) = h (algebraMap _ _ 1)
          simp
      · simp [g, x]
    have integral : IsIntegral A (h (oddTheta.expand p hp)) := by
      refine ⟨P.map g, monic.map _, ?_⟩
      rw [eval₂_map, coeff_eq, ← hom_eval₂, root, map_zero]
    rw [PowerSeries.expand_mul]
    exact integral.isAlgebraic.restrictScalars thetaField
  have theta_expansions_of_prime_equations (equations : H1)
      (m : ℕ) (hm : m ≠ 0) :
      IsAlgebraic thetaField
        ((oddTheta.expand m hm : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) := by
    classical
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases one : m = 1
      · subst m
        rw [PowerSeries.expand_one_apply]
        exact isAlgebraic_algebraMap
          (⟨oddTheta, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : thetaField)
      obtain ⟨p, hp, d, rfl⟩ := Nat.ne_one_iff_exists_prime_dvd.mp one
      have hd : d ≠ 0 := right_ne_zero_of_mul hm
      have smaller : d < p*d := by
        have := Nat.mul_le_mul_right d hp.two_le
        omega
      have known := ih d smaller hd
      by_cases two : p = 2
      · subst p
        have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := oddTheta.expand d hd)
        rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
        rw [PowerSeries.expand_mul 2 (by decide) d hd]
        change IsAlgebraic thetaField
          ((algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)) ((oddTheta.expand d hd).expand 2 (by decide)))
        rw [show (oddTheta.expand d hd).expand 2 (by decide) = (oddTheta.expand d hd)^2 from sq, map_pow]
        exact (known.isIntegral.pow 2).isAlgebraic
      · obtain ⟨P, monic, root⟩ := equations p hp two
        simpa only [Nat.mul_comm d p] using algebraic_dilation_step d p hd hp.ne_zero P monic root known
  have theta_alg := theta_expansions_of_prime_equations equations
  have sigma_eq : sigmaSeries^2 + sigmaSeries = oddTheta := arithmetic
  let inc := algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)
  let S := sigmaSeries
  have sigma_alg (m : ℕ) (hm : m ≠ 0) : IsAlgebraic thetaField (inc (S.expand m hm)) := by
    apply algebraic_of_square_add
    have ht := congrArg (fun f : PowerSeries (ZMod 2) => inc (f.expand m hm)) sigma_eq
    change IsAlgebraic thetaField (inc (sigmaSeries.expand m hm)^2 + inc (sigmaSeries.expand m hm))
    simp only [map_add, map_pow] at ht
    rw [ht]
    exact theta_alg m hm
  let B (d : ℕ) : PowerSeries (ZMod 2) := if hd : d ≠ 0 then
    (S + S.expand 3 (by decide)).expand d hd else 0
  have heq : eisenstein D = ∑ d ∈ D.divisors, B d := by
    apply PowerSeries.ext
    intro n
    rw [map_sum]
    simp only [eisenstein, PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    by_cases hdn : d ∣ n <;>
      simp [B, hd0, PowerSeries.coeff_expand, S, sigmaSeries, hdn]
  change IsAlgebraic thetaField (inc (eisenstein D))
  rw [heq, map_sum, ← mem_algebraicClosure_iff]
  apply (algebraicClosure thetaField ((ZMod 2)⸨X⸩)).sum_mem
  intro d hd
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  simp only [B, dif_pos hd0, map_add]
  apply add_mem
  · exact mem_algebraicClosure_iff.mpr (sigma_alg d hd0)
  · rw [← PowerSeries.expand_mul]
    exact mem_algebraicClosure_iff.mpr (sigma_alg _ (Nat.mul_ne_zero hd0 (by decide)))

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
