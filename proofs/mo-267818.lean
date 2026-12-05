import OMAStatements.S_mo_267818
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Disproof of the nearest-neighbor infrared quadratic bound

The five-cycle Green kernel vanishes on edges. The zero-mean vector
(1,1,-1,-1,0) gives a positive value on the correlation edge form and
zero on the proposed right side. The chosen high temperature gives the
scalar Fourier bound by an absolute estimate. Exact rational Gibbs
weights follow from exp(log(101/100)) = 101/100.

Question: Kernel.
Source: https://mathoverflow.net/questions/267818
Formalization: Maurizio Parton with Codex.
-/

open Finset
open scoped BigOperators

namespace InfraredFiveCycle

abbrev Vertex := ZMod 5
abbrev Spin := Vertex → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def energy (s : Spin) : ℤ := ∑ x : Vertex, sign (s x) * sign (s (x + 1))

def weight (s : Spin) : ℚ := (101 / 100) ^ energy s

def partition : ℚ := ∑ s : Spin, weight s

def correlation (x y : Vertex) : ℚ :=
  (∑ s : Spin, (sign (s x) * sign (s y) : ℤ) * weight s) / partition

def adjacent (x y : Vertex) : Prop := y = x + 1 ∨ x = y + 1

instance (x y : Vertex) : Decidable (adjacent x y) :=
  inferInstanceAs (Decidable (y = x + 1 ∨ x = y + 1))

def witness (x : Vertex) : ℚ :=
  if x.val < 2 then 1 else if x.val < 4 then -1 else 0

theorem adjacent_correlation_pos : 0 < correlation 0 1 := by decide +kernel

theorem abs_correlation_le_one : ∀ x y, |correlation x y| ≤ 1 := by decide +kernel

theorem correlation_adjacent : ∀ x y, adjacent x y → correlation x y = correlation 0 1 := by
  decide +kernel

theorem witness_mean_zero : (∑ x : Vertex, witness x) = 0 := by decide +kernel

theorem witness_edge_sum : (∑ x : Vertex, ∑ y : Vertex,
    if adjacent x y then witness x * witness y else 0) = 2 := by decide +kernel

end InfraredFiveCycle

open Finset AddChar
open scoped BigOperators ComplexConjugate

namespace InfraredFiveCycle

abbrev Site := ZMod 5

noncomputable def phase (p x : Site) : ℂ := ZMod.stdAddChar (p * x)

noncomputable def eigenvalue (p : Site) : ℝ := 2 - 2 * (phase p 1).re

theorem phase_zero (x : Site) : phase 0 x = 1 := by
  simp [phase, map_zero_eq_one]

theorem phase_add (p x y : Site) : phase p (x + y) = phase p x * phase p y := by
  simp only [phase, mul_add, map_add_eq_mul]

theorem phase_neg (p x : Site) : phase p (-x) = conj (phase p x) := by
  simp only [phase, mul_neg, ZMod.stdAddChar_apply, map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem phase_norm (p x : Site) : ‖phase p x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phase_energy (p : Site) : (eigenvalue p : ℂ) = 2 - phase p 1 - phase p (-1) := by
  rw [phase_neg]
  apply Complex.ext <;> simp [eigenvalue] <;> ring

theorem eigenvalue_zero : eigenvalue 0 = 0 := by
  simp [eigenvalue, phase_zero]

theorem eigenvalue_pos (p : Site) (hp : p ≠ 0) : 0 < eigenvalue p := by
  have hre : (phase p 1).re ≤ 1 := (Complex.re_le_norm _).trans_eq (phase_norm p 1)
  have hne : (phase p 1).re ≠ 1 := by
    intro h
    have hi := Complex.sq_norm_sub_sq_re (phase p 1)
    rw [phase_norm, h] at hi
    have him : (phase p 1).im = 0 := by nlinarith
    have heq : phase p 1 = 1 := Complex.ext (by simpa using h) (by simpa using him)
    apply hp
    apply ZMod.injective_stdAddChar (N := 5)
    simpa [phase, map_zero_eq_one] using heq
  unfold eigenvalue
  linarith [lt_of_le_of_ne hre hne]

theorem eigenvalue_le_four (p : Site) : eigenvalue p ≤ 4 := by
  have h := (Complex.abs_re_le_norm (phase p 1)).trans_eq (phase_norm p 1)
  unfold eigenvalue
  linarith [(abs_le.mp h).1]

theorem sum_phase_frequency (x : Site) : (∑ p : Site, phase p x) = if x = 0 then 5 else 0 := by
  by_cases hx : x = 0
  · simp [hx, phase, map_zero_eq_one, ZMod.card]
  · simp only [hx, if_false, phase, mul_comm _ x]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 5 hx)

theorem sum_phase_site (p : Site) : (∑ x : Site, phase p x) = if p = 0 then 5 else 0 := by
  simpa only [phase, mul_comm] using sum_phase_frequency p

noncomputable def spectralGreen (x : Site) : ℂ :=
  (∑ p : Site, phase p x / (eigenvalue p : ℂ)) / 5

theorem spectralGreen_mean : (∑ x : Site, spectralGreen x) = 0 := by
  unfold spectralGreen
  rw [← sum_div, sum_comm]
  simp only [← sum_div, sum_phase_site]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro p hp
  by_cases h : p = 0
  · simp [h, eigenvalue_zero]
  · simp [h]

theorem spectralGreen_poisson (x : Site) :
    2 * spectralGreen x - spectralGreen (x + 1) - spectralGreen (x - 1) =
      (if x = 0 then 1 else 0) - 1 / 5 := by
  have hterm (p : Site) :
      2 * (phase p x / (eigenvalue p : ℂ)) - phase p (x + 1) / (eigenvalue p : ℂ) -
        phase p (x - 1) / (eigenvalue p : ℂ) = phase p x - (if p = 0 then 1 else 0) := by
    by_cases hp : p = 0
    · simp [hp, eigenvalue_zero, phase_zero]
    · have hE : (eigenvalue p : ℂ) ≠ 0 := by exact_mod_cast (eigenvalue_pos p hp).ne'
      calc
        _ = phase p x * ((2 - phase p 1 - phase p (-1)) / (eigenvalue p : ℂ)) := by
          rw [sub_eq_add_neg x 1, phase_add, phase_add]
          ring
        _ = _ := by rw [← phase_energy, div_self hE, mul_one, if_neg hp, sub_zero]
  unfold spectralGreen
  have hcombine :
      2 * ((∑ p : Site, phase p x / (eigenvalue p : ℂ)) / 5) -
        (∑ p : Site, phase p (x + 1) / (eigenvalue p : ℂ)) / 5 -
        (∑ p : Site, phase p (x - 1) / (eigenvalue p : ℂ)) / 5 =
      (∑ p : Site, (2 * (phase p x / (eigenvalue p : ℂ)) -
        phase p (x + 1) / (eigenvalue p : ℂ) - phase p (x - 1) / (eigenvalue p : ℂ))) / 5 := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    ring
  rw [hcombine]
  simp_rw [hterm]
  rw [sum_sub_distrib, sum_phase_frequency, Fintype.sum_ite_eq']
  by_cases h : x = 0 <;> simp [h] <;> ring

private theorem sum_five_sites (f : Site → ℂ) :
    (∑ x : Site, f x) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  let e := (ZMod.finEquiv 5).toEquiv
  calc
    (∑ x : Site, f x) = ∑ x : Fin 5, f (e x) := (e.sum_comp f).symm
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl

theorem spectralGreen_at_one : spectralGreen 1 = 0 := by
  have hm := spectralGreen_mean
  rw [sum_five_sites] at hm
  have h1 := spectralGreen_poisson 1
  have h3 := spectralGreen_poisson 3
  have h4 := spectralGreen_poisson 4
  simp only [show (1 : Site) ≠ 0 by decide, if_false, zero_sub] at h1
  simp only [show (3 : Site) ≠ 0 by decide, if_false, zero_sub] at h3
  simp only [show (4 : Site) ≠ 0 by decide, if_false, zero_sub] at h4
  change 2 * spectralGreen 1 - spectralGreen 2 - spectralGreen 0 = -(1 / 5) at h1
  change 2 * spectralGreen 3 - spectralGreen 4 - spectralGreen 2 = -(1 / 5) at h3
  change 2 * spectralGreen 4 - spectralGreen 0 - spectralGreen 3 = -(1 / 5) at h4
  linear_combination hm / 5 + 2 * h1 / 5 - h3 / 5 - h4 / 5

theorem spectralGreen_at_four : spectralGreen 4 = 0 := by
  have hm := spectralGreen_mean
  rw [sum_five_sites] at hm
  have h1 := spectralGreen_poisson 1
  have h2 := spectralGreen_poisson 2
  have h4 := spectralGreen_poisson 4
  simp only [show (1 : Site) ≠ 0 by decide, if_false, zero_sub] at h1
  simp only [show (2 : Site) ≠ 0 by decide, if_false, zero_sub] at h2
  simp only [show (4 : Site) ≠ 0 by decide, if_false, zero_sub] at h4
  change 2 * spectralGreen 1 - spectralGreen 2 - spectralGreen 0 = -(1 / 5) at h1
  change 2 * spectralGreen 2 - spectralGreen 3 - spectralGreen 1 = -(1 / 5) at h2
  change 2 * spectralGreen 4 - spectralGreen 0 - spectralGreen 3 = -(1 / 5) at h4
  linear_combination hm / 5 + 2 * h4 / 5 - h1 / 5 - h2 / 5

end InfraredFiveCycle

open Finset
open scoped BigOperators ComplexConjugate

namespace InfraredFiveCycle

open OMA.S_mo_267818 in
abbrev FiveTorus := Torus 1 5

abbrev toSite : FiveTorus ≃ Site := Equiv.funUnique (Fin 1) Site

abbrev toSpin : OMA.S_mo_267818.Spins 1 5 ≃ Spin := toSite.arrowCongr (Equiv.refl Bool)

@[simp] theorem toSite_apply (x : FiveTorus) : toSite x = x 0 := rfl

@[simp] theorem fromSite_apply (x : Site) (i : Fin 1) : toSite.symm x i = x := rfl

@[simp] theorem fromSite_zero : toSite.symm (0 : Site) = 0 := rfl

@[simp] theorem fromSite_sub (x y : Site) : toSite.symm (x - y) = toSite.symm x - toSite.symm y := rfl

@[simp] theorem fromSpin_apply (s : Spin) (x : FiveTorus) : toSpin.symm s x = s (toSite x) := rfl

theorem sum_sites {R : Type*} [AddCommMonoid R] (f : FiveTorus → R) :
    ∑ x : FiveTorus, f x = ∑ x : Site, f (toSite.symm x) :=
  Fintype.sum_equiv toSite f _ fun x => by rw [toSite.symm_apply_apply]

theorem sum_spins {R : Type*} [AddCommMonoid R] (f : OMA.S_mo_267818.Spins 1 5 → R) :
    ∑ s : OMA.S_mo_267818.Spins 1 5, f s = ∑ s : Spin, f (toSpin.symm s) :=
  Fintype.sum_equiv toSpin f _ fun s => by rw [toSpin.symm_apply_apply]

theorem adjacent_fromSite (x y : Site) : OMA.S_mo_267818.adjacent (toSite.symm x) (toSite.symm y) ↔
    adjacent x y := by
  have hleft : toSite.symm y = toSite.symm x + OMA.S_mo_267818.axis 0 ↔ y = x + 1 := by
    constructor
    · intro h
      simpa [OMA.S_mo_267818.axis] using congrFun h 0
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi, OMA.S_mo_267818.axis] using h
  have hright : toSite.symm x = toSite.symm y + OMA.S_mo_267818.axis 0 ↔ x = y + 1 := by
    constructor
    · intro h
      simpa [OMA.S_mo_267818.axis] using congrFun h 0
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi, OMA.S_mo_267818.axis] using h
  constructor
  · rintro ⟨_, i, h⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h.imp hleft.mp hright.mp
  · intro h
    refine ⟨?_, 0, h.imp hleft.mpr hright.mpr⟩
    intro hxy
    have heq : x = y := toSite.symm.injective hxy
    subst y
    have hno : x ≠ x + 1 := by
      intro he
      exact (by decide : (1 : Site) ≠ 0)
        (add_left_cancel (show x + 1 = x + 0 from by simpa using he.symm))
    exact h.elim hno hno

theorem sum_adjacent {R : Type*} [AddCommMonoid R] (x : Site) (f : Site → R) :
    (∑ y : Site, if adjacent x y then f y else 0) = f (x + 1) + f (x - 1) := by
  have hne : x + 1 ≠ x - 1 := by
    intro he
    exact (by decide : (1 : Site) ≠ -1) (add_left_cancel (by simpa only [sub_eq_add_neg] using he))
  have hterm (y : Site) : (if adjacent x y then f y else 0) =
      (if y = x + 1 then f y else 0) + (if y = x - 1 then f y else 0) := by
    have hadj : adjacent x y ↔ y = x + 1 ∨ y = x - 1 := by
      unfold adjacent
      rw [show x = y + 1 ↔ y = x - 1 by rw [eq_sub_iff_add_eq, eq_comm]]
    by_cases h₁ : y = x + 1
    · have h₂ : y ≠ x - 1 := h₁.trans_ne hne
      rw [if_pos (hadj.mpr (Or.inl h₁)), if_pos h₁, if_neg h₂, add_zero]
    · by_cases h₂ : y = x - 1
      · rw [if_pos (hadj.mpr (Or.inr h₂)), if_neg h₁, if_pos h₂, zero_add]
      · rw [if_neg (fun h => (hadj.mp h).elim h₁ h₂), if_neg h₁, if_neg h₂, add_zero]
  simp_rw [hterm]
  rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

theorem totalInteraction_fromSpin (s : Spin) :
    OMA.S_mo_267818.totalInteraction (toSpin.symm s) = (energy s : ℝ) := by
  classical
  have hs : (∑ x : Site, sign (s x) * sign (s (x - 1))) =
      ∑ x : Site, sign (s x) * sign (s (x + 1)) := by
    apply Fintype.sum_equiv (Equiv.addRight (-1 : Site))
    intro x
    simp [sub_eq_add_neg, add_assoc, mul_comm]
  unfold OMA.S_mo_267818.totalInteraction energy
  rw [sum_sites]
  simp_rw [sum_sites, adjacent_fromSite, fromSpin_apply, toSite.apply_symm_apply,
    show OMA.S_mo_267818.sign = sign from rfl, sum_adjacent, sum_add_distrib]
  push_cast at hs ⊢
  rw [show (∑ x : Site, (sign (s x) : ℝ) * (sign (s (x - 1)) : ℝ)) =
      ∑ x : Site, (sign (s x) : ℝ) * (sign (s (x + 1)) : ℝ) by exact_mod_cast hs]
  ring

noncomputable def testBeta : ℝ := Real.log (101 / 100)

theorem testBeta_pos : 0 < testBeta := Real.log_pos (by norm_num)

theorem testBeta_le : testBeta ≤ 1 / 100 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)
  unfold testBeta
  linarith

theorem weight_fromSpin (s : Spin) :
    OMA.S_mo_267818.weight 1 testBeta (toSpin.symm s) = (weight s : ℝ) := by
  unfold OMA.S_mo_267818.weight weight testBeta
  rw [mul_one, totalInteraction_fromSpin, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 101 / 100),
    Real.rpow_intCast]
  push_cast
  rfl

theorem correlation_fromSite (x y : Site) :
    OMA.S_mo_267818.correlation 1 testBeta (toSite.symm x) (toSite.symm y) =
      (correlation x y : ℝ) := by
  unfold OMA.S_mo_267818.correlation correlation partition
  simp_rw [sum_spins, weight_fromSpin, fromSpin_apply, toSite.apply_symm_apply,
    show OMA.S_mo_267818.sign = sign from rfl]
  push_cast
  rfl

theorem character_fromSite (p x : Site) :
    OMA.S_mo_267818.character (toSite.symm p) (toSite.symm x) = phase p x := by
  simp [OMA.S_mo_267818.character, phase]

theorem energy_fromSite (p : Site) : OMA.S_mo_267818.energy 1 (toSite.symm p) = eigenvalue p := by
  unfold OMA.S_mo_267818.energy eigenvalue
  rw [one_mul, sum_sites]
  have h_adj (z : Site) : OMA.S_mo_267818.adjacent 0 (toSite.symm z) ↔ adjacent 0 z :=
    adjacent_fromSite 0 z
  simp_rw [h_adj, character_fromSite]
  rw [sum_adjacent]
  simp [phase_neg]
  ring

theorem green_fromSite (x y : Site) :
    OMA.S_mo_267818.green 1 (toSite.symm x) (toSite.symm y) = spectralGreen (x - y) := by
  unfold OMA.S_mo_267818.green spectralGreen
  rw [sum_sites]
  simp only [← fromSite_sub, character_fromSite, energy_fromSite, pow_one]
  norm_num

theorem fourierBound_five : OMA.S_mo_267818.fourierBound (d := 1) (L := 5) 1 testBeta := by
  intro p hp
  let j := toSite p
  have hj : j ≠ 0 := fun h => hp (toSite.injective h)
  have he : p = toSite.symm j := (toSite.symm_apply_apply p).symm
  rw [he, sum_sites, energy_fromSite]
  simp_rw [← fromSite_zero, character_fromSite, correlation_fromSite]
  have hnorm (x : Site) : ‖phase j x * ((correlation 0 x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast abs_correlation_le_one 0 x
  have hleft : (∑ x : Site, phase j x * ((correlation 0 x : ℝ) : ℂ)).re ≤ 5 :=
    calc
      _ ≤ ‖∑ x : Site, phase j x * ((correlation 0 x : ℝ) : ℂ)‖ := Complex.re_le_norm _
      _ ≤ ∑ x : Site, ‖phase j x * ((correlation 0 x : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Site, (1 : ℝ) := sum_le_sum fun x _ => hnorm x
      _ = 5 := by simp [ZMod.card]
  refine hleft.trans ?_
  have hprod : 0 < 2 * testBeta * eigenvalue j :=
    mul_pos (mul_pos (by norm_num) testBeta_pos) (eigenvalue_pos j hj)
  rw [le_div_iff₀ hprod]
  nlinarith [mul_le_mul_of_nonneg_left (eigenvalue_le_four j) testBeta_pos.le, testBeta_le]

noncomputable def witnessOnTorus (x : FiveTorus) : ℂ := ((witness (toSite x) : ℝ) : ℂ)

theorem green_edge_zero (x y : Site) (h : adjacent x y) : spectralGreen (x-y) = 0 := by
  rcases h with hy | hx
  · have hd : x - (x + 1) = 4 := by
      calc
        x - (x + 1) = -1 := by abel
        _ = 4 := by decide
    rw [hy, hd]
    exact spectralGreen_at_four
  · simpa [hx] using spectralGreen_at_one

theorem neighborBound_fails : ¬ OMA.S_mo_267818.neighborBound (d := 1) (L := 5) 1 testBeta := by
  intro h
  have ht := h witnessOnTorus
  have hmean : (∑ x : FiveTorus, witnessOnTorus x) = 0 := by
    rw [sum_sites]
    simp only [witnessOnTorus, toSite.apply_symm_apply]
    exact_mod_cast witness_mean_zero
  rw [hmean, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul, add_zero] at ht
  have hr : OMA.S_mo_267818.edgeForm (OMA.S_mo_267818.green 1) witnessOnTorus = 0 := by
    unfold OMA.S_mo_267818.edgeForm
    rw [sum_sites]
    simp_rw [sum_sites, adjacent_fromSite, green_fromSite]
    have hz (x y : Site) : (if adjacent x y then witnessOnTorus (toSite.symm x) *
        conj (witnessOnTorus (toSite.symm y)) * spectralGreen (x - y) else 0) = 0 := by
      by_cases hxy : adjacent x y
      · simp [hxy, green_edge_zero x y hxy]
      · simp [hxy]
    simp_rw [hz, sum_const_zero, Complex.zero_re]
  rw [hr, mul_zero] at ht
  have hl : OMA.S_mo_267818.edgeForm (fun x y =>
      (OMA.S_mo_267818.correlation 1 testBeta x y : ℂ)) witnessOnTorus =
        2 * (correlation 0 1 : ℝ) := by
    unfold OMA.S_mo_267818.edgeForm
    rw [sum_sites]
    simp_rw [sum_sites, adjacent_fromSite, correlation_fromSite, witnessOnTorus, toSite.apply_symm_apply,
      Complex.re_sum, apply_ite Complex.re, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.zero_re]
    have hrq (x y : Site) : (if adjacent x y then (witness x : ℝ) * (witness y : ℝ) *
        (correlation x y : ℝ) else 0) =
        (if adjacent x y then (witness x : ℝ) * (witness y : ℝ) else 0) * (correlation 0 1 : ℝ) := by
      by_cases hxy : adjacent x y
      · simp [hxy, correlation_adjacent x y hxy]
      · simp [hxy]
    simp_rw [hrq, ← sum_mul]
    congr 1
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) witness_edge_sum
    simpa only [Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, Rat.cast_ofNat,
      Rat.cast_mul]
      using hcast
  rw [hl] at ht
  have hpos : (0 : ℝ) < correlation 0 1 := by exact_mod_cast adjacent_correlation_pos
  linarith

end InfraredFiveCycle

open InfraredFiveCycle in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267818.main) := by
  intro h
  exact neighborBound_fails ((h 1 5 (by decide) 1 testBeta (by norm_num) testBeta_pos).mp fourierBound_five)
