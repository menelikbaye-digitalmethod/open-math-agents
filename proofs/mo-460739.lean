import OMAStatements.S_mo_460739
import Mathlib

open NumberField AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_460739.main := by
  intro K _ _
  dsimp only
  constructor
  · have hd : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
    have hw : 0 < (Units.torsionOrder K : ℝ) := by exact_mod_cast Units.torsionOrder_pos K
    have hs : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 hd)
    have hh : 0 < (2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
        (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K := by positivity
    convert tendsto_sub_one_mul_dedekindZeta_nhdsGT K using 2
    congr 1
    unfold dedekindZeta_residue
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos hw hs) hh), inv_div]
    ring
  · intro k _
    constructor
    intro phi
    let f : k →+* RingOfIntegers K := (Scheme.Spec.preimage phi).unop.hom
    have h : IsUnit (2 : RingOfIntegers K) := by
      have he : f (2 : k) = 2 := map_ofNat f 2
      rw [← he]
      apply IsUnit.map f
      apply isUnit_iff_ne_zero.mpr
      intro hz
      have hz' := congrArg f hz
      rw [he, map_zero] at hz'
      exact (by norm_num : (2 : RingOfIntegers K) ≠ 0) hz'
    have hn := h.map (Algebra.norm ℤ : RingOfIntegers K →* ℤ)
    change IsUnit ((Algebra.norm ℤ) ((↑(2 : ℕ)) : RingOfIntegers K)) at hn
    rw [Algebra.norm_natCast] at hn
    have hp : 0 < Module.finrank ℤ (RingOfIntegers K) := Module.finrank_pos
    have hge : (2 : ℤ) ≤ (2 : ℤ) ^ Module.finrank ℤ (RingOfIntegers K) := by
      simpa using (pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hp)
    rw [Int.isUnit_iff] at hn
    rcases hn with hn | hn <;> norm_num at hn <;> omega
