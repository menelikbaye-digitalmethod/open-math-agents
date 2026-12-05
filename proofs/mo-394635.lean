import OMAStatements.S_mo_394635
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder Complex.SMul

namespace IsotropicQubitExtension

open OMA.S_mo_394635

private abbrev Joint := Matrix QubitsThree QubitsThree ℂ

private noncomputable def onAB : Joint :=
  fun i j ↦ if i.val % 2 = j.val % 2 then bell (Fin.ofNat 4 (i.val / 2)) (Fin.ofNat 4 (j.val / 2)) else 0

private noncomputable def onBC : Joint :=
  fun i j ↦ if i.val / 4 = j.val / 4 then bell (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val) else 0

private abbrev Rows := Matrix (Fin 2) QubitsThree ℂ

private noncomputable def abRows : Rows := fun r i ↦
  if i.val = r.val ∨ i.val = 6 + r.val then 1 else 0

/-- Rows of a rational certificate, paired by complementing all three qubits. -/
private noncomputable def pairedRows (x y z : ℂ) : Rows := fun r i ↦
  let j := if r.val = 0 then i.val else 7 - i.val
  if j = 0 then x else if j = 3 then y else if j = 6 then z else 0

private noncomputable def outsideRows : Rows := fun r i ↦
  if i.val = 2 + 3 * r.val then 1 else 0

private noncomputable def gram (A : Rows) : Joint := Aᴴ * A

private lemma onAB_gram : onAB = (1 / 2 : ℝ) • gram abRows := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_two, onAB, abRows, bell,
      Fin.isValue, Matrix.conjTranspose_apply, Complex.real_smul]

private lemma upper_witness : (3 / 2 : ℝ) • (1 : Joint) - (onAB + onBC) =
    (1 / 2 : ℝ) • gram (pairedRows 1 (-1) (-1)) +
    (3 / 2 : ℝ) • gram outsideRows + (1 / 2 : ℝ) • gram (pairedRows 0 1 (-1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, gram, Matrix.mul_apply, Fin.sum_univ_two, onAB, onBC, pairedRows, outsideRows,
      bell, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul] <;> norm_num

private lemma gram_trace_nonneg (A : Rows) {ρ : Joint} (hρ : ρ.PosSemidef) :
    0 ≤ (gram A * ρ).trace.re := by
  have h := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
  rw [trace_mul_comm (A * ρ) Aᴴ, ← Matrix.mul_assoc] at h
  exact Complex.nonneg_iff.mp h |>.1

private lemma trace_AB (ρ : Joint) :
    (onAB * ρ).trace = (bell * marginalAB ρ).trace := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    onAB, bell, marginalAB, Fin.ofNat, Fin.isValue]
  ring

private lemma trace_BC (ρ : Joint) :
    (onBC * ρ).trace = (bell * marginalBC ρ).trace := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    onBC, bell, marginalBC, Fin.ofNat, Fin.isValue]
  ring

private lemma trace_isotropic (f : ℝ) : (bell * isotropic f).trace = (f : ℂ) := by
  simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, isotropic, bell,
    Complex.real_smul]
  ring

private noncomputable def low : Joint :=
  (1 / 12 : ℝ) • gram (pairedRows 1 (-1) (-1)) + (1 / 4 : ℝ) • gram outsideRows

private noncomputable def high : Joint := (1 / 12 : ℝ) • gram (pairedRows 2 1 1)

private lemma low_pos : low.PosSemidef :=
  ((posSemidef_conjTranspose_mul_self _).smul (by norm_num)).add
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num))

private lemma high_pos : high.PosSemidef :=
  (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

private lemma low_trace : low.trace = 1 := by
  simp [low, gram, pairedRows, outsideRows, trace, Matrix.mul_apply, Fin.sum_univ_eight,
    Fin.sum_univ_two, Fin.isValue, Matrix.conjTranspose_apply, Complex.real_smul]
  norm_num

private lemma high_trace : high.trace = 1 := by
  simp [high, gram, pairedRows, trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two,
    Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul]
  norm_num

private lemma low_AB : marginalAB low = isotropic 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, low, gram, pairedRows, outsideRows, bell, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul, marginalAB, isotropic] <;> norm_num

private lemma low_BC : marginalBC low = isotropic 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, low, gram, pairedRows, outsideRows, bell, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul, marginalBC, isotropic] <;> norm_num

private lemma high_AB : marginalAB high = isotropic (3 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, high, gram, pairedRows, bell, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul,
      marginalAB, isotropic] <;> norm_num

private lemma high_BC : marginalBC high = isotropic (3 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, high, gram, pairedRows, bell, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul,
      marginalBC, isotropic] <;> norm_num

private lemma lower_upper {ρ : Joint} {f : ℝ} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic f) (hB : marginalBC ρ = isotropic f) :
    0 ≤ f ∧ f ≤ 3 / 4 := by
  have hAB : (onAB * ρ).trace = (f : ℂ) := by rw [trace_AB, hA, trace_isotropic]
  have hBC : (onBC * ρ).trace = (f : ℂ) := by rw [trace_BC, hB, trace_isotropic]
  have hlow := gram_trace_nonneg abRows hρ.1
  have h_factor : f = (1 / 2 : ℝ) * (gram abRows * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) onAB_gram
    simpa [Matrix.smul_mul, trace_smul, Complex.smul_re, hAB] using h
  refine ⟨by linarith only [h_factor, hlow], ?_⟩
  have h0 := gram_trace_nonneg (pairedRows 1 (-1) (-1)) hρ.1
  have h_unused := gram_trace_nonneg outsideRows hρ.1
  have h_half := gram_trace_nonneg (pairedRows 0 1 (-1)) hρ.1
  have h_witness :
      (3 / 2 : ℝ) - (f + f) =
        (1 / 2 : ℝ) * (gram (pairedRows 1 (-1) (-1)) * ρ).trace.re +
        (3 / 2 : ℝ) * (gram outsideRows * ρ).trace.re +
        (1 / 2 : ℝ) * (gram (pairedRows 0 1 (-1)) * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) upper_witness
    simpa [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
      hρ.2, hAB, hBC, Complex.sub_re, Complex.add_re, Complex.smul_re] using h
  linarith only [h_witness, h0, h_unused, h_half]

private lemma interpolate (f : ℝ) :
    ((1 - 4 * f / 3 : ℝ) • isotropic 0 + (4 * f / 3 : ℝ) • isotropic (3 / 4)) = isotropic f := by
  simp only [isotropic, smul_add, smul_smul]
  module

private lemma exists_extension {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 3 / 4) :
    ∃ ρ, IsDensity ρ ∧ marginalAB ρ = isotropic f ∧ marginalBC ρ = isotropic f := by
  let t := 4 * f / 3
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hf]
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith only [hf']
  let ρ := (1 - t : ℝ) • low + t • high
  have hA : marginalAB ρ = (1 - t : ℝ) • marginalAB low + t • marginalAB high := by
    ext i j
    simp [ρ, marginalAB, Finset.sum_add_distrib]
  have hB : marginalBC ρ = (1 - t : ℝ) • marginalBC low + t • marginalBC high := by
    ext i j
    simp [ρ, marginalBC, Finset.sum_add_distrib]
  refine ⟨ρ, ⟨(low_pos.smul ht').add (high_pos.smul ht), ?_⟩, ?_, ?_⟩
  · simp [ρ, trace_add, trace_smul, low_trace, high_trace, Complex.real_smul]
  · rw [hA, low_AB, high_AB, interpolate]
  · rw [hB, low_BC, high_BC, interpolate]

open scoped MatrixOrder

private lemma gram_zero_mul (A : Rows) {ρ : Joint} (hρ : ρ.PosSemidef)
    (hz : (gram A * ρ).trace.re = 0) : A * ρ = 0 := by
  let X := CFC.sqrt ρ
  have hX : Xᴴ = X := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  have hXsq : X * X = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (A * ρ * Aᴴ).trace = 0 := by
    have hpos := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
    apply Complex.ext
    · rw [trace_mul_comm (A * ρ) Aᴴ, ← Matrix.mul_assoc]
      exact hz
    · exact (Complex.nonneg_iff.mp hpos).2.symm
  have hprod : (A * X) * (A * X)ᴴ = A * ρ * Aᴴ := by
    rw [Matrix.conjTranspose_mul, hX, ← Matrix.mul_assoc, Matrix.mul_assoc A X X, hXsq]
  have hz' : A * X = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (hprod ▸ htr)
  rw [← hXsq, ← Matrix.mul_assoc, hz', Matrix.zero_mul]

private noncomputable def supportProjector : Joint := (1 / 6 : ℝ) • gram (pairedRows 2 1 1)

private lemma span_partition : (1 : Joint) =
    supportProjector + (1 / 3 : ℝ) • gram (pairedRows 1 (-1) (-1)) +
      gram outsideRows + (1 / 2 : ℝ) • gram (pairedRows 0 1 (-1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, supportProjector, gram, Matrix.mul_apply, Fin.sum_univ_two,
      pairedRows, outsideRows, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat,
      Complex.real_smul] <;> norm_num

private lemma support_at_threshold {ρ : Joint} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic (3 / 4)) (hB : marginalBC ρ = isotropic (3 / 4)) :
    supportProjector * ρ * supportProjector = ρ := by
  have hAB : (onAB * ρ).trace = (3 / 4 : ℂ) := by
    rw [trace_AB, hA, trace_isotropic]
    norm_num
  have hBC : (onBC * ρ).trace = (3 / 4 : ℂ) := by
    rw [trace_BC, hB, trace_isotropic]
    norm_num
  have hu := gram_trace_nonneg (pairedRows 1 (-1) (-1)) hρ.1
  have hv := gram_trace_nonneg outsideRows hρ.1
  have hw := gram_trace_nonneg (pairedRows 0 1 (-1)) hρ.1
  have hsum : (0 : ℝ) =
        (1 / 2 : ℝ) * (gram (pairedRows 1 (-1) (-1)) * ρ).trace.re +
        (3 / 2 : ℝ) * (gram outsideRows * ρ).trace.re +
        (1 / 2 : ℝ) * (gram (pairedRows 0 1 (-1)) * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) upper_witness
    simp [Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, trace_smul,
      hρ.2, hAB, hBC, Complex.sub_re, Complex.add_re] at h
    norm_num at h ⊢
    exact h
  have hz_u := gram_zero_mul (pairedRows 1 (-1) (-1)) hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hz_v := gram_zero_mul outsideRows hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hz_w := gram_zero_mul (pairedRows 0 1 (-1)) hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hs : supportProjector * ρ = ρ := by
    have h := congrArg (fun A : Joint ↦ A * ρ) span_partition
    simpa [Matrix.add_mul, Matrix.smul_mul, gram, Matrix.mul_assoc, hz_u, hz_v, hz_w] using h.symm
  have hself : supportProjectorᴴ = supportProjector :=
    ((posSemidef_conjTranspose_mul_self (pairedRows 2 1 1)).smul
      (show 0 ≤ (1 / 6 : ℝ) by norm_num)).isHermitian.eq
  have hs' : ρ * supportProjector = ρ := by
    simpa only [Matrix.conjTranspose_mul, hself, hρ.1.isHermitian.eq] using
      congrArg (fun A : Joint ↦ Aᴴ) hs
  rw [hs, hs']

private abbrev Compressed := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def recover (C : Compressed) : Joint :=
  (pairedRows 2 1 1)ᴴ * C * (pairedRows 2 1 1)

private lemma recover_entries (C : Compressed) :
    marginalAB (recover C) 1 1 = C 0 0 ∧
    marginalAB (recover C) 2 2 = C 1 1 ∧
    marginalAB (recover C) 0 2 = 2 * C 0 1 ∧
    marginalAB (recover C) 2 0 = 2 * C 1 0 := by
  simp [recover, marginalAB, Matrix.mul_apply, Fin.sum_univ_two,
    pairedRows, Matrix.conjTranspose_apply, map_ofNat, Fin.isValue]
  ring

private lemma recover_high {ρ : Joint} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic (3 / 4)) (hB : marginalBC ρ = isotropic (3 / 4)) :
    ρ = high := by
  let A := pairedRows 2 1 1
  let C : Compressed := (1 / 36 : ℝ) • (A * ρ * Aᴴ)
  have h_repr : ρ = recover C := by
    rw [← support_at_threshold hρ hA hB]
    simp only [supportProjector, gram, recover, C, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    norm_num
  have hvalues := recover_entries C
  rw [← h_repr, hA] at hvalues
  have hdiag₀ := hvalues.1
  have hdiag₁ := hvalues.2.1
  have hoff₀ := hvalues.2.2.1
  have hoff₁ := hvalues.2.2.2
  norm_num [isotropic, bell, Complex.real_smul, Matrix.one_apply] at hdiag₀ hdiag₁ hoff₀ hoff₁
  have hz₀ : C 0 1 = 0 := by
    have h : (0 : ℂ) = 2 * C 0 1 := by simpa [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Fin.isValue] using hoff₀
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hz₁ : C 1 0 = 0 := by
    have h : (0 : ℂ) = 2 * C 1 0 := by simpa [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Fin.isValue] using hoff₁
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hC : C = (1 / 12 : ℝ) • (1 : Compressed) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, ← hdiag₀, ← hdiag₁, hz₀, hz₁]
  rw [h_repr, hC]
  simp [recover, Matrix.mul_smul, Matrix.smul_mul, gram, high]

theorem unique_extension_at_three_quarters :
    ∃! ρ, IsDensity ρ ∧ marginalAB ρ = isotropic (3 / 4) ∧
      marginalBC ρ = isotropic (3 / 4) := by
  exact ⟨high, ⟨⟨high_pos, high_trace⟩, high_AB, high_BC⟩, fun _ h ↦ recover_high h.1 h.2.1 h.2.2⟩

private lemma overlap_agrees (f : ℝ) :
    marginalFirst (isotropic f) = (1 / 2 : ℝ) • 1 ∧
    marginalSecond (isotropic f) = (1 / 2 : ℝ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, marginalFirst, marginalSecond, isotropic, bell,
      Fin.sum_univ_two, Fin.isValue, Complex.real_smul] <;> ring

end IsotropicQubitExtension

open OMA.S_mo_394635 IsotropicQubitExtension in
theorem OMA.solution : type_of% @OMA.S_mo_394635.main := by
  refine ⟨overlap_agrees, ?_, unique_extension_at_three_quarters⟩
  intro f
  constructor
  · rintro ⟨ρ, hρ, hA, hB⟩
    exact lower_upper hρ hA hB
  · rintro ⟨hf, hf'⟩
    exact exists_extension hf hf'
