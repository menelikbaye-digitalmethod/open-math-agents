import OMAStatements.S_oeis_a073133
import Mathlib

open OMA.S_oeis_a073133

open PowerSeries

theorem a073133_cc (A : ℚ⟦X⟧) (z : ℤ) : constantCoeff (1 - (z : ℚ⟦X⟧) * X * A) ≠ 0 := by
  simp

theorem a073133_cc2 (B : ℚ⟦X⟧) : constantCoeff (1 - X * B) ≠ 0 := by simp

theorem a073133_cc3 (B : ℚ⟦X⟧) : constantCoeff (1 + X * B) ≠ 0 := by simp

theorem a073133_inv (A : ℚ⟦X⟧) (z : ℤ) :
    invert (A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹) = A * (1 - ((z + 1 : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  set B := A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹ with hB
  have hB' : B * (1 - (z : ℚ⟦X⟧) * X * A) = A := (eq_mul_inv_iff_mul_eq (a073133_cc A z)).1 hB
  unfold invert
  rw [eq_mul_inv_iff_mul_eq (a073133_cc A (z + 1))]
  have key : (1 - ((z + 1 : ℤ) : ℚ⟦X⟧) * X * A) = (1 - X * B) * (1 - (z : ℚ⟦X⟧) * X * A) := by
    have : X * B * (1 - (z : ℚ⟦X⟧) * X * A) = X * A := by rw [mul_assoc, hB']
    push_cast
    linear_combination this
  rw [key, ← mul_assoc, mul_assoc B, PowerSeries.inv_mul_cancel _ (a073133_cc2 B), mul_one, hB']

theorem a073133_invi (A : ℚ⟦X⟧) (z : ℤ) :
    inverti (A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹) = A * (1 - ((z - 1 : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  set B := A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹ with hB
  have hB' : B * (1 - (z : ℚ⟦X⟧) * X * A) = A := (eq_mul_inv_iff_mul_eq (a073133_cc A z)).1 hB
  unfold inverti
  rw [eq_mul_inv_iff_mul_eq (a073133_cc A (z - 1))]
  have key : (1 - ((z - 1 : ℤ) : ℚ⟦X⟧) * X * A) = (1 + X * B) * (1 - (z : ℚ⟦X⟧) * X * A) := by
    have : X * B * (1 - (z : ℚ⟦X⟧) * X * A) = X * A := by rw [mul_assoc, hB']
    push_cast
    linear_combination -this
  rw [key, ← mul_assoc, mul_assoc B, PowerSeries.inv_mul_cancel _ (a073133_cc3 B), mul_one, hB']

theorem a073133_it (A : ℚ⟦X⟧) (z : ℤ) (n : ℕ) :
    invert^[n] (A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹) = A * (1 - ((z + n : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, a073133_inv]
    push_cast; ring_nf

theorem a073133_iti (A : ℚ⟦X⟧) (z : ℤ) (n : ℕ) :
    inverti^[n] (A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹) = A * (1 - ((z - n : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, a073133_invi]
    push_cast; ring_nf

theorem a073133_G0 (A : ℚ⟦X⟧) : A = A * (1 - ((0 : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (a073133_cc A 0)]
  simp

theorem a073133_resc (A : ℚ⟦X⟧) (hA : rescale (-1 : ℚ) A = A) (z : ℤ) :
    rescale (-1 : ℚ) (A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹) = A * (1 - ((-z : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
  have hB : A * (1 - (z : ℚ⟦X⟧) * X * A)⁻¹ * (1 - (z : ℚ⟦X⟧) * X * A) = A :=
    (eq_mul_inv_iff_mul_eq (a073133_cc A z)).1 rfl
  rw [eq_mul_inv_iff_mul_eq (a073133_cc A (-z))]
  have := congrArg (rescale (-1 : ℚ)) hB
  simp only [map_mul, map_sub, map_one, map_intCast, rescale_neg_one_X, hA] at this ⊢
  push_cast
  linear_combination this

theorem OMA.solution : type_of% @OMA.S_oeis_a073133.main := by
  intro a _ hodd _ n
  set A := mk a with hAdef
  have hA : rescale (-1 : ℚ) A = A := by
    ext k
    rw [coeff_rescale, hAdef, coeff_mk]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, pow_mul]; simp
    · rw [hodd j]; simp
  have e1 : invert^[n] A = A * (1 - ((n : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
    conv_lhs => rw [a073133_G0 A]
    rw [a073133_it]; simp
  have e2 : inverti^[n] A = A * (1 - ((-n : ℤ) : ℚ⟦X⟧) * X * A)⁻¹ := by
    conv_lhs => rw [a073133_G0 A]
    rw [a073133_iti]; simp
  refine ⟨fun k => ?_, ?_⟩
  · rw [e1, e2, ← a073133_resc A hA, coeff_rescale]
  · rw [e2, e1, a073133_it]
    congr 4
    push_cast; ring
