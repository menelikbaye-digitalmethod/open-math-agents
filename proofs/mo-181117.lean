import OMAStatements.S_mo_181117
import Mathlib

open OMA.S_mo_181117

theorem OMA.solution : type_of% @OMA.S_mo_181117.main := by
  intro G _ _ _
  have hn : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hd : delta G ≠ 0 := by
    unfold delta
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hcoeff (a b c : G) :
      inverseFourier (dualMul (OMA.S_mo_181117.fourier (matrixUnit a)) (OMA.S_mo_181117.fourier (matrixUnit b))) c =
        (delta G / (Fintype.card G : ℂ)) * matrixUnit b (a⁻¹ * c) := by
    unfold inverseFourier dualMul
    rw [Finset.sum_eq_single a]
    · simp only [OMA.S_mo_181117.fourier, matrixUnit]
      field_simp <;> simp
    · intro x _ hx
      simp [OMA.S_mo_181117.fourier, matrixUnit, hx]
    · simp
  constructor
  · intro h
    specialize h 1 1 1
    rw [hcoeff] at h
    simp [comul, matrixUnit] at h
    apply Nat.cast_injective (R := ℂ)
    push_cast
    apply mul_left_cancel₀ hd
    have hh := (div_eq_iff hn).mp h
    simpa using hh.symm
  · intro hc a b c
    rw [hcoeff]
    have hh : a⁻¹ * c = b ↔ a * b = c := by
      rw [inv_mul_eq_iff_eq_mul, eq_comm]
    simp [comul, matrixUnit, hc, hh]
