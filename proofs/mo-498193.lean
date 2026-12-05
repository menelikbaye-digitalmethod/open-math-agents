import OMAStatements.S_mo_498193
import Mathlib

-- Proof: the lower left entry of U1 P U2 is 0 when P = 1 and the product of two diagonal units
-- when P is the swap; conversely an explicit factorisation through the swap when it is a unit.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_498193
open OMA.S_mo_498193 Matrix

lemma diag_units {R : Type} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R)
    (hU : IsUpperUnit U) : IsUnit (U 0 0) ∧ IsUnit (U 1 1) := by
  obtain ⟨hz, hu⟩ := hU
  have hd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hu
  rw [Matrix.det_fin_two, hz 1 0 (by decide), mul_zero, sub_zero] at hd
  exact IsUnit.mul_iff.mp hd

lemma perm_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

theorem solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Matrix (Fin 2) (Fin 2) R), IsUnit M →
    (HasIntegralBruhat M ↔ M 1 0 = 0 ∨ IsUnit (M 1 0)) := by
  intro R _ _ _ M hM
  constructor
  · rintro ⟨U1, U2, σ, h1, h2, rfl⟩
    have d1 := diag_units U1 h1
    have d2 := diag_units U2 h2
    have z1 := h1.1 1 0 (by decide)
    have z2 := h2.1 1 0 (by decide)
    rcases perm_cases σ with rfl | rfl
    · left
      simp [Matrix.mul_apply, Fin.sum_univ_two, z1, z2]
    · right
      have e : (U1 * (Equiv.swap (0 : Fin 2) 1).permMatrix R * U2) 1 0 = U1 1 1 * U2 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix,
          PEquiv.toMatrix_apply, z1]
      rw [e]
      exact d1.2.mul d2.1
  · have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    rintro (h | h)
    · refine ⟨M, 1, 1, ⟨?_, hM⟩, ⟨?_, isUnit_one⟩, by simp⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · intro i j hij
        exact Matrix.one_apply_ne (ne_of_lt hij).symm
    · set ci : R := ((h.unit⁻¹ : Rˣ) : R) with hci_def
      have hci : M 1 0 * ci = 1 := h.mul_val_inv
      have hcu : IsUnit ci := Units.isUnit _
      refine ⟨!![-(M.det * ci), M 0 0 * ci; 0, 1], !![M 1 0, M 1 1; 0, 1],
        Equiv.swap 0 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
        simpa using (hd.mul hcu).neg
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
        simpa using h
      · have hP : (Equiv.swap (0 : Fin 2) 1).permMatrix R = !![0, 1; 1, 0] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
        rw [hP, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.det_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;>
          first
            | ring1
            | linear_combination (-(M 0 0)) * hci
            | linear_combination (M 0 0) * hci
            | linear_combination (-(M 0 1)) * hci

end OMA.P_mo_498193

theorem OMA.solution : type_of% @OMA.S_mo_498193.main := OMA.P_mo_498193.solution
