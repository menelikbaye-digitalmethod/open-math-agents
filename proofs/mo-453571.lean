import OMAStatements.S_mo_453571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453571.main := by
  intro k _
  let d : Derivation k (Polynomial k) (Polynomial k) :=
    { Polynomial.derivative with
      map_one_eq_zero' := by simp
      leibniz' := by intro a b; simp [Polynomial.derivative_mul, smul_eq_mul, mul_comm, add_comm] }
  have dx : d Polynomial.X = 1 := Polynomial.derivative_X
  have dc (c : k) : d (algebraMap k (Polynomial k) c) = 0 := by
    exact DFunLike.congr_fun (by rfl : d = d) _ |>.trans (by simp [d, Polynomial.algebraMap_apply])
  constructor
  · rintro ⟨act, hact⟩
    have h₀ := hact 0 d
    have h₁ := hact Polynomial.X d
    simp [dx] at h₀ h₁
    exact (neg_ne_zero.mpr one_ne_zero) (h₁.symm.trans h₀)
  · rintro ⟨act, hact⟩
    have h₀ := hact 0 Polynomial.X 0 (by simp)
    have h₁ := hact d Polynomial.X 0 (by simpa using fun c => (dc c).symm)
    simp [dx] at h₀ h₁
    exact one_ne_zero (h₁.symm.trans h₀)
