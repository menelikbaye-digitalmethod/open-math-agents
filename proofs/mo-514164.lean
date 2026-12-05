import OMAStatements.S_mo_514164
import Mathlib
open MvPolynomial OMA.S_mo_514164
 theorem OMA.solution : type_of% @OMA.S_mo_514164.main := by
  have hp : Prime (X 0 - X 1 : R 2) := by
    let e := finSuccEquiv ℂ 1
    have h : Prime (e (X 0 - X (Fin.succ 0))) := by
      simp only [e, map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
      exact Polynomial.prime_X_sub_C _
    first | exact MulEquiv.prime_iff.mp h | exact (MulEquiv.prime_iff (e := e.toRingEquiv.toMulEquiv)).mp h | exact (MulEquiv.prime_iff (f := e.toRingEquiv.toMulEquiv)).mp h
  refine ⟨hp, by simp [cocycle], ?_⟩
  intro c hc
  dsimp only
  have h : rename (Equiv.swap (0 : Fin 2) 1) (C c * (X 0 - X 1) : R 2) = ((-1 : (R 2)ˣ) : R 2) * (C c * (X 0 - X 1)) := by simp; ring
  refine ⟨-1, ⟨h, ?_⟩, ?_⟩
  · simp [cocycle]; norm_num
  · intro v hv
    apply Units.ext
    exact mul_right_cancel₀ (by
      have hC : (C c : R 2) ≠ 0 := by
        intro hz
        have : c = 0 := by simpa using congrArg (eval₂Hom (RingHom.id ℂ) (fun i => 0)) hz
        exact hc this
      exact mul_ne_zero hC hp.ne_zero) (hv.1.symm.trans h)
