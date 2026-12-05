import OMAStatements.S_mo_467478
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_467478.main := by
  intro k _ _
  refine ⟨?_, ?_⟩
  · exact Algebra.Smooth.mk (Algebra.FormallySmooth.polynomial k)
      (Algebra.FinitePresentation.polynomial k k)
  · intro h
    let f := Polynomial.evalRingHom (Polynomial.X : Polynomial k)
    letI : Algebra (Polynomial (Polynomial k)) (Polynomial k) := f.toAlgebra
    haveI : Module.Flat (Polynomial (Polynomial k)) (Polynomial k) := h.flat
    have hn : (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial k) : Polynomial (Polynomial k)) ≠ 0 := by
      intro he
      have hc := congrArg (fun p : Polynomial (Polynomial k) => p.coeff 1) he
      simpa using hc
    have hr : IsSMulRegular (Polynomial (Polynomial k)) (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial k)) := by
      exact fun a b hab => mul_left_cancel₀ hn hab
    have hs := IsSMulRegular.of_flat (S := Polynomial k) hr
    have hz : algebraMap (Polynomial (Polynomial k)) (Polynomial k) (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial k)) = 0 := by
      change f _ = 0
      simp [f]
    rw [hz] at hs
    have he : (1 : Polynomial k) = 0 := hs (by simp)
    exact one_ne_zero he
