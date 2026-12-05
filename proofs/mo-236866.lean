import OMAStatements.S_mo_236866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236866.main := by
  have hd (n : ℕ) : Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * n)) = 0 := by
    have ht : (2 : ZMod 2) = 0 := by decide
    rw [Polynomial.derivative_X_pow]
    simp [Nat.cast_mul, ht]
  refine ⟨hd, ?_⟩
  intro h
  letI := h
  let f : ℕ → LinearMap.ker (Polynomial.derivative (R := ZMod 2)) :=
    fun n => ⟨Polynomial.X ^ (2*n), hd n⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he := congrArg (fun p : LinearMap.ker (Polynomial.derivative (R := ZMod 2)) => p.val.natDegree) hab
    simp [f] at he
    omega
  letI : Finite (LinearMap.ker (Polynomial.derivative (R := ZMod 2))) := Module.finite_of_finite (ZMod 2)
  haveI : Finite ℕ := Finite.of_injective f hi
  exact Infinite.false (inferInstance : Infinite ℕ)
