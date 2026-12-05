import OMAStatements.S_mo_395723
import Mathlib

open OMA.S_mo_395723

theorem OMA.solution : type_of% @OMA.S_mo_395723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => f (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) h
    simp [L, ev] at this
  · intro p
    have e : ∀ a b : ℂ, ev a b (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) p)
        = Polynomial.aeval a p := by
      intro a b
      have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) ![a, b])
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) p
      simpa [ev] using this.symm
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply, e]
    ring
  · intro p
    have e : ∀ a b : ℂ, ev a b (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) p)
        = Polynomial.aeval b p := by
      intro a b
      have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) ![a, b])
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) p
      simpa [ev] using this.symm
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply, e]
    ring
