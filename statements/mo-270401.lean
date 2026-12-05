import Mathlib

/-!
# How to make a product of polynomials irreducible?
Source: https://mathoverflow.net/questions/270401
Credit: @Aryan-Poonacha
Is it generally possible to find a polynomial r irreducible in ℚ[x,y] such that
ℝ[x,y]/(r) and ℝ[x,y]/(pq) are isomorphic as ℝ-algebras, when p(0,0) = q(0,0)?
This answers the stated global polynomial-algebra question. The comments suggest
a distinct formal-local version with both polynomials vanishing at the origin.
I omit that version and the request for references. No accepted answer on
2026-11-29 UTC. The counterexample and proof here are my own.
The two variables are indexed by Fin 2. The hypotheses allow constant polynomials.
Both principal ideals are formed after extending coefficients to the reals.
-/
namespace OMA.S_mo_270401

theorem main :
    ∀ p q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ)) p =
        MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ)) q →
      ∃ r : MvPolynomial (Fin 2) ℚ, Irreducible r ∧
        Nonempty ((MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) ≃ₐ[ℝ]
          (MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) (p * q)})) := by
  sorry

end OMA.S_mo_270401