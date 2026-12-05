import Mathlib

open MvPolynomial
open scoped ENat

namespace OMA.S_mo_244740

def zeros {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K)) :
    Set (σ → AlgebraicClosure K) :=
  {x | ∀ p ∈ I, eval₂ (algebraMap K (AlgebraicClosure K)) x p = 0}

noncomputable def initialIdeal {K σ : Type} [Field K] (o : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span (o.leadingTerm '' (I : Set (MvPolynomial σ K)))

-- Source https://mathoverflow.net/questions/244740.
-- The degree of a basis is the largest total degree among its elements.
-- Count distinct geometric solutions, as opposed to scheme-theoretic multiplicities.
theorem main :
    ∀ (K σ : Type) [Field K] [Fintype σ] (F : Finset (MvPolynomial σ K)) (e : ℕ),
      let I := Ideal.span (F : Set (MvPolynomial σ K))
      I.IsRadical → (zeros I).encard = e →
      ∃ (o : MonomialOrder σ) (G : Finset (MvPolynomial σ K)),
        Ideal.span (G : Set (MvPolynomial σ K)) = I ∧
        Ideal.span (o.leadingTerm '' (G : Set (MvPolynomial σ K))) = initialIdeal o I ∧
        ∀ p ∈ G, p.totalDegree ≤ e := by sorry

end OMA.S_mo_244740
