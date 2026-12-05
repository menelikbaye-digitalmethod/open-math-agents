import Mathlib.Algebra.Polynomial.Laurent

/-!
Alper, Hall and Lim, Coherently Complete Algebraic Stacks in Positive
Characteristic, Lemma 7.13. For the two commuting one-parameter subgroups,
choose finite homogeneous algebra generators for their split torus action
on the affine coordinate ring. Their weights are l and r. The existence
and value of the first limit, and its being fixed by the second subgroup,
are expressed on these generators. A lift to the polynomial ring is an
extension of the orbit to the affine line. Its value at zero is x₀ itself.
-/

namespace OMA.S_arxiv_2309_01388

open LaurentPolynomial

theorem main : ∀ {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {m : ℕ} (g : Fin m → A) (l r : Fin m → ℤ)
    (generates : Algebra.adjoin k (Set.range g) = ⊤)
    (x x₀ : A →ₐ[k] k) (orbit : ℕ → A →ₐ[k] LaurentPolynomial k)
    (weights : ∀ n i, orbit n (g i) = C (x (g i)) * T ((n : ℤ) * l i + r i))
    (hasLimit : ∀ i, x (g i) ≠ 0 → 0 ≤ l i)
    (limitValue : ∀ i, x₀ (g i) = if l i = 0 then x (g i) else 0)
    (fixed : ∀ i, x₀ (g i) ≠ 0 → r i = 0),
    ∃ N : ℕ, ∀ n ≥ N, ∃ extension : A →ₐ[k] Polynomial k,
      Polynomial.toLaurentAlg.comp extension = orbit n ∧
        (Polynomial.aeval (0 : k)).comp extension = x₀ := by
  sorry

end OMA.S_arxiv_2309_01388
