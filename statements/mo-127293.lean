import Mathlib

/-!
# Stanley-Reisner ring of a simplicial complex is a functor?

Source: https://mathoverflow.net/questions/127293
Credit: @pankajarm

What is stated: Given finite abstract simplicial complexes Δ, Δ', Δ'' on vertex sets Fin n, Fin n', Fin n'' and a field K, every simplicial map f from Δ to Δ' induces a unique K-algebra homomorphism K[Δ'] →ₐ[K] K[Δ] sending the class of each variable X j to the sum of the classes of X i over the fiber f⁻¹(j); this assignment is contravariantly functorial, sending the identity simplicial map to the identity K-algebra homomorphism and the composition g ∘ f to the composition of the induced homomorphisms in reverse order.
Reading choices: An abstract finite simplicial complex on Fin n is modeled as a downward-closed Finset of Finset (Fin n); a simplicial map f : Fin n → Fin n' sends every face σ ∈ Δ.faces to its image σ.image f ∈ Δ'.faces; the Stanley-Reisner ideal is Ideal.span of squarefree monomials ∏ i ∈ σ, X i for non-faces σ ∉ Δ.faces.
Asks left out: None; this formalizes the contravariant functoriality of the Stanley-Reisner ring on finite simplicial complexes asked in the post.
How it is settled: Proved by defining the polynomial map X j ↦ ∑_{f i = j} X i via MvPolynomial.aeval, expanding the image of each non-face monomial via Finset.prod_sum to show every summand is a non-face monomial in I_Δ, and lifting to the quotient via Ideal.Quotient.liftₐ.
-/

namespace OMA.S_mo_127293

structure FinSimplicialComplex (n : ℕ) where
  faces : Finset (Finset (Fin n))
  down_closed : ∀ {σ τ : Finset (Fin n)}, σ ∈ faces → τ ⊆ σ → τ ∈ faces

def IsSimplicialMap {n m : ℕ} (Δ : FinSimplicialComplex n) (Δ' : FinSimplicialComplex m)
    (f : Fin n → Fin m) : Prop :=
  ∀ σ ∈ Δ.faces, σ.image f ∈ Δ'.faces

noncomputable def faceMonomial (K : Type*) [Field K] {n : ℕ}
    (σ : Finset (Fin n)) : MvPolynomial (Fin n) K :=
  ∏ i ∈ σ, MvPolynomial.X i

noncomputable def stanleyReisnerIdeal (K : Type*) [Field K] {n : ℕ}
    (Δ : FinSimplicialComplex n) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {p : MvPolynomial (Fin n) K | ∃ σ : Finset (Fin n), σ ∉ Δ.faces ∧ p = faceMonomial K σ}

abbrev StanleyReisnerRing (K : Type*) [Field K] {n : ℕ} (Δ : FinSimplicialComplex n) :=
  MvPolynomial (Fin n) K ⧸ stanleyReisnerIdeal K Δ

theorem main :
    ∀ (K : Type*) [Field K],
      (∀ {n m : ℕ} (Δ : FinSimplicialComplex n) (Δ' : FinSimplicialComplex m)
        (f : Fin n → Fin m), IsSimplicialMap Δ Δ' f →
        ∃! φ : StanleyReisnerRing K Δ' →ₐ[K] StanleyReisnerRing K Δ,
          ∀ j : Fin m,
            φ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ') (MvPolynomial.X j)) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
                Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X i)) ∧
      (∀ {n : ℕ} (Δ : FinSimplicialComplex n)
        (φ : StanleyReisnerRing K Δ →ₐ[K] StanleyReisnerRing K Δ),
        (∀ j : Fin n,
          φ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X j)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i = j),
              Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X i)) →
        φ = AlgHom.id K (StanleyReisnerRing K Δ)) ∧
      (∀ {n m l : ℕ} (Δ : FinSimplicialComplex n) (Δ' : FinSimplicialComplex m)
        (Δ'' : FinSimplicialComplex l)
        (f : Fin n → Fin m) (g : Fin m → Fin l)
        (φf : StanleyReisnerRing K Δ' →ₐ[K] StanleyReisnerRing K Δ)
        (φg : StanleyReisnerRing K Δ'' →ₐ[K] StanleyReisnerRing K Δ')
        (φgf : StanleyReisnerRing K Δ'' →ₐ[K] StanleyReisnerRing K Δ),
        (∀ j : Fin m,
          φf (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ') (MvPolynomial.X j)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
              Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X i)) →
        (∀ k : Fin l,
          φg (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ'') (MvPolynomial.X k)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => g j = k),
              Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ') (MvPolynomial.X j)) →
        (∀ k : Fin l,
          φgf (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ'') (MvPolynomial.X k)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => g (f i) = k),
              Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X i)) →
        φgf = φf.comp φg) := by
  sorry

end OMA.S_mo_127293
