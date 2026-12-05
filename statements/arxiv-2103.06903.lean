import Mathlib

/-!
# Reflection and cancellation for the Hecke subset sum

Nicolas Libedinsky, Leonardo Patimo and David Plaza, *Pre-canonical bases on
affine Hecke algebras*, Proposition 4.3.
https://arxiv.org/abs/2103.06903

The weights form an additive lattice, and a simple reflection acts on it
linearly and by the rho-shifted dot action. The extended basis H̃ changes
sign under the dot action by Lemma 4.2. Reindexing the subsets gives the
reflection formula for M, including its vanishing when the root set is
reflection invariant and the corresponding weight coordinate is minus one.
-/

namespace OMA.S_arxiv_2103_06903

open scoped BigOperators

def dot {X : Type} [AddCommGroup X] (s : X ≃+ X) (ρ μ : X) : X :=
  s (μ + ρ) - ρ

noncomputable def subsetSum {X R H : Type} [AddCommGroup X] [CommRing R]
    [AddCommGroup H] [Module R H] (q : R) (Htilde : X → H) (A : Finset X) (μ : X) : H :=
  ∑ I ∈ A.powerset, (-q) ^ I.card • Htilde (μ - ∑ α ∈ I, α)

theorem main : ∀ {X R H : Type} [AddCommGroup X] [CommRing R]
    [AddCommGroup H] [IsAddTorsionFree H] [Module R H]
    (s : X ≃+ X) (coordinate : X →+ ℤ) (root ρ : X)
    (hs : ∀ x, s x = x - coordinate x • root) (hρ : coordinate ρ = 1)
    (q : R) (Htilde : X → H) (hsign : ∀ x, Htilde x = -Htilde (dot s ρ x))
    (A : Finset X) (μ : X),
    subsetSum q Htilde A μ =
        -subsetSum q Htilde (A.map s.toEquiv.toEmbedding) (dot s ρ μ) ∧
      (A = A.map s.toEquiv.toEmbedding → coordinate μ = -1 → subsetSum q Htilde A μ = 0) := by
  sorry

end OMA.S_arxiv_2103_06903
