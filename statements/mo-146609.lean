import Mathlib

namespace OMA.S_mo_146609

open scoped TensorProduct

/-- Column (i,j) records the matrix of the operator x ↦ bᵢ x bⱼ.
Its row (k,l) is the k-th coefficient of bᵢ bₗ bⱼ. -/
noncomputable def multiplicationMatrix {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    (b : Module.Basis ι R B) : Matrix (ι × ι) (ι × ι) R :=
  fun kl ij => b.repr (b ij.1 * b kl.2 * b ij.2) kl.1

/-- The primes of the centre where the central localization is Azumaya. -/
def azumayaLocus (A : Type*) [Ring A] : Set (PrimeSpectrum (Subring.center A)) :=
  {p | IsAzumaya (Localization.AtPrime p.asIdeal)
    ((Localization.AtPrime p.asIdeal) ⊗[Subring.center A] A)}

/-- At an arbitrary prime, test for a positive finite local basis and reduce the
multiplication determinant modulo the maximal ideal. If a basis over the centre
is available, the entire locus is the principal open of its determinant. -/
theorem main :
    ∀ (A : Type*) [Ring A] [Module.Finite (Subring.center A) A],
      (∀ p : PrimeSpectrum (Subring.center A),
        p ∈ azumayaLocus A ↔
          ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) (Localization.AtPrime p.asIdeal)
              ((Localization.AtPrime p.asIdeal) ⊗[Subring.center A] A)),
            IsLocalRing.residue _ (multiplicationMatrix b).det ≠ 0) ∧
      (∀ (n : ℕ) (b : Module.Basis (Fin (n + 1)) (Subring.center A) A),
        azumayaLocus A = (PrimeSpectrum.basicOpen (multiplicationMatrix b).det :
          Set (PrimeSpectrum (Subring.center A)))) := by
  sorry

end OMA.S_mo_146609
