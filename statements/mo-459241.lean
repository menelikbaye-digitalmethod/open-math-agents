import Mathlib

/-! Source: https://mathoverflow.net/questions/459241 -/

namespace OMA.S_mo_459241

/-- A counterexample can already be sought among smooth affine schemes of
finite type over k, which are quasi-projective, with a faithful action of
the cyclic group of order two. A fixed k-point in every dense open subset
excludes a dense invariant open subset with a free action. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p],
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R),
      Algebra.Smooth k R ∧
      ∃ g : R ≃ₐ[k] R, g ≠ 1 ∧ g * g = 1 ∧
        ∀ U : Set (PrimeSpectrum R), IsOpen U → Dense U →
          ∃ x : R →ₐ[k] k,
            PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ ∈ U ∧
              x.comp g.toAlgHom = x := by sorry

end OMA.S_mo_459241
