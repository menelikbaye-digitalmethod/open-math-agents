import Mathlib
/-! # Coordinates and support for a torus equivariant cohomology ring
https://mathoverflow.net/questions/257610

Use product coordinates on the complexified Lie algebra of the compact torus and the given polynomial presentation of its equivariant cohomology. Classical support corresponds to the closed points of scheme support, not in general to the entire prime spectrum support.
-/
namespace OMA.S_mo_257610
abbrev R (l : ℕ) := MvPolynomial (Fin l) ℂ
noncomputable def point {l : ℕ} (v : Fin l → ℂ) : PrimeSpectrum (R l) :=
  ⟨RingHom.ker (MvPolynomial.aeval v).toRingHom, RingHom.ker_isPrime _⟩
theorem main : ∀ (l : ℕ) (_ : 0 < l),
    (Function.Bijective (fun v : Fin l → ℂ => (MvPolynomial.aeval v : R l →ₐ[ℂ] ℂ))) ∧
    (∀ (v : Fin l → ℂ) (i : Fin l), MvPolynomial.aeval v (MvPolynomial.X i : R l) = v i) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (R l) M], Set.BijOn (@point l)
      {v | Nontrivial (LocalizedModule (point v).asIdeal.primeCompl M)}
      {p | p ∈ Module.support (R l) M ∧ IsClosed ({p} : Set (PrimeSpectrum (R l)))}) ∧
    (∃ p ∈ Module.support (R l) (R l), ∀ v : Fin l → ℂ, p ≠ point v) := by sorry
end OMA.S_mo_257610
