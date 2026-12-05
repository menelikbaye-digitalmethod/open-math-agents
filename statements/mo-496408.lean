import Mathlib
/-! # Old forms with primitive nebentypus
https://mathoverflow.net/questions/496408 -/
namespace OMA.S_mo_496408
abbrev H := UpperHalfPlane
noncomputable def dil (t : ℕ) (ht : 0 < t) (z : H) : H :=
  ⟨(t : ℂ) * z, by simpa using mul_pos (show (0 : ℝ) < t by exact_mod_cast ht) z.im_pos⟩
noncomputable def oldSpace (k N : ℕ) (χ : DirichletCharacter ℂ N) : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ {g | ∃ (M : ℕ) (hMN : M ∣ N), 0 < M ∧ M < N ∧
    ∃ ψ : DirichletCharacter ℂ M, DirichletCharacter.changeLevel hMN ψ = χ ∧
    ∃ f : CuspForm (CongruenceSubgroup.Gamma1 M) (k : ℤ),
      (∀ A ∈ CongruenceSubgroup.Gamma0 M, ∀ z : H,
        f (A • z) = ψ (A 1 1 : ZMod M) * ((A 1 0 : ℂ) * z + (A 1 1 : ℂ)) ^ k * f z) ∧
      ∃ (t : ℕ) (ht : 0 < t), t ∣ N / M ∧ g = fun z => f (dil t ht z)}
theorem main : ∀ (k N q : ℕ), 2 ≤ k → Even k → 0 < N → 0 < q → N ∣ q →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ (-1) = (-1 : ℂ)^k →
    ∀ ψ : DirichletCharacter ℂ N, (∃ h : N ∣ q, DirichletCharacter.changeLevel h ψ = χ) →
    N = q ∧ oldSpace k N ψ = ⊥ := by sorry
end OMA.S_mo_496408
