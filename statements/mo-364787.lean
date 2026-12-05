import Mathlib

namespace OMA.S_mo_364787

open MatrixGroups UpperHalfPlane ModularForm CongruenceSubgroup

/-- Eigenform of character χ, using the prime Hecke operators on Fourier expansions. -/
def heckeEigen {N : ℕ} {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (χ : DirichletCharacter ℂ N) : Prop :=
  (∀ γ : Gamma0 N, ((f : ℍ → ℂ) ∣[k] (γ.val)) =
    χ (Gamma0Map N γ) • (f : ℍ → ℂ)) ∧
  ∀ p : ℕ, p.Prime → ∃ eig : ℂ, ∀ n : ℕ,
    let a := fun j : ℕ => (qExpansion 1 f).coeff j
    a (p * n) + (if p ∣ n then χ p * (p : ℂ) ^ (k - 1) * a (n / p) else 0) = eig * a n

theorem main : ∀ (k : ℤ), Even k → ∀ N : ℕ, 0 < N →
    ∃ (f : ModularForm (Gamma1 N) k) (χ : DirichletCharacter ℂ N),
      f ≠ 0 ∧ heckeEigen f χ ∧ ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = z := by sorry

end OMA.S_mo_364787
