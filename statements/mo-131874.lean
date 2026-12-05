import Mathlib

/-! Source: https://mathoverflow.net/questions/131874 -/

namespace OMA.S_mo_131874

abbrev V (n : ℕ) := Fin (n+1) → ℝ
abbrev Aut (n : ℕ) := V n ≃ₗ[ℝ] V n

def form {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (x : V n) :=
  dotProduct x (A.mulVec x)

def lorentz {n : ℕ} (x : V n) : ℝ :=
  (∑ i : Fin n, (x i.castSucc)^2) - (x (Fin.last n))^2

/-- Coordinates taking each given quadratic form to its common signature (n,1)
normal form give the change of basis between the original spaces. -/
def changeBasis {n : ℕ} (P Q : Aut n) : Aut n := P.trans Q.symm

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (P Q : Aut n),
    (∀ x, form A x = lorentz (P x)) → (∀ x, form B x = lorentz (Q x)) →
    ∀ (G : Type) [Group G] (ρ : G →* Aut n), Function.Injective ρ →
      (∀ g x, form A (ρ g x) = form A x) →
      ∃ σ : G →* Aut n, Function.Injective σ ∧
        (∀ g x, form B (σ g x) = form B x) ∧
        ∀ g, σ g = changeBasis P Q * ρ g * (changeBasis P Q)⁻¹ := by sorry

end OMA.S_mo_131874
