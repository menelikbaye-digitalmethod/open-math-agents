import Mathlib

/-! Monodromy group from semisimple local system is reductive.
https://mathoverflow.net/questions/273084 -/
namespace OMA.S_mo_273084

abbrev V (n : ℕ) := Fin n → ℂ
abbrev E (n : ℕ) := Module.End ℂ (V n)
abbrev GenLin (n : ℕ) := (E n)ˣ

/-- Relative Zariski closure in GL: test all polynomials in linear coordinates on End(V). -/
def InClosure {n : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GenLin n) (g : GenLin n) : Prop :=
  ∀ p : MvPolynomial (Module.Dual ℂ (E n)) ℂ,
    (∀ γ, MvPolynomial.eval (fun l => l (ρ γ : E n)) p = 0) →
    MvPolynomial.eval (fun l => l (g : E n)) p = 0

def Invariant {n : ℕ} (H : Set (GenLin n)) (W : Submodule ℂ (V n)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, (g : E n) v ∈ W

/-- A unipotent linear group: it admits a filtration with trivial action on successive quotients (equivalently it is conjugate into a unitriangular group). -/
def UnipotentGroup {n : ℕ} (N : Subgroup (GenLin n)) : Prop :=
  ∃ (r : ℕ) (F : ℕ → Submodule ℂ (V n)), F 0 = ⊥ ∧ F r = ⊤ ∧ Monotone F ∧
    ∀ i, ∀ u ∈ N, ∀ v ∈ F (i+1), (u : E n) v - v ∈ F i

/-- There is no nontrivial normal unipotent subgroup of the monodromy group; in particular its unipotent radical is trivial. -/
theorem main : ∀ {Γ : Type*} [Group Γ] (n : ℕ) (ρ : Γ →* GenLin n),
    (∀ W : Submodule ℂ (V n), Invariant (Set.range ρ) W →
      ∃ U : Submodule ℂ (V n), IsCompl W U ∧ Invariant (Set.range ρ) U) →
    ∀ N : Subgroup (GenLin n),
      (∀ g ∈ N, InClosure ρ g) →
      (∀ g, InClosure ρ g → ∀ u ∈ N, g * u * g⁻¹ ∈ N) →
      UnipotentGroup N → N = ⊥ := by sorry

end OMA.S_mo_273084
