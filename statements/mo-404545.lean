import Mathlib

namespace OMA.S_mo_404545

abbrev H := Fin 4 → ℝ

abbrev G := Fin 5 → ℝ

def F (q : H) : G :=
  ![q 0, q 1, q 2, q 3, (q 2) ^ 2]

def P (p : G) : H :=
  ![p 0, p 1, p 2, p 3]

def coordVec (i : Fin 5) : G :=
  Pi.single i (1 : ℝ)

def Sigma₁ (_ : G) : Submodule ℝ G :=
  Submodule.span ℝ {coordVec 0, coordVec 1}

def Sigma₂ (p : G) : Submodule ℝ G :=
  Submodule.span ℝ {coordVec 2 + (2 * p 2) • coordVec 4, coordVec 3}

def dot (u v : G) : ℝ :=
  ∑ i : Fin 5, u i * v i

theorem main :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P ∧
    Function.LeftInverse P F ∧
    (0 : G) ∈ Set.range F ∧
    (∃ p ∈ Set.range F, p + p ∉ Set.range F) ∧
    (∀ q : H,
      Module.finrank ℝ (Sigma₁ (F q)) = 2 ∧
      Module.finrank ℝ (Sigma₂ (F q)) = 2 ∧
      Sigma₁ (F q) ⊓ Sigma₂ (F q) = ⊥ ∧
      LinearMap.range (fderiv ℝ F q).toLinearMap =
        Sigma₁ (F q) ⊔ Sigma₂ (F q) ∧
      (∀ u ∈ Sigma₁ (F q), ∀ v ∈ Sigma₂ (F q), dot u v = 0)) ∧
    (∀ γ : ℝ → G,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.range F) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin γ (Set.Icc (0 : ℝ) 1) t ∈ Sigma₂ (γ t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Sigma₁ (γ t) = Sigma₁ 0) ∧
    (∀ γ : ℝ → G,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.range F) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin γ (Set.Icc (0 : ℝ) 1) t ∈ Sigma₁ (γ t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Sigma₂ (γ t) = Sigma₂ 0) := by
  sorry

end OMA.S_mo_404545
