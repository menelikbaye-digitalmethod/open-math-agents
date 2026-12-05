import Mathlib

/-!
# Reverse norm bound for an RKHS contained in another RKHS

Given two real reproducing kernel Hilbert spaces H₁ and H₂ on a set X with H₁ ⊆ H₂
as sets of functions, the inclusion map ι : H₁ → H₂ is automatically continuous,
the reverse norm bound ‖f‖₁ ≤ C ‖f‖₂ holds for some C > 0 iff ι has closed range,
positive semidefiniteness of C² k₁ - k₂ is sufficient for both H₁ = H₂ and the
reverse bound (and necessary when H₁ = H₂), and in general for a closed subspace
the reverse bound holds iff C² k₁ - k_P is positive semidefinite where P is the
orthogonal projection of H₂ onto ι(H₁).

Source: https://mathoverflow.net/questions/439942
-/

namespace OMA.S_mo_439942

/-- Positive semidefiniteness of a real-valued kernel on `X`. -/
def IsKernelPSD {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ (s : Finset X) (c : X → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * K x y

theorem main :
    ∀ {X H₁ H₂ : Type*}
      [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
      (eval₁ : H₁ →ₗ[ℝ] (X → ℝ)) (_hinj₁ : Function.Injective eval₁)
      (kx₁ : X → H₁) (_hrep₁ : ∀ (x : X) (f : H₁), inner ℝ f (kx₁ x) = eval₁ f x)
      (eval₂ : H₂ →ₗ[ℝ] (X → ℝ)) (_hinj₂ : Function.Injective eval₂)
      (kx₂ : X → H₂) (_hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x),
      (∀ f : H₁, ∃ g : H₂, eval₂ g = eval₁ f) →
      let k₁ : X → X → ℝ := fun x y => eval₁ (kx₁ x) y
      let k₂ : X → X → ℝ := fun x y => eval₂ (kx₂ x) y
      ∃ ιC : H₁ →L[ℝ] H₂,
        (∀ f : H₁, eval₂ (ιC f) = eval₁ f) ∧
        IsKernelPSD (fun x y => ‖ιC‖ ^ 2 * k₂ x y - k₁ x y) ∧
        ((∃ C : ℝ, 0 < C ∧ ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ↔
          IsClosed (Set.range ιC)) ∧
        (∀ C : ℝ, 0 ≤ C →
          IsKernelPSD (fun x y => C ^ 2 * k₁ x y - k₂ x y) →
          Set.range eval₂ = Set.range eval₁ ∧ ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ∧
        (Set.range eval₁ = Set.range eval₂ →
          ∀ C : ℝ, 0 ≤ C →
            ((∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ↔
              IsKernelPSD (fun x y => C ^ 2 * k₁ x y - k₂ x y))) ∧
        (IsClosed (Set.range ιC) →
          (∃ P : H₂ →L[ℝ] H₂,
            (∀ g : H₂, P g ∈ Set.range ιC) ∧
            (∀ (g : H₂) (f : H₁), inner ℝ (g - P g) (ιC f) = 0)) ∧
          (∀ P : H₂ →L[ℝ] H₂,
            (∀ g : H₂, P g ∈ Set.range ιC) →
            (∀ (g : H₂) (f : H₁), inner ℝ (g - P g) (ιC f) = 0) →
            ∀ C : ℝ, 0 ≤ C →
              ((∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ↔
                IsKernelPSD (fun x y =>
                  C ^ 2 * k₁ x y - inner ℝ (P (kx₂ x)) (P (kx₂ y)))))) := by
  sorry

end OMA.S_mo_439942
