import Mathlib

/-!
# Quaternionic matrices for the similitudes of a biquaternion algebra

Source: https://mathoverflow.net/questions/450242

View the tensor algebra as a free right module of rank four over its first
quaternion factor D. Right multiplication by the second quaternion basis
gives four fixed scalar matrices. The group is their centralizer inside the
similitudes of a fixed D-valued form. Its Gram matrix uses the scalar part of
sigma₂(e_i)e_j, so every matrix in the description is computed over the
ground field or over D. The construction also works for an arbitrary first
factor equipped with an involution.
-/

namespace OMA.S_mo_450242

open TensorProduct Matrix
open scoped TensorProduct

abbrev Q {F:Type*} [Field F] (b c:F) := QuaternionAlgebra F b 0 c
abbrev Mat (D:Type*) := Matrix (Fin 4) (Fin 4) D
noncomputable abbrev basisQ {F:Type*} [Field F] (b c:F) := QuaternionAlgebra.basisOneIJK b 0 c

noncomputable def coef {F D:Type*} [Field F] [Ring D] [Algebra F D] {b c:F}
    (x:D ⊗[F] Q b c) (i:Fin 4) : D := TensorProduct.equivFinsuppOfBasisRight (basisQ b c) x i

noncomputable def leftMat {F D:Type*} [Field F] [Ring D] [Algebra F D] {b c:F}
    (x:D ⊗[F] Q b c) : Mat D := fun i j => coef (x*(1 ⊗ₜ[F] basisQ b c j)) i

noncomputable def rightMat {F:Type*} [Field F] (D:Type*) [Ring D] [Algebra F D] (b c:F) (j:Fin 4) : Mat D :=
  fun i k => algebraMap F D ((basisQ b c).repr ((basisQ b c k)*(basisQ b c j)) i)

noncomputable def gram {F:Type*} [Field F] (D:Type*) [Ring D] [Algebra F D] {b c:F}
    (s₂:Q b c ≃ₗ[F] Q b c) : Mat D :=
  fun i j => algebraMap F D ((s₂ (basisQ b c i)*basisQ b c j).re)

def dagger {F D:Type*} [Field F] [Ring D] [Algebra F D] (s₁:D ≃ₗ[F] D) (M:Mat D) : Mat D :=
  fun i j => s₁ (M j i)

theorem main : ∀ {F D:Type*} [Field F] [Ring D] [Algebra F D] (b c:F), b≠0 → c≠0 →
    ∀ (s₁:D ≃ₗ[F] D) (s₂:Q b c ≃ₗ[F] Q b c)
      (s:(D ⊗[F] Q b c) ≃ₗ[F] (D ⊗[F] Q b c)),
    s 1=1 → (∀ x y,s (x*y)=s y*s x) → (∀ x,s (s x)=x) →
    (∀ x y,s (x ⊗ₜ[F] y)=s₁ x ⊗ₜ[F] s₂ y) →
    ∃ ρ:(D ⊗[F] Q b c) →+* Mat D, (∀ x,ρ x=leftMat x) ∧ Function.Injective ρ ∧
      ∀ g:(Mat D)ˣ,
      (∃ x:(D ⊗[F] Q b c)ˣ, Units.map ρ.toMonoidHom x=g ∧
        ∃ l:Fˣ, (x:(D ⊗[F] Q b c))*s (x:(D ⊗[F] Q b c))=algebraMap F _ (l:F)) ↔
      (∀ j,Commute (g:Mat D) (rightMat D b c j)) ∧
      ∃ l:Fˣ, dagger s₁ (g:Mat D) * gram D s₂ * (g:Mat D) = (l:F) • gram D s₂ := by
  sorry

end OMA.S_mo_450242
