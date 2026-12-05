import Mathlib

/-!
# The image of simultaneous evaluation at the embeddings
Source: https://mathoverflow.net/questions/392102

Use an integral basis to write the evaluation map as the square
matrix of embeddings evaluated on the basis. When its determinant
is a non-zero-divisor, a tuple is in the image exactly when every
coordinate of its adjugate transform is divisible by the determinant.
In particular this criterion allows nonunits in a p-adic integer ring.
-/

namespace OMA.S_mo_392102

open Module
open scoped TensorProduct Matrix

noncomputable def evaluateAll {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) :
    (R ⊗[ℤ] S) →ₗ[R] (Fin d → R) :=
  (b.baseChange R).constr R (fun j i => σ i (b j))

noncomputable def embeddingMatrix {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) :
    Matrix (Fin d) (Fin d) R := Matrix.of fun i j => σ i (b j)

theorem main : ∀ (S R : Type*) [CommRing S] [CommRing R] (d : ℕ)
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R),
    let A := embeddingMatrix b σ
    (∀ (r : R) (s : S) (i : Fin d), evaluateAll b σ (r ⊗ₜ[ℤ] s) i = σ i s * r) ∧
    (Function.Injective (fun z : R => A.det * z) →
      ∀ y : Fin d → R, y ∈ Set.range (evaluateAll b σ) ↔
        ∀ i, A.det ∣ (A.adjugate *ᵥ y) i) := by
  sorry

end OMA.S_mo_392102
