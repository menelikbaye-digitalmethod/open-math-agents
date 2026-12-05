import Mathlib
/-! # Stiefel–Whitney number of a fiber bundle
https://mathoverflow.net/questions/419663

Cohomological formulation for a real projectivization. B and T represent the
mod-two cohomology rings of the base and total space. The algebra map is
pullback, and p is fiber integration (base linear by the projection formula).
Its initial values on the fiber basis are zero below the fiber dimension and
one in that dimension. The power relation is the real projective bundle
relation for the defining Stiefel–Whitney classes u. The recurrence for v
says that its series is inverse to 1 + u₁t + ... + u_(2n+1)t^(2n+1)
in characteristic two. Fundamental class evaluations are compatible with
fiber integration; take evT = evB ∘ p as the extension of the top degree
evaluation to the ungraded ring. The total tangent Stiefel–Whitney class
formula is background, not needed for the claimed evaluation.
-/
namespace OMA.S_mo_419663

theorem main : ∀ {B T : Type*} [CommRing B] [CharP B 2] [CommRing T] [Algebra B T]
    (m n : ℕ) (a : B) (c : T) (u v : ℕ → B) (p : T →ₗ[B] B)
    (evB : B → ZMod 2) (evT : T → ZMod 2),
    (∀ x, evT x = evB (p x)) →
    (∀ k < 2*n, p (c^k) = 0) → p (c^(2*n)) = 1 →
    c^(2*n+1) = ∑ j ∈ Finset.range (2*n+1), u (j+1) • c^(2*n-j) →
    v 0 = 1 → (∀ k, v (k+1) = ∑ j ∈ Finset.range (2*n+1), u (j+1) * (if j ≤ k then v (k-j) else 0)) →
    ∀ i ≤ 2*m, evT (algebraMap B T (a^(2*m-i)) * c^(2*n+i)) = evB (a^(2*m-i) * v i) := by sorry
end OMA.S_mo_419663
