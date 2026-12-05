import Mathlib

namespace OMA.S_mo_293066

open scoped TensorProduct BigOperators

theorem main :
    ∀ {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
      [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B],
      (∀ b : B, (∀ σ : G, σ • b = b) →
        ∃ a : A, algebraMap A B a = b) →
      (∃ n : ℕ, ∃ x y : Fin n → B,
        (∑ i, x i * y i = 1) ∧
        ∀ σ : G, σ ≠ 1 → ∑ i, x i * (σ • y i) = 0) →
      (Nonempty ((B ⊗[A] B) ≃ₐ[B] (G → B)) ∧
        Nonempty ((B ⊗[A] B)ˣ ≃* (G → Bˣ))) := by
  sorry

end OMA.S_mo_293066
