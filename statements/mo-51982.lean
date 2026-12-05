import Mathlib

/-!
# Kahler differentials and the m-adic filtration

Source: https://mathoverflow.net/questions/51982
Credit: @bry789123-star

The post starts from the fact that, for a commutative local `k`-algebra `A` with maximal
ideal `m`, the canonical derivation `d : A → Ω¹_A` satisfies `d(m^(n+1)) ⊆ m^n Ω¹_A` for
every `n`. That fact is stated here (with `Ω¹_A` the Kähler differentials of `A` over `k`).
The post's actual question (when the induced map `Ω¹_{gr A} → gr Ω¹_A` is an isomorphism)
is not what is stated here.
-/

namespace OMA.S_mo_51982

theorem main : ∀ (k : Type) (A : Type) [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (n : ℕ), ∀ x ∈ IsLocalRing.maximalIdeal A ^ (n + 1),
      KaehlerDifferential.D k A x ∈
        (IsLocalRing.maximalIdeal A ^ n) • (⊤ : Submodule A (Ω[A⁄k])) := by
  sorry

end OMA.S_mo_51982
