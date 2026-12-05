import Mathlib

namespace OMA.S_mo_162887

open Module Submodule
open scoped InnerProductSpace

abbrev Space (N : ℕ) := EuclideanSpace ℂ (Fin N)

def initialSpan {N : ℕ} (b : Fin N → Space N) (i : Fin N) : Submodule ℂ (Space N) :=
  span ℂ (b '' Set.Iic i)

theorem main : ∀ (N M : ℕ) (A : Fin M → Space N →ₗ[ℂ] Space N),
    (∀ k x y, ⟪A k x, y⟫_ℂ = ⟪x, A k y⟫_ℂ) →
    ((∃ q : OrthonormalBasis (Fin N) ℂ (Space N), ∀ k (i j : Fin N),
        i.val + 1 < j.val ∨ j.val + 1 < i.val → ⟪q i, A k (q j)⟫_ℂ = 0) ↔
      ∃ b : Basis (Fin N) ℂ (Space N), ∀ k (j l : Fin N), l.val = j.val + 1 →
        initialSpan b j ≤ (initialSpan b l).comap (A k)) := by
  sorry

end OMA.S_mo_162887
