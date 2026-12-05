import Mathlib

/-!
# MathOverflow 325451: Removing an unwanted constraint in proof of Fenchel-Rockafellar theorem

Source: https://mathoverflow.net/questions/325451
Credit: @YevhenDiachenko0

The asker tries to prove `inf_x [f(x) + g(Ax)] = - inf_β [f⋆(Aᵀβ) + g⋆(-β)]` and instead
derives the same formula with the infimum restricted to `β ∈ R(A)` (the range of `A`), and asks
whether the issue is that this constraint is redundant. We state that the constraint is
redundant: for every real matrix `A` and all convex functions `f`, `g` that are finite on the
whole space (so every usual regularity assumption holds), the infimum of the dual objective
`f⋆(Aᵀβ) + g⋆(-β)` over `β ∈ R(A)` equals its infimum over all `β`.
Conjugates are `f⋆(y) = sup_x (⟨y, x⟩ - f x)`, valued in `EReal` since they may be `+∞`.
-/

namespace OMA.S_mo_325451

open Matrix

/-- Convex conjugate `f⋆(y) = sup_x (⟨y, x⟩ - f x)`, valued in `EReal` (it may be `+∞`). -/
noncomputable def conj {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : EReal :=
  ⨆ x : Fin n → ℝ, ((y ⬝ᵥ x - f x : ℝ) : EReal)

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ), ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g →
    (⨅ β ∈ Set.range A.mulVec, conj f (Aᵀ *ᵥ β) + conj g (-β)) =
      ⨅ β : Fin m → ℝ, conj f (Aᵀ *ᵥ β) + conj g (-β) := by
  sorry

end OMA.S_mo_325451
