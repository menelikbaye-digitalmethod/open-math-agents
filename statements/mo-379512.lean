import Mathlib

/-!
# Two non-free groups each isomorphic to its free product with a free group

Source: https://mathoverflow.net/questions/379512
Credit: @petepp2

Kurosh's group `G = ⟨(aₙ)_{n ≥ 0}, (bₙ)_{n ≥ 1} ∣ [aₙ, bₙ] = aₙ₋₁ (n ≥ 1)⟩` is not free but
`G ≅ G * ℤ`. The group
`H = ⟨(aₙ)_{n ≥ 0}, (bₙ, cₙ, dₙ)_{n ≥ 1} ∣ [aₙ, bₙ][cₙ, dₙ] = aₙ₋₁ (n ≥ 1)⟩` satisfies
`H ≅ H * F₃`. One of the questions: is `H` isomorphic to `G`? The poser expects not.

We state that `G` and `H` are not isomorphic. Generators are indexed as follows: `Sum.inl n` is
`aₙ`, and `Sum.inr n` (for `G`) resp. `Sum.inr (n, i)` (for `H`, `i = 0, 1, 2` for `b, c, d`) is the
generator with index `n + 1`. The commutator is `[g, h] = g h g⁻¹ h⁻¹`.
-/

namespace OMA.S_mo_379512

open FreeGroup

/-- The commutator `[g, h] = g h g⁻¹ h⁻¹`. -/
def comm {α : Type} (g h : FreeGroup α) : FreeGroup α := g * h * g⁻¹ * h⁻¹

/-- The relations of `G`: `[aₙ₊₁, bₙ₊₁] = aₙ`. -/
def relG : Set (FreeGroup (ℕ ⊕ ℕ)) :=
  Set.range fun n : ℕ => comm (of (Sum.inl (n + 1))) (of (Sum.inr n)) * (of (Sum.inl n))⁻¹

/-- The relations of `H`: `[aₙ₊₁, bₙ₊₁][cₙ₊₁, dₙ₊₁] = aₙ`. -/
def relH : Set (FreeGroup (ℕ ⊕ (ℕ × Fin 3))) :=
  Set.range fun n : ℕ =>
    comm (of (Sum.inl (n + 1))) (of (Sum.inr (n, 0))) *
      comm (of (Sum.inr (n, 1))) (of (Sum.inr (n, 2))) * (of (Sum.inl n))⁻¹

/-- MathOverflow 379512: Kurosh's group `G` and the group `H` are not isomorphic. -/
theorem main : IsEmpty (PresentedGroup relG ≃* PresentedGroup relH) := by
  sorry

end OMA.S_mo_379512
