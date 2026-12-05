import Mathlib

/-!
# Extending a representation of a free group to an extension of a mapping torus

Source: https://mathoverflow.net/questions/368001
Credit: @harryxo

The question asks for necessary and sufficient conditions for a nontrivial action
of a free group on the real line by increasing homeomorphisms to extend to the
semidirect product with the integers specified by an automorphism of the free group.

Formalization notes:
* `FreeGroup (Fin n)` uses the given rank and the generators `FreeGroup.of i`.
* An increasing homeomorphism of the real line is an order isomorphism
  `ℝ ≃o ℝ`. Every order isomorphism is a homeomorphism for the order topology.
* `cyclicAction φ` sends the integer `k` to the power `φ ^ k`. The positive
  generator conjugates the embedded free group by `φ`.
* The extension must restrict along `SemidirectProduct.inl` to the given action.
  The criterion asks for a single increasing homeomorphism simultaneously
  conjugating the actions of the generators to the actions of their images.
-/

namespace OMA.S_mo_368001

def cyclicAction {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    Multiplicative ℤ →* MulAut (FreeGroup (Fin n)) :=
  zpowersHom _ φ

theorem main :
    ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin n)))
      (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)), ρ ≠ 1 →
    ((∃ σ : (FreeGroup (Fin n) ⋊[cyclicAction φ] Multiplicative ℤ) →* (ℝ ≃o ℝ),
        σ.comp SemidirectProduct.inl = ρ) ↔
      ∃ h : ℝ ≃o ℝ, ∀ i : Fin n,
        h * ρ (FreeGroup.of i) * h⁻¹ = ρ (φ (FreeGroup.of i))) := by
  sorry

end OMA.S_mo_368001
