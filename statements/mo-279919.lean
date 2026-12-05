import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Ring of integers of a CM field

Formalization of MathOverflow 279919: let `L` be a totally real number field such that
`ζ_p + ζ_p⁻¹ ∈ L` for a primitive `p`-th root of unity `ζ_p` (`p` an odd prime), and let
`F = L(ζ_p)`. Is `𝓞 F` necessarily monogenic over `𝓞 L`, i.e., of the form `(𝓞 L)[α]`?
-/

namespace OMA.S_mo_279919

open scoped NumberField

/-- For every totally real number field `L` containing `ζ_p + ζ_p⁻¹` (with `p` an odd prime and
`ζ_p` a primitive `p`-th root of unity), the ring of integers `𝓞 (L(ζ_p))` is generated over `𝓞 L`
by a single element. -/
theorem main :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      ∀ (L : Type) [Field L] [NumberField L],
        (∀ w : NumberField.InfinitePlace L, w.IsReal) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] (ζ : F),
          IsPrimitiveRoot ζ p →
          IntermediateField.adjoin L ({ζ} : Set F) = ⊤ →
          (∃ c : L, algebraMap L F c = ζ + ζ⁻¹) →
          ∃ α : 𝓞 F, Algebra.adjoin (𝓞 L) ({α} : Set (𝓞 F)) = ⊤ := by
  sorry

end OMA.S_mo_279919
