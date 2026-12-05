import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Noetherian.Defs

namespace OMA.S_arxiv_2605_18116

universe u v

/-- The Sierra–Walton conjecture over fields of characteristic zero,
stated as the finite-dimensional consequence of left Noetherianity. -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (L : Type v) [LieRing L] [LieAlgebra K L],
      IsNoetherianRing (UniversalEnvelopingAlgebra K L) → Module.Finite K L := by
  sorry

end OMA.S_arxiv_2605_18116
