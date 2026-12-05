import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Finite-height primes in a countable-variable formal power series ring

Source: https://mathoverflow.net/questions/232601 (Pierre Matsumi)
Credit: @NoahWLono

The question is whether a
finite-height prime ideal in the countable-variable formal power series
ring over a prime field is finitely generated.

The author's clarification includes unrestricted sums such as X₁ + X₂ + ⋯.
We accordingly use all formal coefficient families on finite-support
monomials, rather than the union of the finite-variable power series rings.
-/

namespace OMA.S_mo_232601

theorem main : ∀ (p : ℕ), p.Prime →
    ∀ (P : Ideal (MvPowerSeries ℕ (ZMod p))), P.IsPrime →
      P.height < ⊤ → P.FG := by
  sorry

end OMA.S_mo_232601
