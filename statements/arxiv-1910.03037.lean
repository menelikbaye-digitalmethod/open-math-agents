import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Frantzen, Non-openness of v-adic Galois representation for A-motives.
The square-class calculation proved in Example 5.4 for the squared
Carlitz character: the constant coefficient detects square units,
and the square subgroup has index two in odd characteristic.
-/

namespace OMA.S_arxiv_1910_03037

theorem main : ∀ {k : Type*} [Field k] [Finite k], ringChar k ≠ 2 →
    let squares := (powMonoidHom 2 : kˣ →* kˣ).range
    let seriesSquares := (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range
    let reduction := Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom)
    seriesSquares = squares.comap reduction ∧ seriesSquares.index = 2 := by
  sorry

end OMA.S_arxiv_1910_03037
