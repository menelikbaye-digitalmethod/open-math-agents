import Mathlib

/-!
# OEIS A138540

Moment sequence of `tr(A)` for a random matrix `A` in `USp(6)`: for each listed term
(offset 0, `n ≤ 22`), `a(n)` is the `n`-th moment of the trace with respect to the Haar
probability measure on `USp(6)`.

The source's remark about unitarized Frobenius traces of almost all genus 3 curves depends
on an unspecified generalized Sato-Tate conjecture; it is not formalized.

Source: https://oeis.org/A138540

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a138540

/-- The listed terms, starting at offset 0. -/
def terms : List ℕ :=
  [1, 0, 1, 0, 3, 0, 14, 0, 84, 0, 594, 0, 4719, 0, 40898, 0, 379746, 0, 3715500,
    0, 37879980, 0, 399029346]

/-- `USp(6)`: the unitary symplectic `6 × 6` complex matrices.
The closure only supplies the subgroup structure, as this set is already a group. -/
def USp6 : Subgroup (Matrix.unitaryGroup (Fin 3 ⊕ Fin 3) ℂ) :=
  Subgroup.closure
    {A | (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) ∈ Matrix.symplecticGroup (Fin 3) ℂ}

theorem main :
    ∀ [MeasurableSpace USp6] [BorelSpace USp6] (μ : MeasureTheory.Measure USp6)
      [μ.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ],
      ∀ n : Fin terms.length,
        ∫ A : USp6,
            ((A.1.1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).trace) ^ (n : ℕ) ∂μ
          = (terms.get n : ℂ) := by
  sorry

end OMA.S_oeis_a138540
