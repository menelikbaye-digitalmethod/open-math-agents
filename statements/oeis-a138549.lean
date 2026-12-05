import Mathlib

/-!
# OEIS A138549

Moment sequence of the `t^2` coefficient in `det(tI - A)` for a random matrix `A` in `USp(6)`:
for each listed term (offset 0, `n ≤ 22`), `a(n)` is the `n`-th moment of this coefficient
with respect to the Haar probability measure on `USp(6)`.

The source's remark about L-polynomials of genus 3 curves depends on an unspecified
generalized Sato-Tate conjecture and "almost all" curves; it is not formalized.

Source: https://oeis.org/A138549

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a138549

/-- The listed terms, starting at offset 0. -/
def terms : List ℕ :=
  [1, 1, 2, 5, 16, 62, 282, 1459, 8375, 52323, 350676, 2493846,
    18659787, 145918295, 1186129168, 9978055080, 86545684565,
    771571356565, 7051538798490, 65913863945775, 628919704903746,
    6114899366942556, 60492393411513722]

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
            ((A.1.1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).charpoly.coeff 2) ^ (n : ℕ) ∂μ
          = (terms.get n : ℂ) := by
  sorry

end OMA.S_oeis_a138549
