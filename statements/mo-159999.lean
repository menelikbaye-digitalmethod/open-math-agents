import Mathlib

/-! Source: https://mathoverflow.net/questions/159999, question (a). -/

namespace OMA.S_mo_159999

open MvPolynomial

/-- The polynomial coordinates of the iterates, starting from the identity. -/
noncomputable def coordinates (F : Fin 2 → MvPolynomial (Fin 2) ℂ) :
    ℕ → Fin 2 → MvPolynomial (Fin 2) ℂ
  | 0 => X
  | k + 1 => fun i => eval₂Hom C (coordinates F k) (F i)

/-- A coordinate depends only on its own variable if its value is unchanged
whenever two points agree in that variable. Over `ℂ` this is equivalent to
being a univariate polynomial in that variable. -/
def Nonreducible (F : Fin 2 → MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ i, ∃ a b : Fin 2 → ℂ, a i = b i ∧ eval a (F i) ≠ eval b (F i)

theorem main : ∀ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
    Nonreducible F →
      Filter.Tendsto
        (fun k => Real.log (totalDegree (coordinates F k 0) : ℝ) /
          Real.log (totalDegree (coordinates F k 1) : ℝ))
        Filter.atTop (nhds 1) := by sorry

end OMA.S_mo_159999
