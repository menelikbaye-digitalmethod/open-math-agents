import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.GDelta.Basic

/-!
# On the uncountability of a subset of U-numbers of type at most m

Source: https://mathoverflow.net/questions/179522

A real number `ξ` is an `m`-ultra number if there exists a sequence `(α_n)` of degree-`m` real
algebraic numbers such that `|ξ - α_n| < (exp^[3] (H(α_n)))^(-n)` for all `n`, where `H(α_n)` is
the height of the minimal polynomial of `α_n` over `ℤ` and `exp^[3]` is the 3-iterated real
exponential. We formalize the statement that for every `m ≥ 1`, the set `U_{m-ultra}` is dense
`Gδ` in `ℝ` and uncountable.
-/

namespace OMA.S_mo_179522

/-- The height of an integer polynomial: the maximum of the absolute values of its coefficients. -/
def polyHeight (P : Polynomial ℤ) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup (fun i => (P.coeff i).natAbs)

/-- `P` is a minimal polynomial over `ℤ` of a degree-`m` real algebraic number `α`. -/
def IsAlgDegree (m : ℕ) (α : ℝ) (P : Polynomial ℤ) : Prop :=
  Irreducible P ∧ P.natDegree = m ∧ Polynomial.aeval α P = 0

/-- The set `U_{m-ultra}` of real `m`-ultra numbers. -/
def UmUltra (m : ℕ) : Set ℝ :=
  {ξ : ℝ | ∃ (α : ℕ → ℝ) (P : ℕ → Polynomial ℤ),
    ∀ n : ℕ, IsAlgDegree m (α n) (P n) ∧
      |ξ - α n| < (Real.exp (Real.exp (Real.exp (polyHeight (P n) : ℝ)))) ^ (-(n : ℝ))}

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      IsGδ (UmUltra m) ∧ Dense (UmUltra m) ∧ Uncountable (UmUltra m) := by
  sorry

end OMA.S_mo_179522
