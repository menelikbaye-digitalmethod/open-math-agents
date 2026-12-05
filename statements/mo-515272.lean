import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Real zero accumulation sets of polynomial recurrences

Source: John C, https://mathoverflow.net/questions/515272
Credit: @OriRune

The coefficient field is any subfield of the real algebraic numbers. The conjecture
concerns limits of real zeros at strictly increasing sequence indices, with no
nondegeneracy assumption on the recurrence. Lean index `0` represents source index `1`.
-/

namespace OMA.S_mo_515272

open Filter
open scoped BigOperators Topology

/-- The coefficient `a i` multiplies the term with lag `i.val + 1`. -/
def SatisfiesRecurrence {K : Subfield ℝ} {m : ℕ}
    (P : ℕ → Polynomial K) (a : Fin m → Polynomial K) : Prop :=
  ∀ n : ℕ, P (n + m) = ∑ i : Fin m, a i * P (n + (m - (i.val + 1)))

/-- The real zeros may repeat. The indices of the polynomials must strictly increase. -/
def RealZeroLimits (K : Subfield ℝ) (P : ℕ → Polynomial K) : Set ℝ :=
  {x | ∃ (j : ℕ → ℕ) (y : ℕ → ℝ), StrictMono j ∧
    (∀ k, (P (j k)).eval₂ K.subtype (y k) = 0) ∧ Tendsto y atTop (𝓝 x)}

/-- A finite union of sets defined by finitely many polynomial equalities and strict
inequalities with coefficients in `K`. -/
def SemialgebraicOver (K : Subfield ℝ) (S : Set ℝ) : Prop :=
  ∃ (r : ℕ) (eqs pos : Fin r → List (Polynomial K)),
    S = ⋃ i : Fin r, {x : ℝ | (∀ f ∈ eqs i, f.eval₂ K.subtype x = 0) ∧
      ∀ g ∈ pos i, 0 < g.eval₂ K.subtype x}

theorem main :
    ∀ (K : Subfield ℝ), (∀ x : K, IsAlgebraic ℚ (x : ℝ)) →
      ∀ (m : ℕ), 0 < m → ∀ (P : ℕ → Polynomial K) (a : Fin m → Polynomial K),
        SatisfiesRecurrence P a → SemialgebraicOver K (RealZeroLimits K P) := by
  sorry

end OMA.S_mo_515272
