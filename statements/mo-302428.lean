import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.Content

/-!
# Diagonalizability from basis-vector minimal polynomials

Source: https://mathoverflow.net/questions/302428
Credit: @MMexicann
-/

open scoped BigOperators Polynomial
open Polynomial

namespace OMA.S_mo_302428

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

noncomputable local instance statementFieldDecEq : DecidableEq K := Classical.decEq K

theorem main :
    ∀ (T : Module.End K V) (b : Module.Basis ι K V) (p : ι → K[X]),
    (∀ i, (p i).Monic) →
    (∀ i q, p i ∣ q ↔ aeval T q (b i) = 0) →
    minpoly K T = Finset.univ.lcm p ∧
      ((⨆ μ : K, T.eigenspace μ) = ⊤ ↔ ∀ i, (p i).Splits ∧ Squarefree (p i)) := by
  sorry

end OMA.S_mo_302428
