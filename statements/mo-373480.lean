import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.Monoid

/-!
For both questions in https://mathoverflow.net/questions/373480, take the
power series topology on polynomial automorphisms by recording each coefficient
of each generator image, with the coefficient field discrete. Since there are
finitely many variables, agreement through any fixed total degree gives the
same neighbourhood basis. The image of the coefficient inclusion is the
subring ℂ[t][x₁, …, xₙ] of ℂ(t)[x₁, …, xₙ]. In the second question, an
automorphism acts on a derivation by conjugation. A derivation of the larger
ring restricts to a derivation of the subring exactly when it sends that
subring into itself.

Formalization by @s66lem.
-/

namespace OMA.S_mo_373480

open MvPolynomial

abbrev K := RatFunc ℂ
abbrev B (n : ℕ) := MvPolynomial (Fin n) K
abbrev Aut (n : ℕ) := B n ≃ₐ[K] B n

local instance : TopologicalSpace K := ⊥

noncomputable abbrev powerSeriesTopology (n : ℕ) : TopologicalSpace (Aut n) :=
  TopologicalSpace.induced (fun (φ : Aut n) (i : Fin n) (m : Fin n →₀ ℕ) =>
    coeff m (φ (X i))) inferInstance

abbrev InA {n : ℕ} (p : B n) : Prop :=
  p ∈ Set.range (MvPolynomial.map (σ := Fin n) (algebraMap (Polynomial ℂ) K))

theorem main : ∀ n : ℕ,
    (∀ f : B n, @IsClosed (Aut n) (powerSeriesTopology n) {φ | InA (φ f)}) ∧
    (∀ D : Derivation K (B n) (B n), @IsClosed (Aut n) (powerSeriesTopology n)
      {φ | ∀ p : B n, InA p → InA (φ (D (φ.symm p)))}) := by
  sorry

end OMA.S_mo_373480
