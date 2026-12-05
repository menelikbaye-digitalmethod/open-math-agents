import Mathlib

/-!
# Can geometric point counting detect prime powers?

Gjergji Zaimi asks whether each positive integer that is not a prime power
can be distinguished from finite-field cardinalities by the negative value
of a realizable counting polynomial.

Source: https://mathoverflow.net/questions/377377
Formalization: @CBaquero
-/

namespace OMA.S_mo_377377

open AlgebraicGeometry CategoryTheory

/-- A single separated scheme of finite type over the integers has counting
polynomial `P` over every finite field. Since the spectrum of the integers is
terminal, morphisms of schemes from the spectrum of `K` are its `K`-points. -/
def Realizable (P : Polynomial ℤ) : Prop :=
  ∃ X : Scheme.{0}, IsSeparated (specZIsTerminal.from X) ∧
    LocallyOfFiniteType (specZIsTerminal.from X) ∧ QuasiCompact (specZIsTerminal.from X) ∧
    ∀ (K : Type) [Field K] [Finite K],
      Finite (Spec (CommRingCat.of K) ⟶ X) ∧
      (Nat.card (Spec (CommRingCat.of K) ⟶ X) : ℤ) = P.eval (Nat.card K : ℤ)

theorem main : ∀ n : ℕ, 0 < n → ¬ IsPrimePow n →
    ∃ P : Polynomial ℤ, Realizable P ∧ P.eval (n : ℤ) < 0 := by
  sorry

end OMA.S_mo_377377
