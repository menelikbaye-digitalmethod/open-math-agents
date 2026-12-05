import Mathlib

/-!
# MathOverflow 388593

Source: https://mathoverflow.net/questions/388593

Let `L` be a perfect field whose absolute Galois group is topologically
isomorphic to the `p`-adic integers. Does `L` contain a quasi-finite
subfield over which `L` is algebraic?

Following the comment of YCor on the source thread, a field is
quasi-finite when its absolute Galois group is topologically isomorphic
to the profinite completion of `ℤ`.
-/

open Field

namespace OMA.S_mo_388593

instance (p : {p : ℕ // Nat.Prime p}) : Fact p.1.Prime := ⟨p.2⟩

/-- The profinite completion of `ℤ`, realized as the product of the rings
of `p`-adic integers. -/
abbrev ZHat : Type :=
  ∀ p : {p : ℕ // Nat.Prime p}, PadicInt p.1

/-- A field is quasi-finite when its absolute Galois group is
topologically isomorphic to `ℤ-hat`. -/
def IsQuasiFiniteField (K : Type) [Field K] : Prop :=
  Nonempty (absoluteGaloisGroup K ≃ₜ* Multiplicative ZHat)

theorem main :
    ∀ (L : Type) [Field L] [PerfectField L] (p : ℕ) [Fact p.Prime],
      Nonempty (absoluteGaloisGroup L ≃ₜ* Multiplicative (PadicInt p)) →
        ∃ K : Subfield L,
          Algebra.IsAlgebraic (↥K) L ∧
            IsQuasiFiniteField K := by
  sorry

end OMA.S_mo_388593
