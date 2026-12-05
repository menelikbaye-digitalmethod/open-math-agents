import Mathlib

namespace OMA.S_mo_478653

open scoped BigOperators

def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

noncomputable def quadraticSum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (q : QuadraticForm (ZMod 2) V) : ℤ := by
  letI := Fintype.ofFinite V
  exact ∑ x : V, sign (q x)

noncomputable def radicalSum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (q : QuadraticForm (ZMod 2) V) : ℤ := by
  classical
  letI := Fintype.ofFinite V
  exact ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then sign (q x) else 0

/-- The quadratic exponential sum over a binary linear subspace has squared
magnitude given by the size of the subspace times the sum over the radical of
the polar form restricted to the subspace. -/
theorem main :
    ∀ (n : ℕ) (S : Submodule (ZMod 2) (Fin n → ZMod 2))
      (q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)),
      quadraticSum (q.comp S.subtype) ^ 2 =
        (Nat.card S : ℤ) * radicalSum (q.comp S.subtype) := by
  sorry

end OMA.S_mo_478653
