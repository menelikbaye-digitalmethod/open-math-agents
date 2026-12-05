import Mathlib

/-! # Weakening of weak Lefschetz theorem
Source: https://mathoverflow.net/questions/409207

An algebraic sufficient condition, applicable to the homology map of any closed
immersion, is a left inverse up to an integer coprime to p. It may also be applied
to the induced map on homology modulo torsion, to detect divisibility of the
non-torsion part. No smoothness or irreducibility is needed for this criterion.
Here coprimality is expressed over the integers (equivalently by Bezout).
-/
namespace OMA.S_mo_409207

theorem main :
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (f : A →+ B) (g : B →+ A) (p : ℕ) (d : ℤ),
      p.Prime → IsCoprime d (p : ℤ) →
      (∀ x : A, g (f x) = d • x) →
      ∀ x : A, (¬ ∃ y : A, (p : ℤ) • y = x) →
        ¬ ∃ y : B, (p : ℤ) • y = f x := by
  sorry

end OMA.S_mo_409207
