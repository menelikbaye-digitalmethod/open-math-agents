import Mathlib

/-!
# Lines of a linear subspace are in a variety, the space is in the variety?

Source: https://mathoverflow.net/questions/231789

Use homogeneous coordinates on the linear space. The general points
of the irreducible quadric are expressed by their vanishing ideal:
every polynomial vanishing on their affine representatives is divisible
by its irreducible equation. Restriction to each indicated line is
substitution along a representative of that point and a direction.
The conclusion is that every equation of the variety restricts to
zero on the linear space.
-/

namespace OMA.S_mo_231789

noncomputable def along {k : Type*} [Field k] {n : ℕ}
    (p v : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X)

theorem main :
    ∀ {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ)
      (q : MvPolynomial (Fin (n + 1)) k)
      (equations : Set (MvPolynomial (Fin (n + 1)) k))
      (generalPoints : Set (Fin (n + 1) → k)),
      q.IsHomogeneous 2 → Irreducible q →
      (∀ f ∈ equations, ∃ d, f.IsHomogeneous d) →
      (∀ p ∈ generalPoints, p ≠ 0 ∧ MvPolynomial.eval p q = 0) →
      (∀ f, (∀ p ∈ generalPoints, MvPolynomial.eval p f = 0) → q ∣ f) →
      (∀ p ∈ generalPoints, ∃ v, along p v q ≠ 0 ∧ ∀ f ∈ equations, along p v f = 0) →
      ∀ f ∈ equations, f = 0 := by
  sorry

end OMA.S_mo_231789
