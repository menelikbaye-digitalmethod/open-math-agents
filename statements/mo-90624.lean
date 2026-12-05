import Mathlib

namespace OMA.S_mo_90624

/-- Descent of integral closedness defined by left monic power relations in a
common division ring. This is a ring-theoretic property that can be checked
on any family of Ore localizations whose intersection is the original ring:
in fact the stronger assertion for arbitrary overring intersections holds.
In the commutative case the displayed property is integral closedness in the
ambient field; in the noncommutative case the coefficients are explicitly on
the left. No equivalence with the module-finite-extension formulation is claimed.

Source: Ring properties which can be checked on sufficiently many Ore localizations,
https://mathoverflow.net/questions/90624 -/
theorem main :
    ∀ {D : Type*} [DivisionRing D] {ι : Type*} (R : Subring D)
      (L : ι → Subring D),
      (⨅ i, L i) = R →
      (∀ i (x : D),
        (∃ n : ℕ, 0 < n ∧
          ∃ a : Fin n → D,
            (∀ k, a k ∈ L i) ∧
            x ^ n = ∑ k, a k * x ^ (k : ℕ)) → x ∈ L i) →
      ∀ (x : D),
        (∃ n : ℕ, 0 < n ∧
          ∃ a : Fin n → D,
            (∀ k, a k ∈ R) ∧
            x ^ n = ∑ k, a k * x ^ (k : ℕ)) →
        x ∈ R := by sorry

end OMA.S_mo_90624
