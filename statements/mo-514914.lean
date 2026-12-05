import Mathlib

/-!
# Logarithmic diameter of finite simple linear groups

Breuillard, Conjecture 4.5 of *Diophantine geometry and uniform growth of
finite and infinite groups*, discussed at MathOverflow #514914.
https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/BreuillardICMtalk.pdf
https://mathoverflow.net/questions/514914/what-are-the-best-known-results-towards-logarithmic-diameter-conjecture-opera

The finite simple groups are nonabelian, as in the surrounding discussion
of Babai's conjecture. The diameter bound is expressed as a bound on the
length of a word in the symmetric generating set for each group element.
-/

namespace OMA.S_mo_514914

universe u

theorem main : ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type u) [Field K] (G : Subgroup (Matrix.GeneralLinearGroup (Fin d) K))
      [Finite G] [IsSimpleGroup G],
      (∃ x y : G, x * y ≠ y * x) →
      ∀ S : Finset G, (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        ∀ g : G, ∃ word : List G, (∀ x ∈ word, x ∈ S) ∧ word.prod = g ∧
          (word.length : ℝ) ≤ C * Real.log (Nat.card G : ℝ) := by
  sorry

end OMA.S_mo_514914
