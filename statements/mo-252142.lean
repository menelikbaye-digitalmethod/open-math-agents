import Mathlib

/-!
# Hamming weights of special vectors

Source: https://mathoverflow.net/questions/252142 (Ted90, 14 October 2016)
Credit: @sobrien032

Question: "Can $w(\Lambda)$ be bounded purely in function of $r$ (independently of $s$)? Or is it
possible to create a family of $\Lambda$ of rank $r$, with bigger and bigger s, with $w(\Lambda)$
arbitrarily large?"

`main` states that one bound depending only on the rank works for all the lattices in the question.

Conventions:
* The integer coordinates are indexed by `Fin s` in place of the labels 1 through s. A
  sublattice is a `ℤ`-submodule of these vectors, contained in the kernel of `coordinateSum`.
  Its rank is `Module.finrank ℤ`. The source imposes no saturation condition. We require
  `0 < r` and `r < s`, which also imply `0 < s`.
* `Special` requires a distinct partner in the same lattice, reading “another” literally.
  Equality wherever either coordinate is negative gives both equality of negative supports
  and equality of the values there. Requiring the partner to vanish on the first vector's
  positive support gives the positive-support condition in the source. The exchanged
  positive-support condition follows from these clauses.
* Mathlib's `hammingNorm` counts nonzero coordinates. `specialWeights` filters the integers
  from 0 through s inclusive, so each attained weight is counted once.
* The unbounded family is the alternative to the bound. For each fixed rank and fixed ambient
  dimension, all weights lie between 0 and s, so unbounded weight counts force unbounded s.
  The motivation and the remarks on small ranks are background and ask no additional question.
-/

namespace OMA.S_mo_252142

/-- Sum of the coordinates of an integer vector. -/
def coordinateSum (s : ℕ) : (Fin s → ℤ) →ₗ[ℤ] ℤ :=
  ∑ i : Fin s, LinearMap.proj i

/-- A lattice vector with a distinct partner as specified in the question. -/
def Special {s : ℕ} (Λ : Submodule ℤ (Fin s → ℤ)) (x : Fin s → ℤ) : Prop :=
  x ∈ Λ ∧ ∃ y ∈ Λ, y ≠ x ∧
    (∀ i, (x i < 0 ∨ y i < 0) → x i = y i) ∧
    (∀ i, 0 < x i → y i = 0)

open Classical in
/-- The distinct weights attained by special vectors. -/
noncomputable def specialWeights {s : ℕ} (Λ : Submodule ℤ (Fin s → ℤ)) : Finset ℕ :=
  (Finset.range (s + 1)).filter (fun w => ∃ x, Special Λ x ∧ hammingNorm x = w)

/-- A single function of rank bounds the number of distinct special weights. -/
theorem main : ∃ B : ℕ → ℕ, ∀ (r s : ℕ), 0 < r → r < s →
    ∀ Λ : Submodule ℤ (Fin s → ℤ), Λ ≤ (coordinateSum s).ker →
      Module.finrank ℤ Λ = r → (specialWeights Λ).card ≤ B r := by
  sorry

end OMA.S_mo_252142
