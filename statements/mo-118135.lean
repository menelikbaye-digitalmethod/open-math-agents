import Mathlib

/-!
# Covering all but k points with affine subspaces

Source: https://mathoverflow.net/questions/118135
Credit: @jaredwilder

READING CHOICES:
- The ambient vector space is the full n-dimensional vector space over ZMod 2.
- An affine subspace has codimension d precisely when it is nonempty and its direction has finrank n-d.
- Families are finite sets of distinct flats; repetition cannot improve a minimum covering.
- Exactly k points remain uncovered, including k=0 and the empty family when k=2^n.
- The general answer is an exact finite inclusion-exclusion criterion for every family size m. Its least feasible m gives the requested minimum, and k is possible precisely if the criterion holds for some m. No polynomial-time or simple closed-form requirement is in the question.
- The expression uses only counts of individual flats avoiding a specified point set, binomial coefficients and point-subset sums, not a search over covering families.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_118135

abbrev V (n : ℕ) := Fin n → ZMod 2

noncomputable def flats (n d : ℕ) : Finset (Finset (V n)) := by
  classical
  exact univ.filter fun F => ∃ A : AffineSubspace (ZMod 2) (V n),
    (A : Set (V n)).Nonempty ∧ Module.finrank (ZMod 2) A.direction = n-d ∧
    (F : Set (V n)) = (A : Set (V n))

noncomputable def avoid (n d : ℕ) (B : Finset (V n)) : Finset (Finset (V n)) := by
  classical
  exact (flats n d).filter fun F => Disjoint F B

noncomputable def exactCount (n d m : ℕ) (B : Finset (V n)) : ℤ :=
  ∑ C ∈ (univ \ B).powerset, (-1 : ℤ)^C.card *
    ((avoid n d (B ∪ C)).card.choose m : ℤ)

/-- A size-m cover with precisely k omitted points exists exactly when the indicated explicit finite sum is positive for some k-point set. Thus its least feasible m is the minimum asked for, and the possible k are obtained by checking m from zero through the number of flats. -/
theorem main : ∀ n d k m : ℕ, d ≤ n → k ≤ 2^n →
    ((∃ H : Finset (Finset (V n)), H ⊆ flats n d ∧ H.card = m ∧
      (univ \ H.biUnion id).card = k) ↔
    (∃ B : Finset (V n), B.card = k ∧ 0 < exactCount n d m B)) := by
  sorry

end OMA.S_mo_118135
