import Mathlib

/-!
# Comparing the two inductive antipodal bounds

E. Makai Jr., H. Martini, M. H. Nguyên, V. Soltan, and I. Talata,
*On the number of antipodal or strictly antipodal pairs of points in finite
subsets of ℝᵈ, III*, Lemma 2.17.
https://arxiv.org/abs/2103.13182

The quadratic expression for the lower bound is integer valued and
decreases with the excess number of points. The comparison in this lemma
selects the smaller of the two estimates in the induction for Theorem 2.18.
-/

namespace OMA.S_arxiv_2103_13182

def bound (d k : ℤ) : ℚ := ((d : ℚ) + k) * ((d : ℚ) - k + 1) / 2

theorem main : ∀ (d : ℤ), 4 ≤ d →
    (∀ k : ℤ, ∃ z : ℤ, bound d k = z) ∧
    StrictAntiOn (bound d) (Set.Icc (1 : ℤ) (d - 1)) ∧
    ∀ k : ℤ, 2 ≤ k → k ≤ d - 2 →
      bound (d - 1) (k - 1) * ((d : ℚ) + k) / ((d : ℚ) + k - 2) ≤
        bound (d - 1) k + ((d : ℚ) + k - 1) := by
  sorry

end OMA.S_arxiv_2103_13182
