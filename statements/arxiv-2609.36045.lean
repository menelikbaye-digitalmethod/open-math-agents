import Mathlib

/-!
# Prime density of simultaneous ordinarity of two level-14 newforms

Source: https://arxiv.org/abs/2609.36045 (Conjecture 10.4)

The normalized newforms 14.4.a.a and 14.2.a.a are specified by their initial
coefficients through their respective Sturm bounds (8 and 4). The density
is relative to all rational primes.
-/

namespace OMA.S_arxiv_2609_36045

/-- Match the coefficients at indices 1 through the length of the list. -/
def HasCoefficients (a : ℕ → ℤ) (initial : List ℤ) : Prop :=
  ∀ i : Fin initial.length, a (i.val + 1) = initial.get i

noncomputable def ordinaryProportion (a b : ℕ → ℤ) (N : ℕ) : ℝ :=
  (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ 5 < p ∧ p ≠ 7 ∧
    ¬ (p : ℤ) ∣ a p * b p} : ℝ) /
    (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime} : ℝ)

theorem main :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 14) 4)
      (g : CuspForm (CongruenceSubgroup.Gamma0 14) 2) (a b : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = (a n : ℂ)) ∧
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n = (b n : ℂ)) ∧
      HasCoefficients a [1, -2, 8, 4, -14, -16, -7, -8] ∧
      HasCoefficients b [1, -1, -2, 1] ∧
      Filter.Tendsto (ordinaryProportion a b) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2609_36045
