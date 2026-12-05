import Mathlib
/-! # Every curve is a Hurwitz space in infinitely many ways
https://mathoverflow.net/questions/90912

Use the intrinsic degree grading: the degree-n presentations are components of the
single finite-type curve H_n, so there are finitely many. Keep *all* presentations
of least covering degree for their underlying curve. Here H and C are the two sets
of isomorphism classes, and the result is stated uniformly in the graded family.
-/
namespace OMA.S_mo_90912

def leastDegreeSet {H C : Type*} (curve : H → C) (degree : H → ℕ) : Set H :=
  {h | ∀ k, curve k = curve h → degree h ≤ degree k}

theorem main : ∀ {H C : Type*} (curve : H → C) (degree : H → ℕ),
    Function.Surjective curve → (∀ n, Set.Finite {h | degree h = n}) →
    (∀ c, ∃ h ∈ leastDegreeSet curve degree, curve h = c) ∧
    ∀ c, Set.Finite {h | h ∈ leastDegreeSet curve degree ∧ curve h = c} := by sorry
end OMA.S_mo_90912
