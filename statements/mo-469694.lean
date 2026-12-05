import Mathlib

/-!
# Late separation for nearby points under exponential orbit separation

Source: https://mathoverflow.net/questions/469694

The third question asks whether there are pairs whose initial distances
tend to zero and whose separation times stay a positive fraction of the
corresponding orbit lengths, in the liminf sense.

Formalization notes
* The source fixes a continuous self-map of a compact metric space and
  a sequence of orbit lengths tending to infinity.
* For each orbit length the finite set witnesses the stated lower bound
  on the maximum size of an epsilon-separated set. The iterate indices
  in this hypothesis range from zero to one less than the orbit length.
* The conclusion uses the third question's range from one to the orbit
  length. A positive eventual lower bound on the ratio expresses the
  requested strictly positive liminf.
* The sequence of real upper bounds on the initial distances is
  quantified explicitly, as in the question.
-/

namespace OMA.S_mo_469694

open Filter
open scoped Topology

theorem main :
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (g : X → X)
    (_hg : Continuous g) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (K : ℕ → Finset X)
    (hsize : ∀ k, Real.exp (c * (n k : ℝ)) < ((K k).card : ℝ))
    (hsep : ∀ k, ∀ x ∈ K k, ∀ y ∈ K k, x ≠ y →
      ∃ i < n k, ε < dist (g^[i] x) (g^[i] y)),
    ∃ (x y : ℕ → X) (t : ℕ → ℕ) (a : ℕ → ℝ),
      Tendsto a atTop (𝓝 0) ∧
      (∀ k, x k ≠ y k ∧ 1 ≤ t k ∧ t k ≤ n k ∧
        ε < dist (g^[t k] (x k)) (g^[t k] (y k)) ∧ dist (x k) (y k) < a k) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ * (n k : ℝ) ≤ (t k : ℝ) := by
  sorry

end OMA.S_mo_469694
