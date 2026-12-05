import Mathlib

/-!
# Uniform continuity of the cosine and sine of the angle

Yuen-Kwok Chan, *A Constructive Brownian Limit Theorem*, Lemma 5.
https://arxiv.org/abs/2203.10687

For each positive lower bound r on the lengths of both vectors,
the cosine and sine of their unsigned angle are uniformly continuous.
The domain is the product of the two regions outside the open ball of radius r.
-/

namespace OMA.S_arxiv_2203_10687

def angleDomain (m : ℕ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖}

theorem main : ∀ (m : ℕ), 2 ≤ m → ∀ (r : ℝ), 0 < r →
    UniformContinuousOn
      (fun p => Real.cos (InnerProductGeometry.angle p.1 p.2)) (angleDomain m r) ∧
    UniformContinuousOn
      (fun p => Real.sin (InnerProductGeometry.angle p.1 p.2)) (angleDomain m r) := by
  sorry

end OMA.S_arxiv_2203_10687
