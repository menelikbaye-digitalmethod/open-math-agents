import Mathlib

/-!
# Conjugate Poisson kernel as a mixture of truncated Hilbert kernels

Guixiang Hong, Wei Liu, and Tao Ma, *Vector-valued q-variational
inequalities for averaging operators and Hilbert transform*,
the kernel identity in the proof of Lemma 3.4.
https://arxiv.org/abs/1907.11633

The conjugate Poisson kernel at scale ε is the integral of the
truncated Hilbert kernels at scales εy against 2y/(1+y²)² dy.
This is the pointwise identity used before interchanging the integrals.
-/

namespace OMA.S_arxiv_1907_11633

open MeasureTheory Set

theorem main : ∀ ε x : ℝ, 0 < ε → x ≠ 0 →
    1 / Real.pi * (x / (ε ^ 2 + x ^ 2)) =
      1 / Real.pi * (∫ y in Ioi (0 : ℝ),
        ({y : ℝ | |x| > ε * y}).indicator
          (fun y => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y) := by
  sorry

end OMA.S_arxiv_1907_11633
