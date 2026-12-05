import Mathlib

/-!
# Dual curve of a plane torus singularity

Yuji Okitani, *Microlocal Perverse Schobers and Radon Transform*,
Section 9.2, the identification of the dual of C(m,n) with C(n-m,n) up to rescaling.
https://arxiv.org/abs/2609.19692

For the curve y^m = x^n, write a tangent line as Y = aX - b.
At a point with x ≠ 0 the slope is a = (n/m)(y/x), and b = ((n-m)/m)y.
After dividing each dual coordinate by its respective nonzero scalar, the
closure of these tangent-line coordinates is exactly b^(n-m) = a^n.
-/

namespace OMA.S_arxiv_2609_19692

def normalizedTangents (m n : ℕ) : Set (ℂ × ℂ) :=
  (fun p : ℂ × ℂ ↦ (p.2 / p.1, p.2)) ''
    {p | p.1 ≠ 0 ∧ p.2 ^ m = p.1 ^ n}

theorem main :
    ∀ (m n : ℕ), 0 < m → m < n → closure (normalizedTangents m n) =
      {p : ℂ × ℂ | p.2 ^ (n - m) = p.1 ^ n} := by
  sorry

end OMA.S_arxiv_2609_19692
