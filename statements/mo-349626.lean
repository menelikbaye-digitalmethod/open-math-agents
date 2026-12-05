import Mathlib

/-!
# Direct limits of compact surfaces with uniformly bounded topology

Source: https://mathoverflow.net/questions/349626
Credit: @jaredwilder

READING CHOICES:
- The source proposes that an increasing union of compact smooth surfaces
  with uniformly bounded genus and number of boundary components must look
  like a punctured compact surface with finitely many punctures.
- A negative answer is already witnessed by a sequence of smoothly bounded
  Euclidean closed disks. Each disk has genus zero and one boundary circle.
- Closed disks of center (a,0) and radius r are defined by
  (x-a)^2+y^2 ≤ r^2.
- The nested inclusions are explicitly quantified.
- Every punctured compact surface with finitely many punctures is locally
  compact. Thus it is sufficient to disprove local compactness of the union.
- The union inherits the standard subspace topology of the Euclidean plane.
  This is a natural topology for the literal union of the embedded surfaces.
- We state the universal local-compactness consequence restricted to this
  legitimate subclass of smooth compact surfaces. Its explicit disproof
  answers the original proposed universal classification negatively.
-/

namespace OMA.S_mo_349626

def circleDisk (a r : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1-a)^2+p.2^2 ≤ r^2}

/-- Increasing closed Euclidean disks need not have a locally compact union. -/
theorem main :
    ∀ c r : ℕ → ℝ, (∀ n, 0 < r n) →
      (∀ n, circleDisk (c n) (r n) ⊆ circleDisk (c (n+1)) (r (n+1))) →
      WeaklyLocallyCompactSpace
        {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)} := by
  sorry

end OMA.S_mo_349626
