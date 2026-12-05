import Mathlib

/-!
# Fourth-root filter for formal power series

Lothar Göttsche and Martijn Kool, *A rank 2 Dijkgraaf-Moore-Verlinde-Verlinde
formula*, equation (17) in Section 7.
https://arxiv.org/abs/1801.01878

For any formal power series ψ over a complex algebra and any integer α, the weighted
average of the four substitutions x ↦ iᵏx retains exactly the terms of ψ
whose exponents are congruent to α modulo four.
-/

namespace OMA.S_arxiv_1801_01878

open PowerSeries
open scoped BigOperators

theorem main : ∀ {R : Type*} [CommRing R] [Algebra ℂ R]
    (ψ : PowerSeries R) (α : ℤ),
    (∑ k ∈ Finset.range 4,
      C (algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4)) *
        rescale (algebraMap ℂ R (Complex.I ^ k)) ψ) =
    PowerSeries.mk (fun n => if (n : ℤ) ≡ α [ZMOD 4] then coeff n ψ else 0) := by
  sorry

end OMA.S_arxiv_1801_01878
