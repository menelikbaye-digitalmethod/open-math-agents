import Mathlib

/-!
# The four-term projection onto a virtual-dimension residue class

L. Göttsche, M. Kool, and R. A. Williams, *Verlinde formulae on complex surfaces:
K-theoretic invariants*, roots-of-unity projection in the proof of Proposition 4.1.
https://arxiv.org/abs/1903.03869

For the shift r, the sum of the four rotations of a series weighted by i^(kr),
divided by four, keeps exactly the coefficients of degrees congruent to -r.
The integer shift is written using its least nonnegative representative in the weights.
-/

namespace OMA.S_arxiv_1903_03869

open PowerSeries

theorem main : ∀ (f : PowerSeries ℂ) (r : ℤ),
    (∑ k ∈ Finset.range 4, C (Complex.I ^ (k * (r % 4).toNat) / 4) *
        rescale (Complex.I ^ k) f) =
      mk (fun n => if ((n : ℤ) + r) % 4 = 0 then coeff n f else 0) := by
  sorry

end OMA.S_arxiv_1903_03869
