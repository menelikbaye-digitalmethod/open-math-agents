import Mathlib

/-!
# Natural density of the nonzero harmonic factorial residues

Source: Leroy Quet, [OEIS A091529](https://oeis.org/A091529) (January 2004),
with the residue as in [OEIS A091528](https://oeis.org/A091528). OEIS, CC BY-SA 4.0.
The source conjectures that the density decreases. We give this a precise asymptotic
interpretation: the set of positive indices with a nonzero residue has natural density zero.
This is not monotonicity of individual blocks of one hundred indices: the reported block
counts are not monotone. The sum below expands `H(k) k!` into integer summands, since every
integer `j` from 1 to `k` divides `k!`.
Formalization: AndrewG179.
-/

namespace OMA.S_oeis_a091529
open Filter Topology

def residue (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
    (k.factorial / j) * (n-k).factorial) % (n+1)

theorem main : Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ))
    atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a091529
