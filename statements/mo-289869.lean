import Mathlib

/-!
# Schauder basis L^p(R)

Source: https://mathoverflow.net/questions/289869
Credit: @pankajarm

What is stated: It is false that for every p in [1, infinity) and every orthonormal basis
{e_n}_{n=0}^infinity of the Hilbert space L^2(R) whose elements all lie in L^p(R), the sequence
{e_n}_{n=0}^infinity is a Schauder basis of L^p(R).

Reading choices: We formalize L^2(R) and L^p(R) as real-valued Lp spaces MeasureTheory.Lp R p volume
with respect to Lebesgue measure on R, with p in ENNReal satisfying Fact (1 <= p) and p != top
(avoiding the non-separable p = infinity case). An orthonormal basis of L^2(R) indexed by N is a
HilbertBasis N R (Lp R 2 volume), membership in L^p(R) is MemLp (b n) p volume, and the Schauder
basis property is that every f in Lp R p volume has a unique scalar sequence c : N -> R whose
partial sums converge to f in Lp R p volume.

Asks left out: The reference request at the end of the post.

How it is settled: Refuted for p = 1 using the Haar wavelet orthonormal basis of L^2(R), indexed
by N via an equivalence N equiv Z x Z. Each Haar wavelet is compactly supported and bounded, hence
lies in L^1(R), and has integral zero on R. Since integration is continuous on L^1(R), every
L^1-limit of finite linear combinations of Haar wavelets has integral zero, so the indicator of
[0, 1] cannot be expanded as a convergent series in L^1(R).
-/

namespace OMA.S_mo_289869

theorem main :
    ¬ ∀ (p : ENNReal) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ (b : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
        (hmem : ∀ n, MeasureTheory.MemLp (b n) p MeasureTheory.volume),
        ∀ (f : MeasureTheory.Lp ℝ p MeasureTheory.volume),
          ∃! (c : ℕ → ℝ),
            Filter.Tendsto
              (fun N => ∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n))
              Filter.atTop (nhds f) := by
  sorry

end OMA.S_mo_289869
