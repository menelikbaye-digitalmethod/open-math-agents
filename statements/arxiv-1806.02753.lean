import Mathlib

/-!
# Overlap of translates of two-point sets with the same gap

Kate Juschenko, *Liouville property of strongly transitive actions*, Section 3,
the translation-overlap limit in the proof of Theorem 3.
https://arxiv.org/abs/1806.02753

In the natural-number setting of the proof, consider two two-point sets with the
same positive gap. The proportion of translates they share under the first n
positive powers of the unit translation tends to one. An increasing pair
represents its underlying two-point set.
-/

namespace OMA.S_arxiv_1806_02753

open Filter Topology

def shiftedPairs (a gap n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc a (a + n)).map
    ⟨fun x => (x, x + gap), fun _ _ h => congrArg Prod.fst h⟩

theorem main : ∀ (a b gap : ℕ), 0 < gap →
    Tendsto (fun n : ℕ => ((shiftedPairs a gap n ∩ shiftedPairs b gap n).card : ℝ) / n)
      atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_1806_02753
