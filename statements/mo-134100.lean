import Mathlib

/-!
# Convergence of averages of successive operator products

Source: MathOverflow question 134100 (https://mathoverflow.net/questions/134100).
For operators converging in norm to T and a vector h fixed by T, sufficient
conditions are that the ordered prefix products are uniformly bounded and the
defects (Tₙ − T)h have summable norms. This applies in particular to contractions
with summable operator-norm errors. The result works on real Banach spaces.
-/

namespace OMA.S_mo_134100

open Filter
open scoped Topology

def prefixProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n + 1 => (prefixProduct A n).comp (A n)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (A : ℕ → E →L[ℝ] E) (h : E),
      T h = h → Tendsto A atTop (𝓝 T) →
      (∃ C : ℝ, ∀ n, ‖prefixProduct A n‖ ≤ C) →
      Summable (fun n ↦ ‖A n h - T h‖) →
      ∃ l : E, Tendsto
        (fun n : ℕ ↦ (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n, prefixProduct A (i + 1) h)
        atTop (𝓝 l) := by
  sorry

end OMA.S_mo_134100
