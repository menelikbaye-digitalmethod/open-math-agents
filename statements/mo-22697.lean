import Mathlib

/-! Leandro, MathOverflow 22697 (2010), https://mathoverflow.net/questions/22697:
“Can we determine lower bounds for the ratio decay [...]?”  The author's edit
asks for lower bounds on the entries of the Toeplitz matrix with A² ≤ K A
entrywise, and explicitly requires positivity. We retain the two summability
conditions, standard ℓ¹ lattice distance, and the same K for every entry.
Only integer radii are sampled, but g itself is defined on all nonnegative
reals. We give a uniform lower bound on consecutive ratios and a Catalan
lower bound on every positive-radius entry; no optimality is asserted.
For background on subconvolutive weights see K. Gröchenig, Weight Functions
in Time-Frequency Analysis, §7 (arXiv:math/0611174). -/
namespace OMA.S_mo_22697

open scoped NNReal

def latticeNorm {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

theorem main : ∀ (d : ℕ), 0 < d → ∀ (g : ℝ≥0 → ℝ) (K : ℝ),
    (∀ t, 0 < g t) → 0 < K →
    Summable (fun z : Fin d → ℤ => g (latticeNorm z)) →
    (∀ x y : Fin d → ℤ, Summable (fun z => g (latticeNorm (x-z)) * g (latticeNorm (z-y)))) →
    (∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x-z)) * g (latticeNorm (z-y))) ≤
      K * g (latticeNorm (x-y))) →
    2 * g 0 < K ∧
    (∀ n : ℕ, g 1 / K ≤ g (n+1 : ℕ) / g n) ∧
    (∀ n : ℕ, (catalan n : ℝ) * g 1 ^ (n+1) / (K - 2*g 0)^n ≤ g (n+1 : ℕ)) := by sorry

end OMA.S_mo_22697
