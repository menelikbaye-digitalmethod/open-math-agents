import Mathlib
/-! # Compactness modulo symmetries of critical NLS solution
https://mathoverflow.net/questions/268417

Abstract version for the symmetry action on profiles: the Hilbert space is complete,
symmetries act isometrically and each orbit is closed. The index type is the forward
time interval; no equation or continuity in time is needed for this implication. -/
namespace OMA.S_mo_268417
open Set
theorem main : ∀ (X G T : Type*) [MetricSpace X] [CompleteSpace X] [Group G]
    [MulAction G X] [IsIsometricSMul G X] (u : T → X),
    (∀ t, IsClosed (range fun g : G => g • u t)) →
    (¬ ∃ a : T → G, IsCompact (closure (range fun t => a t • u t))) →
    ∃ ε > (0:ℝ), ∃ t : ℕ → T, ∀ m n, m ≠ n → ∀ g : G,
      ε ≤ dist (g • u (t m)) (u (t n)) := by sorry
end OMA.S_mo_268417
