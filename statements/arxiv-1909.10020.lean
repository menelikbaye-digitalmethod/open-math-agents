import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_1909_10020

abbrev HalfLine := Set.Ici (0 : ℝ)

abbrev Speed (lower upper α H : ℝ) :=
  {c : BoundedContinuousFunction HalfLine ℝ //
    (∀ t : HalfLine, lower ≤ c t ∧ c t ≤ upper) ∧
    ∀ s t : HalfLine, |c s - c t| ≤ H * Real.rpow (|s.val - t.val|) α}

/-- A very weak solution is a sequence of scalar solutions in the eigenbasis. -/
def Solves (freq : ℕ → ℝ) (c : BoundedContinuousFunction HalfLine ℝ) (δ σ : ℝ)
    (u v : ℕ → ℝ → ℝ) : Prop :=
  ∀ (i : ℕ) (t : HalfLine),
    HasDerivWithinAt (u i) (v i t.val) HalfLine t.val ∧
    HasDerivWithinAt (v i)
      (-(2 * δ * Real.rpow (freq i) (2 * σ) * v i t.val +
        c t * (freq i) ^ 2 * u i t.val)) HalfLine t.val

def modeEnergy (frequency displacement velocity : ℝ) : ℝ :=
  (1 + frequency) ^ 2 * displacement ^ 2 + velocity ^ 2

/-- The initial critical Gevrey condition and the later logarithmic loss. -/
def HasCriticalLoss (freq : ℕ → ℝ) (c : BoundedContinuousFunction HalfLine ℝ)
    (δ σ α radius cutoff : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ → ℝ, Solves freq c δ σ u v ∧
    Summable (fun i => modeEnergy (freq i) (u i 0) (v i 0) *
      Real.exp (2 * radius * Real.rpow (freq i) (1 - α))) ∧
    ∀ t : HalfLine, cutoff < t.val →
      ¬ Summable (fun i => modeEnergy (freq i) (u i t.val) (v i t.val) *
        Real.exp (-2 * Real.rpow (freq i) (1 - α) / Real.log (2 + freq i)))

/-- Theorem 3.2 of https://arxiv.org/html/1909.10020. -/
theorem main :
    ∀ (freq : ℕ → ℝ), Monotone freq → (∀ i, 0 ≤ freq i) → Tendsto freq atTop atTop →
      ∀ lower upper α H δ σ radius : ℝ,
        0 < lower → lower < upper → 0 < α → α < 1 → 0 < H →
        0 ≤ δ → 0 ≤ σ → 2 * σ < 1 - α → 0 < radius →
        let cutoff := 32 * Real.rpow upper ((1 + α) / 2) / H * radius
        ∃ O : ℕ → Set (Speed lower upper α H),
          (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
          (⋂ i, O i) ⊆ {c | HasCriticalLoss freq c.val δ σ α radius cutoff} := by
  sorry

end OMA.S_arxiv_1909_10020
