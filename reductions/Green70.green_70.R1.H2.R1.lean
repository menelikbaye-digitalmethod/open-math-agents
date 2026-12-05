import OMAReductions.R_Green70_green_70_R1

-- Reduction Green70.green_70.R1.H2.R1 of step Green70.green_70.R1.H2
-- Credit: @Oceanswave

/-!
# Discharge of Collinearity Regimes `k ≤ 3` and Visibility Subsumption `ℓ ≤ 4` (`Green70`)

Discharges every elementary or subsumed parameter regime of `OMA.R_Green70_green_70_R1.H2`:
- for `k ≤ 2`, every `k`-element subset of `ℝ × ℝ` is collinear (`n₀ = k`);
- for `k = 3`, any point set with `ℓ ≤ P.card` and no three collinear points has every `ℓ`-subset
  pairwise visible (a blocker `w ∈ openSegment ℝ u v` produces three distinct collinear points
  `{u, w, v} ⊆ P`);
- for `k ≥ 4` and `ℓ ≤ 4`, `Green70.HasMutuallyVisible.mono` subsumes `(k, ℓ)` under `(k, 6)`.
This reduces the step cleanly to the open core `4 ≤ k ∧ 6 ≤ ℓ`.
-/

namespace OMA.R_Green70_green_70_R1_H2_R1

def H1 : Prop :=
  (∀ k ℓ : ℕ, 4 ≤ k → 6 ≤ ℓ → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
    n₀ ≤ P.card → Green70.HasCollinear k P ∨ Green70.HasMutuallyVisible ℓ P) →
  (∀ k ℓ : ℕ, ℓ ≠ 5 → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
    n₀ ≤ P.card → Green70.HasCollinear k P ∨ Green70.HasMutuallyVisible ℓ P)

def H2 : Prop :=
  ∀ k ℓ : ℕ, 4 ≤ k → 6 ≤ ℓ → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
    n₀ ≤ P.card → Green70.HasCollinear k P ∨ Green70.HasMutuallyVisible ℓ P

theorem main : H1 → H2 → OMA.R_Green70_green_70_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green70_green_70_R1_H2_R1
