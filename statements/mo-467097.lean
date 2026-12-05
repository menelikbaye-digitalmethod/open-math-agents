import Mathlib

/-! # Including fixed-time transitions into a continuous time Markov chain system
https://mathoverflow.net/questions/467097

The schedule records positive elapsed times and the switch maps at their right
endpoints. For first absorption, trajectories already at the target are stopped,
regardless of what a later switch would have done to them.
-/
namespace OMA.S_mo_467097

open scoped NNReal
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Deterministic intervention on the stopped chain. -/
noncomputable def jump (a : S) (f : S → S) : Matrix S S ℝ :=
  fun i j => if (if i = a then a else f i) = j then 1 else 0

/-- First-hit probability by the observation horizon, by conditioning on the
pre-switch state. The final interval of length `u` has no intervention. -/
noncomputable def hit (P : ℝ≥0 → Matrix S S ℝ) (a : S) (u : ℝ≥0) :
    List (ℝ≥0 × (S → S)) → S → ℝ
  | [], i => P u i a
  | (d,f) :: l, i => ∑ j, P d i j * (if j = a then 1 else hit P a u l (f j))

/-- Ordered matrix product, with a final unswitched interval. -/
noncomputable def evolution (P : ℝ≥0 → Matrix S S ℝ) (a : S) (u : ℝ≥0)
    (l : List (ℝ≥0 × (S → S))) : Matrix S S ℝ :=
  (l.map (fun e => P e.1 * jump a e.2)).prod * P u

theorem main : ∀ {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (P : ℝ≥0 → Matrix S S ℝ) (a : S), P 0 = 1 →
    (∀ s t, P (s+t) = P s * P t) → (∀ i j, Continuous (fun t => P t i j)) →
    (∀ t, P t ∈ Matrix.rowStochastic ℝ S) →
    (∀ t j, P t a j = if a = j then 1 else 0) →
    (∀ i, (∀ t j, P t i j = if i = j then 1 else 0) → i = a) →
    ∀ (l : List (ℝ≥0 × (S → S))) (u : ℝ≥0), (∀ e ∈ l, 0 < e.1) →
      evolution P a u l ∈ Matrix.rowStochastic ℝ S ∧
      (∀ i, hit P a u l i = evolution P a u l i a) := by sorry

end OMA.S_mo_467097
