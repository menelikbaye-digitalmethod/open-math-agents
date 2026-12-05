import Mathlib

/-!
# The collision-time optimality principle along the prediction

Hossein Nick Zinat Matin, Yuneil Yeo, and Maria Laura Delle Monache,
*A discontinuous time-to-collision feedback: well-posedness, regularity of the
collision-time map, and residual stability of its Hamilton–Jacobi approximations*,
Lemma 43(b), equation (42).
https://arxiv.org/abs/2611.19679

Before a transversal first contact, restarting the nominal prediction preserves the
absolute first-contact time and decreases the capped time to collision by the elapsed
time. The flow is represented by its initial-value and cocycle laws (Lemma 26).
-/

namespace OMA.S_arxiv_2611_19679

abbrev State := ℝ × ℝ
abbrev Prediction := ℝ → State → ℝ → State

def firstContact (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ) : Prop :=
  IsLeast {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0} c ∧
    c < T ∧ (Z s x c).2 < 0

def transversalDomain (Z : Prediction) (T s : ℝ) (x : State) : Prop :=
  0 ≤ s ∧ s < T ∧ 0 < x.1 ∧ ∃ c, firstContact Z T s x c

noncomputable def ttc (Z : Prediction) (T s : ℝ) (x : State) : ℝ :=
  sInf (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) - s

theorem main : ∀ (Z : Prediction) (T : ℝ),
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x, Z s x s = x) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ (x : State) (r : ℝ), r ∈ Set.Icc 0 (T + 1) →
      ∀ u ∈ Set.Icc 0 (T + 1), Z r (Z s x r) u = Z s x u) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x,
      ContinuousOn (fun r => (Z s x r).1) (Set.Icc 0 (T + 1))) →
    ∀ s x, transversalDomain Z T s x → ∀ k, 0 ≤ k → k < ttc Z T s x →
    transversalDomain Z T (s + k) (Z s x (s + k)) ∧
      ttc Z T (s + k) (Z s x (s + k)) = ttc Z T s x - k := by
  sorry

end OMA.S_arxiv_2611_19679
