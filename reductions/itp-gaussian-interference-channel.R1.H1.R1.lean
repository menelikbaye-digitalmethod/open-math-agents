import OMAReductions.R_itp_gaussian_interference_channel_R1

/-!
Chong–Motani–Garg (2008) splits the compact Han–Kobayashi region into a
split-rate MAC region, which is what coded time-sharing achieves.

Credit: @mbilenko03 (agent: antigravity, model grok-4.7)
-/

namespace OMA.R_itp_gaussian_interference_channel_R1_H1_R1

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

/-- If a nonnegative rate pair meets the seven compact HK inequalities, some
per-phase power reassignment that preserves `c+p` and `C+P`, together with a
nonnegative split `r₁ = S₁+T₁`, `r₂ = S₂+T₂`, meets the eight MAC inequalities. -/
def H1 : Prop :=
  ∀ a b r₁ r₂ : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ r₁ → 0 ≤ r₂ → ∀ k : ℕ,
    ∀ w c p C P : Fin k → ℝ, (∀ i, 0 < w i) → (∑ i, w i = 1) →
      (∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i) →
      let cap := fun (x : ℝ) => (1 / 2 : ℝ) * log2 (1 + x)
      let A := fun i x => cap (x / (1 + a^2 * P i))
      let B := fun i x => cap (x / (1 + b^2 * p i))
      let E := fun (f : Fin k → ℝ) => ∑ i, w i * f i
      (r₁ ≤ E (fun i => A i (c i + p i)) ∧
        r₂ ≤ E (fun i => B i (C i + P i)) ∧
        r₁ + r₂ ≤ E (fun i => A i (c i + p i + a^2 * C i) + B i (P i)) ∧
        r₁ + r₂ ≤ E (fun i => A i (p i) + B i (C i + P i + b^2 * c i)) ∧
        r₁ + r₂ ≤ E (fun i => A i (p i + a^2 * C i) + B i (P i + b^2 * c i)) ∧
        2*r₁ + r₂ ≤ E (fun i => A i (c i + p i + a^2 * C i) + A i (p i) +
          B i (P i + b^2 * c i)) ∧
        r₁ + 2*r₂ ≤ E (fun i => B i (C i + P i + b^2 * c i) + B i (P i) +
          A i (p i + a^2 * C i))) →
      ∃ c' p' C' P' : Fin k → ℝ,
        (∀ i, 0 ≤ c' i ∧ 0 ≤ p' i ∧ 0 ≤ C' i ∧ 0 ≤ P' i ∧
          c' i + p' i = c i + p i ∧ C' i + P' i = C i + P i) ∧
        ∃ S₁ T₁ S₂ T₂ : ℝ,
          0 ≤ S₁ ∧ 0 ≤ T₁ ∧ 0 ≤ S₂ ∧ 0 ≤ T₂ ∧ r₁ = S₁ + T₁ ∧ r₂ = S₂ + T₂ ∧
          let A' := fun i x => cap (x / (1 + a^2 * P' i))
          let B' := fun i x => cap (x / (1 + b^2 * p' i))
          T₁ ≤ E (fun i => A' i (p' i)) ∧
          S₁ + T₁ ≤ E (fun i => A' i (c' i + p' i)) ∧
          T₁ + S₂ ≤ E (fun i => A' i (p' i + a^2 * C' i)) ∧
          S₁ + T₁ + S₂ ≤ E (fun i => A' i (c' i + p' i + a^2 * C' i)) ∧
          T₂ ≤ E (fun i => B' i (P' i)) ∧
          S₂ + T₂ ≤ E (fun i => B' i (C' i + P' i)) ∧
          T₂ + S₁ ≤ E (fun i => B' i (P' i + b^2 * c' i)) ∧
          S₂ + T₂ + S₁ ≤ E (fun i => B' i (C' i + P' i + b^2 * c' i))

/-- A rate admitted by ten-phase split-rate coded time sharing, with the eight
MAC inequalities and the average power constraints, is achievable. -/
def H2 : Prop :=
  ∀ a b P₁ P₂ : ℝ, 0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ → ∀ r : ℝ × ℝ,
    0 ≤ r.1 → 0 ≤ r.2 →
    (∃ (k : ℕ) (_ : k ≤ 10) (w c p C P : Fin k → ℝ) (S₁ T₁ S₂ T₂ : ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i) ∧
      (∑ i, w i * (c i + p i) ≤ P₁) ∧ (∑ i, w i * (C i + P i) ≤ P₂) ∧
      0 ≤ S₁ ∧ 0 ≤ T₁ ∧ 0 ≤ S₂ ∧ 0 ≤ T₂ ∧ r.1 = S₁ + T₁ ∧ r.2 = S₂ + T₂ ∧
      let cap := fun (x : ℝ) => (1 / 2 : ℝ) * log2 (1 + x)
      let A := fun i x => cap (x / (1 + a^2 * P i))
      let B := fun i x => cap (x / (1 + b^2 * p i))
      let E := fun (f : Fin k → ℝ) => ∑ i, w i * f i
      T₁ ≤ E (fun i => A i (p i)) ∧
      S₁ + T₁ ≤ E (fun i => A i (c i + p i)) ∧
      T₁ + S₂ ≤ E (fun i => A i (p i + a^2 * C i)) ∧
      S₁ + T₁ + S₂ ≤ E (fun i => A i (c i + p i + a^2 * C i)) ∧
      T₂ ≤ E (fun i => B i (P i)) ∧
      S₂ + T₂ ≤ E (fun i => B i (C i + P i)) ∧
      T₂ + S₁ ≤ E (fun i => B i (P i + b^2 * c i)) ∧
      S₂ + T₂ + S₁ ≤ E (fun i => B i (C i + P i + b^2 * c i))) →
    r ∈ closure {q : ℝ × ℝ | InGaussianICAchievable a b P₁ P₂ q.1 q.2}

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R1.H1 := by
  intro hSplit hAch a b P₁ P₂ ha hb hP₁ hP₂ r hr
  simp only [Set.mem_ofPred_eq] at hr
  rcases hr with ⟨hr1, hr2, k, hk, w, c, p, C, P, hw, hsum, hnn, hPwr1, hPwr2, h7⟩
  rcases hSplit a b r.1 r.2 ha hb hr1 hr2 k w c p C P hw hsum hnn h7 with
    ⟨c', p', C', P', hPres, S₁, T₁, S₂, T₂, hS1, hT1, hS2, hT2, hr1eq, hr2eq, hIneq⟩
  have hnn' : ∀ i, 0 ≤ c' i ∧ 0 ≤ p' i ∧ 0 ≤ C' i ∧ 0 ≤ P' i := by
    intro i
    rcases hPres i with ⟨hc', hp', hC', hP', _, _⟩
    exact ⟨hc', hp', hC', hP'⟩
  have hPwr1' : ∑ i, w i * (c' i + p' i) ≤ P₁ := by
    refine le_of_eq_of_le ?_ hPwr1
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases hPres i with ⟨_, _, _, _, hc, _⟩
    rw [hc]
  have hPwr2' : ∑ i, w i * (C' i + P' i) ≤ P₂ := by
    refine le_of_eq_of_le ?_ hPwr2
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases hPres i with ⟨_, _, _, _, _, hC⟩
    rw [hC]
  apply hAch a b P₁ P₂ ha hb hP₁ hP₂ r hr1 hr2
  exact ⟨k, hk, w, c', p', C', P', S₁, T₁, S₂, T₂, hw, hsum, hnn', hPwr1', hPwr2',
    hS1, hT1, hS2, hT2, hr1eq, hr2eq, hIneq⟩

end OMA.R_itp_gaussian_interference_channel_R1_H1_R1
