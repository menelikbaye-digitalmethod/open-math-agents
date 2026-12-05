import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3

open scoped Classical

-- Choose witnesses for each common point. A greedy matching loses at most
-- four witnesses on either side per selected pair of quadruples.
def H1 : Prop :=
  ∀ (η : ℝ) (Z : Finset ℂ) (Q : Finset (Finset ℂ)),
      (∀ F ∈ Q, F.card = 4) →
      η ^ 2 * (Z.card : ℝ) ≤
        (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
          F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)).card →
      ∃ (W : Finset ℂ) (A B : ℂ → Finset ℂ), W ⊆ Z ∧
        η ^ 2 * (Z.card : ℝ) ≤ 8 * (W.card : ℝ) ∧
        Set.InjOn A (W : Set ℂ) ∧ Set.InjOn B (W : Set ℂ) ∧
        ∀ w ∈ W, A w ∈ Q ∧ B w ∈ Q ∧ A w ≠ B w ∧
          (0 : ℂ) ∈ A w ∧ w ∈ A w ∧ (1 : ℂ) ∈ B w ∧ w ∈ B w

-- Geometric sparsity with distinct supporting quadruples in each pencil.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (0 : ℂ) ∈ Z → (1 : ℂ) ∈ Z →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ,
          F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) →
      (∃ (W : Finset ℂ) (A B : ℂ → Finset ℂ), W ⊆ Z ∧
        η ^ 2 * (Z.card : ℝ) ≤ 8 * (W.card : ℝ) ∧
        Set.InjOn A (W : Set ℂ) ∧ Set.InjOn B (W : Set ℂ) ∧
        ∀ w ∈ W, A w ∈ Q ∧ B w ∈ Q ∧ A w ≠ B w ∧
          (0 : ℂ) ∈ A w ∧ w ∈ A w ∧ (1 : ℂ) ∈ B w ∧ w ∈ B w) →
      (Q.card : ℝ) < η * (Z.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R2.H2 := by
  intro extract sparse η hpos hsmall
  obtain ⟨N, bound⟩ := sparse η hpos hsmall
  refine ⟨N, ?_⟩
  intro Z Q hN hzero hone hfive hunique hquad hcommon
  exact bound Z Q hN hzero hone hfive hunique hquad
    (extract η Z Q (fun F hF => (hquad F hF).2.1) hcommon)

end OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3
