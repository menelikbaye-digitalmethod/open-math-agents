import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R1

open scoped Classical

-- Project generically and split the order into equal-sized blocks.
-- Each discarded quadruple uses a same-block pair, used by no other quadruple.
-- Pigeonholing the four surviving block indices gives three common cuts.
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), M ≤ Z.card →
      η * (Z.card : ℝ) ^ 2 ≤ Q.card →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
      (∀ F ∈ Q, ∀ G ∈ Q, 2 ≤ (F ∩ G).card → F = G) →
      ∃ (t a b c : ℝ) (E : Finset (ℂ × ℂ)),
        let p := fun z : ℂ => z.re + t * z.im
        δ * (Z.card : ℝ) ^ 2 ≤ E.card ∧
        ∀ e ∈ E, ∃ F ∈ Q, ∃ u ∈ F, ∃ v ∈ F,
          e.1 ∈ F ∧ e.2 ∈ F ∧ p e.1 < a ∧ a < p u ∧ p u < b ∧
          b < p v ∧ p v < c ∧ c < p e.2

-- Count endpoint pairs whose joining segment meets the point set in each
-- of the two middle strips, in the presence of the two matched pencils.
def H2 : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (W : Finset ℂ) (A B : ℂ → Finset ℂ), N ≤ Z.card →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      ρ * (Z.card : ℝ) ≤ W.card → Set.InjOn A (W : Set ℂ) →
      Set.InjOn B (W : Set ℂ) →
      (∀ w ∈ W, A w ≠ B w ∧ (0 : ℂ) ∈ A w ∧ w ∈ A w ∧
        (1 : ℂ) ∈ B w ∧ w ∈ B w ∧
        ∀ F ∈ [A w, B w], F ⊆ Z ∧ F.card = 4 ∧
          ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) →
      ∀ (t a b c : ℝ) (E : Finset (ℂ × ℂ)),
        let p := fun z : ℂ => z.re + t * z.im
        (∀ e ∈ E, e.1 ∈ Z ∧ e.2 ∈ Z ∧ ∃ u ∈ Z, ∃ v ∈ Z,
          p e.1 < a ∧ a < p u ∧ p u < b ∧ b < p v ∧ p v < c ∧ c < p e.2 ∧
          ((e.2 - e.1) * starRingEnd ℂ (u - e.1)).im = 0 ∧
          ((e.2 - e.1) * starRingEnd ℂ (v - e.1)).im = 0) →
        (E.card : ℝ) < δ * (Z.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3.H2 := by
  intro extract bound η hη _
  obtain ⟨δ, hδ, M, blocks⟩ := extract η hη
  obtain ⟨N, sparse⟩ := bound (η ^ 2 / 8) δ (by positivity) hδ
  refine ⟨max M N, ?_⟩
  intro Z Q hn _ _ hf hu hq hw
  obtain ⟨W, A, B, _, hsize, ha, hb, hw⟩ := hw
  by_contra! hd
  obtain ⟨t, a, b, c, E, he, hedges⟩ := blocks Z Q ((le_max_left ..).trans hn)
    hd (fun F hF => ⟨(hq F hF).1, (hq F hF).2.1⟩) hu
  apply (not_lt_of_ge he)
  apply sparse Z W A B ((le_max_right ..).trans hn) hf (by linarith) ha hb
    _ t a b c E
  · intro e h
    obtain ⟨F, hF, u, hu', v, hv, hx, hy, cuts⟩ := hedges e h
    obtain ⟨sub, _, col, _⟩ := hq F hF
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cuts
    exact ⟨sub hx, sub hy, u, sub hu', v, sub hv, h₁, h₂, h₃, h₄, h₅, h₆,
      col _ hx _ hy _ hu', col _ hx _ hy _ hv⟩
  · intro w h
    obtain ⟨hA, hB, ne, h0, hwA, h1, hwB⟩ := hw w h
    refine ⟨ne, h0, hwA, h1, hwB, ?_⟩
    intro F hF
    have hQ : F ∈ Q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> assumption
    exact ⟨(hq F hQ).1, (hq F hQ).2.1, (hq F hQ).2.2.1⟩

end OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R1
