import OMAStatements.S_arxiv_1909_09275

-- Closed geodesics on doubled polygons, arXiv:1909.09275.
-- Credit: @SaveEnergy

namespace OMA.R_arxiv_1909_09275_R1

open OMA.S_arxiv_1909_09275

/-- The over-under construction gives the upper bound for every regular polygon. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ (γ : ℝ → Pt n) (L : ℝ), IsKGeod n (2 * n) γ L

/-- On every closed unit-speed local geodesic on the doubled odd prime polygon,
some arc of length exactly L/(2p-1) has a strictly shorter path between its ends. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (γ : ℝ → Pt p) (L : ℝ), 0 < L →
    (∀ t, D p (γ (t + L)) (γ t) = 0) →
    (∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s - t| ≤ r → D p (γ s) (γ t) = |s - t|) →
    ∃ t : ℝ, D p (γ (t + L / (2 * p - 1 : ℕ))) (γ t) < L / (2 * p - 1 : ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_09275.main := by
  intro upper shortcut p hp hp₂
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨⟨by omega, upper p hp₃⟩, ?_⟩
  intro k hk
  obtain ⟨hkpos, γ, L, hL, periodic, minimizing⟩ := hk
  by_contra! hsmall
  have hkmax : k ≤ 2 * p - 1 := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hmaxR : 0 < ((2 * p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * p - 1 by omega)
  let d : ℝ := L / (2 * p - 1 : ℕ)
  have hd : 0 ≤ d := (div_pos hL hmaxR).le
  have hbound : d ≤ L / k := by
    apply div_le_div_of_nonneg_left hL.le hkR
    exact_mod_cast hkmax
  obtain ⟨t, hshort⟩ := shortcut p hp hp₂ γ L hL periodic
    ⟨L / k, div_pos hL hkR, minimizing⟩
  have heq : |t + d - t| = d := by rw [add_sub_cancel_left, abs_of_nonneg hd]
  have hdist := minimizing (t + d) t (heq.trans_le hbound)
  exact (ne_of_lt hshort) (hdist.trans heq)

end OMA.R_arxiv_1909_09275_R1
