import Mathlib

namespace OMA.S_arxiv_2212_13719

open Filter Topology

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Each triple is counted once, in its vertex order. A triple is good
when the label on the first pair is smaller than on the second pair. -/
def goodTriples {n k : ℕ} (label : Edge n → Fin k) : Set (Fin n × Fin n × Fin n) :=
  {t | ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2),
    label ⟨(t.1, t.2.1), h₁⟩ < label ⟨(t.2.1, t.2.2), h₂⟩}

noncomputable def maxGoodTriples (n k : ℕ) : ℕ :=
  sSup {m | ∃ label : Edge n → Fin k, (goodTriples label).ncard = m}

/-- Conjecture 13 in its edge-labeling form. Proposition 7 of the paper
identifies this extremum with the ordered tight-path Turán number.
Source: https://arxiv.org/html/2212.13719 -/
theorem main :
    ∀ k : ℕ, 0 < k →
      Tendsto (fun n : ℕ => (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ))
        atTop (𝓝 (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ))) := by
  sorry

end OMA.S_arxiv_2212_13719
