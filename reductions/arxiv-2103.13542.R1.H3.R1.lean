import OMAReductions.R_arxiv_2103_13542_R1

namespace OMA.R_arxiv_2103_13542_R1_H3_R1

open Filter Asymptotics

def H1 : Prop := ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 0 < k → k < 1 →
  ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2 * T),
        ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
      (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

def H2 : Prop := ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 1 < k →
  ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2 * T),
        ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
      (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

theorem main : H1 → H2 → OMA.R_arxiv_2103_13542_R1.H3 := by
  intro below above q _ a ha k hk0 hk1
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · exact below q a ha k hk0 hlt
  · exact above q a ha k hgt

end OMA.R_arxiv_2103_13542_R1_H3_R1
