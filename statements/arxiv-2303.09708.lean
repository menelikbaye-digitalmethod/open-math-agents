import Mathlib

/-!
# Commutation and conjugation identities for the continued fraction matrices

Kariane Calta, Cor Kraaikamp, and Thomas A. Schmidt,
*Continuity of entropy for all α-deformations of an infinite class of continued
fraction transformations*, Lemma 15.
https://arxiv.org/abs/2303.09708

For each integer n ≥ 3, the translation matrix A with parameter
1 + 2 cos (π / n) commutes with CR. Conjugating A by R agrees with
conjugating it by C⁻¹.
-/

namespace OMA.S_arxiv_2303_09708

noncomputable def A (n : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 1 + 2 * Real.cos (Real.pi / n); 0, 1], by
    simp [Matrix.det_fin_two]⟩

noncomputable def C : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![-1, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩

noncomputable def R : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

theorem main : ∀ (n : ℕ) (_hn : 3 ≤ n),
    Commute (A n) (C * R) ∧ R * A n * R⁻¹ = C⁻¹ * A n * C := by
  sorry

end OMA.S_arxiv_2303_09708
