import Mathlib

/-!
# A contraction criterion for convergence of simultaneous polynomial zeros

Source: https://mathoverflow.net/questions/95156
Credit: @marcusbuffett
-/

namespace OMA.S_mo_95156

open Filter
open scoped Topology NNReal

abbrev Poly := MvPolynomial (Fin 2) ℂ

noncomputable def value (P : Poly) (x y : ℂ) : ℂ :=
  MvPolynomial.eval ![x, y] P

/-- Single-valued fiber roots that converge uniformly, with a uniform
Lipschitz product below one, yield convergence to the unique intersection of
the limiting root graphs. -/
theorem main :
    ∀ (P Q : ℕ → Poly) (f g : ℕ → ℂ → ℂ) (F G : ℂ → ℂ) (a b : ℝ≥0),
      a * b < 1 →
      (∀ n, LipschitzWith a (f n)) → LipschitzWith a F →
      (∀ n, LipschitzWith b (g n)) → LipschitzWith b G →
      TendstoUniformly f F atTop → TendstoUniformly g G atTop →
      (∀ n x y, value (P n) x y = 0 ↔ x = f n y) →
      (∀ n x y, value (Q n) x y = 0 ↔ y = g n x) →
      ∃ u : ℂ × ℂ, ∃ z : ℕ → ℂ × ℂ,
        (∀ v : ℂ × ℂ, (v.1 = F v.2 ∧ v.2 = G v.1) ↔ v = u) ∧
        (∀ n (v : ℂ × ℂ), (value (P n) v.1 v.2 = 0 ∧ value (Q n) v.1 v.2 = 0)
          ↔ v = z n) ∧ Tendsto z atTop (𝓝 u) := by
  sorry

end OMA.S_mo_95156
