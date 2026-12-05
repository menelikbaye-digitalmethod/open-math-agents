import Mathlib

namespace OMA.S_mo_452695

/--
If $u : \mathbb{R}^d \to \mathbb{R}$ is harmonic ($\Delta u = 0$) and there exist $\alpha, \beta \in \mathbb{R}$ such that $u(x) \le \alpha \|x\| + \beta$ for all $x \in \mathbb{R}^d$, then $u$ is affine: there exists $c \in \mathbb{R}^d$ such that $u(x) = \langle c, x \rangle + u(0)$ for all $x \in \mathbb{R}^d$.
-/
theorem main :
    ∀ {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ),
      InnerProductSpace.HarmonicOnNhd u Set.univ →
      (∃ α β : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), u x ≤ α * ‖x‖ + β) →
      ∃ c : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d),
        u x = inner ℝ c x + u 0 := by
  sorry

end OMA.S_mo_452695
