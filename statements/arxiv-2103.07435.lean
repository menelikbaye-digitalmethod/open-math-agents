import Mathlib

/-!
# Weak convergence of adjoint products implies strong convergence

Valery V. Ryzhikov, *Markov intertwining operators, joinings, and asymptotic
properties of dynamical systems*, Lemma 1.1.3.
https://arxiv.org/abs/2103.07435

In real L² of a probability space, the constant function one is a unit vector.
The projection Θ onto constants is therefore the rank-one projection onto that
vector. Operators preserving this vector converge strongly to Θ when their
adjoint products converge weakly to Θ.
-/

namespace OMA.S_arxiv_2103_07435

open Filter
open scoped InnerProductSpace Topology

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H) (he : ‖e‖ = 1) (P : ℕ → H →L[ℝ] H) (hP : ∀ j, P j e = e)
    (hweak : ∀ f g : H,
      Tendsto (fun j => ⟪f, (P j).adjoint (P j g)⟫_ℝ) atTop
        (𝓝 ⟪f, ⟪e, g⟫_ℝ • e⟫_ℝ)),
    ∀ f : H, Tendsto (fun j => P j f) atTop (𝓝 (⟪e, f⟫_ℝ • e)) := by
  sorry

end OMA.S_arxiv_2103_07435
