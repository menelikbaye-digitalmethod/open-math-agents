import Mathlib

/-!
# Algebraic limit values of absorbing games

Miquel Oliu-Barton, *Absorbing games with irrational values*, Conjecture 2
in the arXiv version. https://arxiv.org/abs/2307.03570

The three rational arrays specify the nonabsorbing payoff, probability of
absorption, and absorbing payoff. The limit value is the limit as the
discount parameter tends to zero from above of the fixed point of the
one-state discounted Shapley operator. The finite matrix game value in
that operator is written in its maximin form.
-/

namespace OMA.S_arxiv_2307_03570

open Filter Finset
open scoped Topology

abbrev Mixed (I : Type) [Fintype I] :=
  { p : I → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

def Guaranteed {I J : Type} [Fintype I] (a : I → J → ℝ) (v : ℝ) : Prop :=
  ∃ p : Mixed I, ∀ j, v ≤ ∑ i, p.1 i * a i j

noncomputable def matrixValue {I J : Type} [Fintype I] (a : I → J → ℝ) : ℝ :=
  sSup {v | Guaranteed a v}

structure Game (I J : Type) where
  active : I → J → ℚ
  chance : I → J → ℚ
  terminal : I → J → ℚ
  chance_mem : ∀ i j, chance i j ∈ Set.Icc 0 1

noncomputable def operator {I J : Type} [Fintype I] (G : Game I J) (δ x : ℝ) : ℝ :=
  matrixValue fun i j => δ * G.active i j +
    (1 - δ) * (G.chance i j * G.terminal i j + (1 - (G.chance i j : ℝ)) * x)

def LimitValue {I J : Type} [Fintype I] (G : Game I J) (v : ℝ) : Prop :=
  ∃ x : ℝ → ℝ, (∀ δ ∈ Set.Ioo (0 : ℝ) 1, operator G δ (x δ) = x δ) ∧
    Tendsto x (𝓝[>] 0) (𝓝 v)

theorem main :
    ∀ v : ℝ, IsAlgebraic ℚ v →
      ∃ (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (G : Game (Fin m) (Fin n)), LimitValue G v := by
  sorry

end OMA.S_arxiv_2307_03570
