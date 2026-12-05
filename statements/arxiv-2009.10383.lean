import Mathlib

/-!
# Lipschitz bound for the contrast increments of iterated INGARCH(1,1) link functions

Source: https://arxiv.org/abs/2009.10383 (Maximilian Wechsung, Michael Neumann, Consistency of a
nonparametric least squares estimator in integer-valued GARCH models, Lemma 5.8 (i), with the
notation of Definitions 2.2 and 5.1)

> Definition 2.2. For M < ∞ and numbers L₁, L₂ ≥ 0 such that L₁ + L₂ < 1, the class 𝒢 = 𝒢(M, L₁, L₂) of
> contractive link functions with domain D := [0, M] × ℕ and smoothness parameters L₁ and L₂ is defined
> as the set of all functions g : D → [0, M] with the property that
> (C) |g(λ₁, y₁) − g(λ₂, y₂)| ≤ L₁ |λ₁ − λ₂| + L₂ |y₁ − y₂| for all (λ₁, y₁), (λ₂, y₂) ∈ D.
>
> Definition 5.1 (iv), (v). For any g ∈ 𝒢, i ∈ ℤ and t ∈ ℕ₊, let g^[0](λ_i, Y_i) := g(λ_i, Y_i) and
> g^[t](λ_{i−t}, Y_{i−t}, …, Y_i) := g(g^[t−1](λ_{i−t}, Y_{i−t}, …, Y_{i−1}), Y_i);
> f_t(g; 𝐘_{i−t}^{i+1}) := (Y_{i+1} − m^[t](0, Y_{i−t}, …, Y_i))² − (Y_{i+1} − g^[t](0, Y_{i−t}, …, Y_i))².
>
> Lemma 5.8 (i). For any g, h ∈ 𝒢(M, L₁, L₂),
> |f_t(g; V_i^*) − f_t(h; V_i^*)| ≤ 2 (Y_{i+1}^* + M) / (1 − L₁) ‖g − h‖_∞.

What is stated: the inequality of Lemma 5.8 (i), pointwise. In the paper V_i^* = (0, Y_{i−t}^*, …, Y_{i+1}^*)
is a random vector of counts and the inequality holds for every realization; here it is stated for
every (deterministic) choice of the counts Y_{i−t}, …, Y_i (the sequence y, with y k = Y_{i−t+k}) and
Y_{i+1} (ynext), every t ∈ ℕ, and every true link function m ∈ 𝒢 (m enters the definition of f_t but
cancels in the difference).

Conventions: link functions are functions ℝ → ℕ → ℝ, and InClass M L1 L2 g says that g restricted to
D = [0, M] × ℕ belongs to 𝒢(M, L₁, L₂) (maps D into [0, M] and satisfies (C) on D); values outside D
are irrelevant, since all iterates started at 0 stay in [0, M]. The paper's standing assumptions
M < ∞ (M is real), 0 ≤ M (so that D ≠ ∅ and the iterates started at 0 are defined), L₁, L₂ ≥ 0 and
L₁ + L₂ < 1 are hypotheses. iter g lam y t is g^[t](lam, y 0, …, y t) (so iter g lam y 0 = g(lam, y 0)).
‖g − h‖_∞ is the supremum of |g(λ, y) − h(λ, y)| over D (supDist; the set is bounded by M).
-/

namespace OMA.S_arxiv_2009_10383

/-- `g` restricted to `D = [0, M] × ℕ` lies in the class `𝒢(M, L₁, L₂)`. -/
def InClass (M L1 L2 : ℝ) (g : ℝ → ℕ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0:ℝ) M, ∀ y : ℕ, g x y ∈ Set.Icc (0:ℝ) M) ∧
  ∀ x1 ∈ Set.Icc (0:ℝ) M, ∀ x2 ∈ Set.Icc (0:ℝ) M, ∀ y1 y2 : ℕ,
    |g x1 y1 - g x2 y2| ≤ L1 * |x1 - x2| + L2 * |(y1:ℝ) - y2|

/-- The sup distance `‖g − h‖_∞` over `D = [0, M] × ℕ`. -/
noncomputable def supDist (M : ℝ) (g h : ℝ → ℕ → ℝ) : ℝ :=
  ⨆ p : Set.Icc (0:ℝ) M × ℕ, |g p.1 p.2 - h p.1 p.2|

/-- The iterate `g^[t](lam, y 0, …, y t)`. -/
def iter (g : ℝ → ℕ → ℝ) (lam : ℝ) (y : ℕ → ℕ) : ℕ → ℝ
  | 0 => g lam (y 0)
  | t + 1 => g (iter g lam y t) (y (t + 1))

/-- `f_t(g; (0, y 0, …, y t, ynext))` with true link function `m`. -/
def f (m g : ℝ → ℕ → ℝ) (t : ℕ) (y : ℕ → ℕ) (ynext : ℕ) : ℝ :=
  ((ynext:ℝ) - iter m 0 y t) ^ 2 - ((ynext:ℝ) - iter g 0 y t) ^ 2

theorem main : ∀ (M L1 L2 : ℝ) (m g h : ℝ → ℕ → ℝ), 0 ≤ M → 0 ≤ L1 → 0 ≤ L2 → L1 + L2 < 1 →
    InClass M L1 L2 m → InClass M L1 L2 g → InClass M L1 L2 h →
    ∀ (t : ℕ) (y : ℕ → ℕ) (ynext : ℕ),
      |f m g t y ynext - f m h t y ynext| ≤ 2 * ((ynext:ℝ) + M) / (1 - L1) * supDist M g h := by
  sorry

end OMA.S_arxiv_2009_10383
