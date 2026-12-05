import Mathlib

/-!
# Glauber dynamics Stein identity for (local dependency) exponential random graph models

Source: https://arxiv.org/abs/2503.13191 (Adrian Fischer, Gesine Reinert, Wenkai Xu,
Stein's method of moment estimators for local dependency exponential random graph models,
Theorem 3.1)

> Let X ∼ LERGM(β) and 1 ≤ k ≤ l ≤ K. Then, for all functions f_{k,l} : 𝕏_{k,l} → ℝ,
> 𝔼[𝒜^{k,l}_{β•} f_{k,l}(X_{k,l})] = 0, and for all collections f ∈ ℱ, we have
> 𝔼[𝒜_β f(X)] = 0.

Here, for a statistic s : 𝕏 → ℝ^d on 𝕏 = {0,1}^E, ERGM(β) has density
p(x) ∝ exp(⟨β, s(x)⟩), the operators ◇¹_m, ◇⁰_m set the m-th edge to 1 resp. 0,
Δ_m f(x) = f(◇¹_m x) − f(◇⁰_m x), σ(t) = 1/(1 + e^{−t}), and
𝒜^{k,l}_{β•} f(x) = Σ_{m ∈ E_{k,l}} (σ(⟨β•, Δ_m s_{k,l}(x)⟩) Δ_m f(x) + f(◇⁰_m x) − f(x)).

What is stated: the first claim of Theorem 3.1, i.e. that the operator 𝒜^{k,l}_{β•} is a
Stein operator for the law of the subgraph X_{k,l}. By the definition of LERGM(β) (the
subgraphs are independent), X_{k,l} has the exponential-family law
p(x) ∝ exp(⟨β•, s_{k,l}(x)⟩) on 𝕏_{k,l} = {0,1}^{E_{k,l}}, so the claim is stated here for an
arbitrary finite edge label set E (playing the role of E_{k,l}), an arbitrary statistic
s : {0,1}^E → ℝ^d (playing the role of s_{k,l}), an arbitrary parameter β ∈ ℝ^d (playing
the role of β• = β_W or β_B) and an arbitrary test function f : {0,1}^E → ℝ, with the
expectation written as the finite sum Σ_x p(x) 𝒜f(x). The second claim (the sum over all
blocks) follows by summation and is not stated separately here.

Conventions: a graph x ∈ {0,1}^E is a function E → Bool (x m = true means that the m-th
possible edge is present); ◇¹_m x = Function.update x m true and
◇⁰_m x = Function.update x m false; vectors in ℝ^d are functions Fin d → ℝ and
⟨u, v⟩ = Σ_i u i * v i; the density is normalized by the (positive, finite) sum of
exp(⟨β, s(y)⟩) over all graphs y.
-/

namespace OMA.S_arxiv_2503_13191

/-- The sigmoid function `σ(t) = 1 / (1 + e^{-t})`. -/
noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- The ERGM density `p(x) = exp ⟨β, s(x)⟩ / Σ_y exp ⟨β, s(y)⟩` on `{0,1}^E`. -/
noncomputable def ergmDensity {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (x : E → Bool) : ℝ :=
  Real.exp (∑ i, β i * s x i) / ∑ y : E → Bool, Real.exp (∑ i, β i * s y i)

/-- The Glauber dynamics Stein operator
`𝒜 f(x) = Σ_{m ∈ E} (σ(⟨β, Δ_m s(x)⟩) Δ_m f(x) + f(◇⁰_m x) − f(x))`. -/
noncomputable def steinOp {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ) (x : E → Bool) : ℝ :=
  ∑ m : E,
    (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
        (f (Function.update x m true) - f (Function.update x m false)) +
      f (Function.update x m false) - f x)

/-- Theorem 3.1 (first claim): `𝔼[𝒜 f(X)] = 0` for `X ∼ ERGM(β)` on `{0,1}^E`. -/
theorem main : ∀ (E : Type) [Fintype E] [DecidableEq E] (d : ℕ) (β : Fin d → ℝ)
    (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ),
    ∑ x : E → Bool, ergmDensity β s x * steinOp β s f x = 0 := by
  sorry

end OMA.S_arxiv_2503_13191
