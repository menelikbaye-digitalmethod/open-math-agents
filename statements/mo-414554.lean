import Mathlib

/-!
# An algebraic foliation of $\mathbb{C}^2$ which admits a non-algebraic complex limit cycle $L$ with $L \cap \mathbb{R}^2 = \emptyset$

Source: https://mathoverflow.net/questions/414554
Motivation paper: Ali Taghavi, "A complex limit cycle not intersecting the real plane",
Mathematical Analysis and Convex Optimization 2(2) (2021), 67–71 (arXiv:2202.01982, Question 1).
Credit: @dzako

The question asks: Is there a polynomial vector field $X = (P, Q)$ on $\mathbb{R}^2$ whose
corresponding singular complex foliation of $\mathbb{C}^2$ admits a complex limit cycle $L$
such that $L$ does not intersect the real plane $\mathbb{R}^2 \subset \mathbb{C}^2$, and
moreover $L$ is not an algebraic leaf?

As in Section 2 of arXiv:2202.01982 (and `mo-414036`), a complex limit cycle is a non-singular
leaf $L$ of the foliation whose holonomy (monodromy) group is nontrivial, and a leaf $L$ is
algebraic if it is contained in the zero locus of a nonzero polynomial $F \in \mathbb{C}[z, w]$.
We also require `IsRelPrime P Q` so that the polynomial vector field has no nonconstant common
factor and its zero set is the isolated singular set of the algebraic foliation.
-/

namespace OMA.S_mo_414554

/-- Complexification of a real polynomial vector field `(P, Q)` on `ℝ²` to `ℂ²`. -/
noncomputable def evalVec (P Q : MvPolynomial (Fin 2) ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => if i = 0 then p.1 else p.2) P,
   MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => if i = 0 then p.1 else p.2) Q)

/-- A continuous path `γ : [0, 1] → ℂ² \ Sing(X)` lying in a single leaf of the holomorphic
foliation of `X` (continuous in the intrinsic leaf topology, i.e., locally parametrized by a
local holomorphic integral curve of `X`). -/
def IsLeafPath (X : ℂ × ℂ → ℂ × ℂ) (γ : ℝ → ℂ × ℂ) : Prop :=
  ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, X (γ s) ≠ 0) ∧
  ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
    ∃ δ > 0, ∃ r > 0, ∃ φ : ℂ → ℂ × ℂ, ∃ τ : ℝ → ℂ,
      φ 0 = γ s₀ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ (X (φ z)) z) ∧
      ContinuousOn τ (Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ) ∧
      τ s₀ = 0 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ,
        τ s ∈ Metric.ball (0 : ℂ) r ∧ γ s = φ (τ s)

/-- The non-singular leaf of `X` through `p₀`: points reachable from `p₀` by a leaf path. -/
def Leaf (X : ℂ × ℂ → ℂ × ℂ) (p₀ : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {q : ℂ × ℂ | ∃ γ : ℝ → ℂ × ℂ, IsLeafPath X γ ∧ γ 0 = p₀ ∧ γ 1 = q}

/-- A local holomorphic transversal `σ : (ℂ, 0) → (ℂ², p₀)` to the foliation of `X` at `p₀`. -/
def IsTransversal (X : ℂ × ℂ → ℂ × ℂ) (p₀ : ℂ × ℂ) (σ : ℂ → ℂ × ℂ) : Prop :=
  ∃ r > 0,
    DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) r) ∧
    σ 0 = p₀ ∧
    (deriv σ 0).1 * (X p₀).2 - (deriv σ 0).2 * (X p₀).1 ≠ 0

/-- A holomorphic germ `h : (ℂ, 0) → (ℂ, 0)` is a holonomy map of the closed leaf path `γ`
on the local holomorphic transversal `σ` if it is realized by a continuous lifting `Γ` of `γ`
along holomorphic foliation charts covering `γ([0, 1])`. -/
def IsHolonomyMap (X : ℂ × ℂ → ℂ × ℂ) (γ : ℝ → ℂ × ℂ) (σ : ℂ → ℂ × ℂ) (h : ℂ → ℂ) : Prop :=
  ∃ ρ > 0,
    DifferentiableOn ℂ h (Metric.ball (0 : ℂ) ρ) ∧
    h 0 = 0 ∧
    ∃ Γ : ℝ × ℂ → ℂ × ℂ,
      ContinuousOn Γ (Set.Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) ρ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball (0 : ℂ) ρ, X (Γ (s, u)) ≠ 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Γ (s, 0) = γ s) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) ρ, Γ (0, u) = σ u ∧ Γ (1, u) = σ (h u)) ∧
      ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ > 0, ∃ r > 0, ∃ ρ' > 0, ρ' ≤ ρ ∧
          ∃ Ψ : ℂ × ℂ → ℂ × ℂ, ∃ τ : ℝ × ℂ → ℂ, ∃ η : ℂ → ℂ,
            DifferentiableOn ℂ Ψ (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) ∧
            Ψ (0, 0) = γ s₀ ∧
            (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ w ∈ Metric.ball (0 : ℂ) r,
              HasDerivAt (fun z => Ψ (z, w)) (X (Ψ (t, w))) t) ∧
            ((deriv (fun z => Ψ (z, 0)) 0).1 * (deriv (fun w => Ψ (0, w)) 0).2 -
              (deriv (fun z => Ψ (z, 0)) 0).2 * (deriv (fun w => Ψ (0, w)) 0).1 ≠ 0) ∧
            ContinuousOn τ ((Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ) ×ˢ Metric.ball (0 : ℂ) ρ') ∧
            ContinuousOn η (Metric.ball (0 : ℂ) ρ') ∧
            τ (s₀, 0) = 0 ∧ η 0 = 0 ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ, ∀ u ∈ Metric.ball (0 : ℂ) ρ',
              τ (s, u) ∈ Metric.ball (0 : ℂ) r ∧
              η u ∈ Metric.ball (0 : ℂ) r ∧
              Γ (s, u) = Ψ (τ (s, u), η u)

/-- The non-singular leaf through `p₀` is a complex limit cycle if its holonomy group is
nontrivial (there exists a closed leaf path based at some point `p` of the leaf whose holonomy
map on a local holomorphic transversal is not the identity germ). -/
def IsComplexLimitCycle (X : ℂ × ℂ → ℂ × ℂ) (p₀ : ℂ × ℂ) : Prop :=
  X p₀ ≠ 0 ∧
  ∃ p ∈ Leaf X p₀, ∃ γ : ℝ → ℂ × ℂ, ∃ σ : ℂ → ℂ × ℂ, ∃ h : ℂ → ℂ,
    IsLeafPath X γ ∧ γ 0 = p ∧ γ 1 = p ∧
    IsTransversal X p σ ∧
    IsHolonomyMap X γ σ h ∧
    ∀ ε > 0, ∃ u ∈ Metric.ball (0 : ℂ) ε, h u ≠ u

/-- A leaf `L ⊆ ℂ²` is algebraic if it is contained in the zero locus of a nonzero complex
polynomial `F ∈ ℂ[z, w]`. -/
def IsAlgebraicLeaf (L : Set (ℂ × ℂ)) : Prop :=
  ∃ F : MvPolynomial (Fin 2) ℂ,
    F ≠ 0 ∧ ∀ p ∈ L, MvPolynomial.eval (fun i => if i = 0 then p.1 else p.2) F = 0

/-- There exists a real-coefficient polynomial vector field `(P, Q)` on `ℝ²` (without common
nonconstant factor) whose corresponding algebraic foliation of `ℂ²` admits a complex limit cycle
which does not intersect the real plane `ℝ² ⊂ ℂ²` and is not an algebraic leaf. -/
theorem main :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      IsRelPrime P Q ∧
      ∃ p₀ : ℂ × ℂ,
        IsComplexLimitCycle (evalVec P Q) p₀ ∧
        (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∉ Leaf (evalVec P Q) p₀) ∧
        ¬ IsAlgebraicLeaf (Leaf (evalVec P Q) p₀) := by
  sorry

end OMA.S_mo_414554
