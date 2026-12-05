import Mathlib

/-!
# Formal Statement for MathOverflow 391284: Characterizing the Dual Space `BV*`

Source: https://mathoverflow.net/questions/391284

Given the space `BV(ℝ^d)` of functions of bounded variation, what characterizes its continuous
dual `BV*`? In particular:
- For nonnegative Borel measures `μ`, Williams–Ziemer (1977) characterize `μ ∈ BV(ℝ^d)*` via the
  ball-growth bound `μ(B(x, r)) ≤ C r^{d-1}` (uniformly in `x` and `r > 0`).
- For signed measures / distributions `ν`, Phuc–Torres (2008, 2017) prove the three-way
  equivalence between:
  1. `ν ∈ BV*` (`|∫ u dν| ≤ M ∫ ‖∇u‖`),
  2. `ν = div F` for a bounded vector field `F ∈ L^∞`, and
  3. the perimeter bound `|ν(X)| ≤ M · Per(X)` — crucially involving the absolute value of the
     signed measure `|ν(X)|` rather than the total variation measure `|ν|(X)`.

We formalize four complementary parts capturing the full continuous and discrete theory:
1. **Exact 1D Phuc–Torres & Williams–Ziemer characterizations + smooth oscillatory witness:**
   For continuous signed densities `ν : ℝ → ℝ`, exact three-way equivalence between `BV(ℝ)*`
   duality, existence of a uniformly `M`-bounded primitive `F - c`, and the `2 M` interval
   perimeter bound; exact `L^1` characterization for nonnegative densities `μ ≥ 0`; and the
   explicit `C^1` decaying oscillatory density `oscDensity x = cos x / √(1 + x²)` with infinite
   total variation (`∫ |oscDensity| = ∞`) yet bounded primitive (`|prim1D oscDensity x| ≤ 2`),
   hence in `BV(ℝ)*` with uniform interval bound `|∫_a^b oscDensity| ≤ 4`.
2. **General `d`-dimensional Phuc–Torres sufficiency & box-perimeter bound:**
   For every `d : ℕ` and every `C^1` vector field `F : (Fin d → ℝ) → (Fin d → ℝ)` with uniform
   Euclidean bound `‖F(x)‖₂ ≤ M`, `div F` satisfies both the `BV(ℝ^d)*` duality bound for all
   `u ∈ C^1_c(ℝ^d)` and the exact box-perimeter bound `|∫_Q div F| ≤ M · Per(Q)` for every
   axis-aligned box `Q`.
3. **General `d`-dimensional Williams–Ziemer necessity:**
   For every `d ≥ 1`, explicit `C^1_c(ℝ^d)` product cutoffs `φ` with `φ = 1` on `[x - r, x + r]^d`
   and `∫ ‖∇φ‖₂ ≤ 2 d · 4^{d-1} r^{d-1}`, yielding the ball-growth necessity
   `μ(B₂(x, r)) ≤ μ([x - r, x + r]^d) ≤ 2 d · 4^{d-1} K r^{d-1}` for every nonnegative Borel
   measure `μ` satisfying the `BV(ℝ^d)*` test-function bound.
4. **Exact discrete coarea formula & full three-way Phuc–Torres equivalence on finite graphs:**
   For every finite simple graph `G = (V, E)`, the exact discrete coarea formula for `graphTV`
   and the exact three-way equivalence between discrete `BV*` duality, bounded skew-symmetric
   divergence flows `graphDiv G F = ν`, and the signed cut-perimeter bound
   `|∑_{v ∈ X} ν v| ≤ M · graphPerim G X`.
-/

namespace OMA.S_mo_391284

open MeasureTheory

/-- Compactly supported continuously differentiable functions on `ℝ`. -/
def IsC1Compact1D (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ HasCompactSupport u

/-- Primitive of a 1D density anchored at `0`. -/
noncomputable def prim1D (ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, ν t

/-- Explicit smooth decaying oscillatory density with infinite `L^1` norm and bounded primitive. -/
noncomputable def oscDensity (x : ℝ) : ℝ :=
  Real.cos x / Real.sqrt (1 + x ^ 2)

/-- Euclidean `ℓ^2` norm on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (v i) ^ 2)

/-- Partial derivative along coordinate `i : Fin d`. -/
noncomputable def partialDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- Gradient vector field on `Fin d → ℝ`. -/
noncomputable def grad {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => partialDeriv u i x

/-- Divergence of a vector field `F : (Fin d → ℝ) → (Fin d → ℝ)`. -/
noncomputable def divergence {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, partialDeriv (fun y => F y i) i x

/-- Compactly supported continuously differentiable functions on `Fin d → ℝ`. -/
def IsC1Compact (d : ℕ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ HasCompactSupport u

/-- Closed axis-aligned box `∏ i, [a i, b i]` in `Fin d → ℝ`. -/
def axisBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun i => Set.Icc (a i) (b i))

/-- `(d - 1)`-dimensional surface perimeter of an axis-aligned box `∏ i, [a i, b i]`. -/
def boxPerimeter {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  2 * ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, (b j - a j)

/-- Discrete total variation `‖u‖_TV = (1/2) ∑_{x ~ y} |u x - u y|` on a finite simple graph. -/
noncomputable def graphTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then |u x - u y| else 0

/-- Edge-boundary perimeter `|∂X| = |{(x, y) ∈ E : x ∈ X, y ∉ X}|` of a vertex subset `X`. -/
def graphPerim {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  ((Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X)).card : ℝ)

/-- Discrete divergence `(div F)(x) = ∑_{y ~ x} F x y` of a flow on a finite simple graph. -/
def graphDiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → V → ℝ) (x : V) : ℝ :=
  ∑ y : V, if G.Adj x y then F x y else 0

/-- A skew-symmetric edge flow bounded in absolute value by `M` on every edge of `G`. -/
def IsBoundedFlow {V : Type*} (G : SimpleGraph V) (M : ℝ) (F : V → V → ℝ) : Prop :=
  (∀ x y, F x y = -F y x) ∧ (∀ x y, G.Adj x y → |F x y| ≤ M)

/-- Main theorem characterizing `BV*` via Williams–Ziemer ball growth, Phuc–Torres divergence
representations, perimeter bounds, oscillatory infinite-total-variation witnesses, and exact
discrete graph equivalence. -/
theorem main :
    -- Part 1: Exact 1D Phuc–Torres & Williams–Ziemer characterizations + oscillatory witness
    ((∀ (ν : ℝ → ℝ) (M : ℝ), Continuous ν → 0 ≤ M →
        ((∀ u : ℝ → ℝ, IsC1Compact1D u →
            |∫ x : ℝ, u x * ν x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
          (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M)) ∧
        ((∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) ↔
          (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M))) ∧
     (∀ (μ : ℝ → ℝ) (M : ℝ), Continuous μ → (∀ x, 0 ≤ μ x) → 0 ≤ M →
        ((∀ u : ℝ → ℝ, IsC1Compact1D u →
            |∫ x : ℝ, u x * μ x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
          (Integrable μ ∧ ∫ x : ℝ, μ x ≤ 2 * M))) ∧
     (ContDiff ℝ 1 oscDensity ∧
      ¬ Integrable (fun x : ℝ => |oscDensity x|) ∧
      (∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < ∫ x in (0 : ℝ)..R, |oscDensity x|) ∧
      (∀ x : ℝ, |prim1D oscDensity x| ≤ 2) ∧
      (∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * oscDensity x| ≤ 2 * ∫ x : ℝ, |deriv u x|) ∧
      (∀ a b : ℝ, a ≤ b → |∫ x in a..b, oscDensity x| ≤ 4))) ∧
    -- Part 2: General d-dimensional Phuc–Torres sufficiency & box-perimeter bound
    (∀ (d : ℕ) (F : (Fin d → ℝ) → (Fin d → ℝ)) (M : ℝ),
        ContDiff ℝ 1 F → 0 ≤ M → (∀ x, euclidNorm (F x) ≤ M) →
        (∀ u : (Fin d → ℝ) → ℝ, IsC1Compact d u →
          |∫ x : Fin d → ℝ, u x * divergence F x| ≤
            M * ∫ x : Fin d → ℝ, euclidNorm (grad u x)) ∧
        (∀ a b : Fin d → ℝ, (∀ i, a i ≤ b i) →
          |∫ x in axisBox a b, divergence F x| ≤ M * boxPerimeter a b)) ∧
    -- Part 3: General d-dimensional Williams–Ziemer necessity & product cutoffs
    (∀ (d : ℕ), 1 ≤ d →
        (∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
          ∃ φ : (Fin d → ℝ) → ℝ,
            IsC1Compact d φ ∧
            (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
            (∀ y ∈ axisBox (fun i => x i - r) (fun i => x i + r), φ y = 1) ∧
            (∀ y, (∃ i, 2 * r ≤ |y i - x i|) → φ y = 0) ∧
            ∫ y : Fin d → ℝ, euclidNorm (grad φ y) ≤
              2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1)) ∧
        (∀ (μ : Measure (Fin d → ℝ)) (K : ℝ), 0 ≤ K →
          (∀ φ : (Fin d → ℝ) → ℝ, IsC1Compact d φ → (∀ y, 0 ≤ φ y) →
            ∫⁻ y, ENNReal.ofReal (φ y) ∂μ ≤
              ENNReal.ofReal (K * ∫ y : Fin d → ℝ, euclidNorm (grad φ y))) →
          ∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
            μ {y | euclidNorm (y - x) ≤ r} ≤
              μ (axisBox (fun i => x i - r) (fun i => x i + r)) ∧
            μ (axisBox (fun i => x i - r) (fun i => x i + r)) ≤
              ENNReal.ofReal (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * K * r ^ (d - 1)))) ∧
    -- Part 4: Exact discrete coarea formula & three-way discrete Phuc–Torres equivalence
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u : V → ℝ,
          let vals := (Finset.univ.image u).sort (· ≤ ·)
          graphTV G u =
            ∑ m ∈ Finset.range (vals.length - 1),
              (vals.getD (m + 1) 0 - vals.getD m 0) *
                graphPerim G (Finset.univ.filter (fun v => vals.getD m 0 < u v))) ∧
        (∀ (ν : V → ℝ) (M : ℝ), (∑ v : V, ν v = 0) → 0 ≤ M →
          ((∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) ↔
            (∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν)) ∧
          ((∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν) ↔
            (∀ X : Finset V, |∑ v ∈ X, ν v| ≤ M * graphPerim G X)))) := by
  sorry

end OMA.S_mo_391284
