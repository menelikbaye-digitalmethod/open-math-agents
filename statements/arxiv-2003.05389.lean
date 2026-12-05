import Mathlib

open Set Filter
open scoped Topology

namespace OMA.S_arxiv_2003_05389

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Definition 2 expressed by its inequality for pairs of unit vectors. -/
def PowerConvex (Y : Type) [NormedAddCommGroup Y] (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 →
    c * ‖x - y‖ ^ p ≤ 1 - ‖x + y‖ / 2

def epigraph (F : X → EReal) : Set (X × ℝ) :=
  {xt | F xt.1 ≤ (xt.2 : EReal)}

/-- The already convexified internal functional of equation (38). -/
def ClosedProperConvex (F : X → EReal) : Prop :=
  (∀ x, F x ≠ ⊥) ∧ (∃ x, F x ≠ ⊤) ∧
    Convex ℝ (epigraph F) ∧ IsClosed (epigraph F)

noncomputable def power (p : ℝ) (x : X) : ℝ := ‖x‖ ^ p / p

noncomputable def tilt (F : X → EReal) (v : X →L[ℝ] ℝ) (x : X) : EReal :=
  F x + ((v x : ℝ) : EReal)

noncomputable def ground (F : X → EReal) (v : X →L[ℝ] ℝ) : EReal :=
  sInf (range (tilt F v))

noncomputable def proximalObjective (F : X → EReal) (p ε : ℝ) (x z : X) : EReal :=
  F z + ((power p (x - z) / ε : ℝ) : EReal)

noncomputable def regularized (F : X → EReal) (p ε : ℝ) (x : X) : ℝ :=
  (sInf (range (proximalObjective F p ε x))).toReal

noncomputable def duality (p : ℝ) (x : X) : X →L[ℝ] ℝ :=
  fderiv ℝ (power p) x

def GroundState (F : X → EReal) (p ε : ℝ) (v : X →L[ℝ] ℝ) (z : X) : Prop :=
  ∀ t : X, regularized F p ε z + v z ≤ regularized F p ε t + v t

/-- A genuine continuing step of Theorem 23(a)–(c), including the positive damping
root. The reference supergradient condition uses equation (43). The proximal
point of the tilted regularization is specified via the duality identity (54). -/
def Step (F₀ F₁ : X → EReal) (p ε : ℝ) (w : X →L[ℝ] ℝ) (x next : X)
    (v : X →L[ℝ] ℝ) : Prop :=
  v = w + (fderiv ℝ (regularized F₁ p ε) x - fderiv ℝ (regularized F₀ p ε) x) ∧
  v ≠ -fderiv ℝ (regularized F₀ p ε) x ∧
  ∃ x' z : X, ∃ τ : ℝ,
    let y := ‖x' - x‖⁻¹ • (x' - x)
    GroundState F₀ p ε v x' ∧
      duality p (x - z) = ε • (fderiv ℝ (regularized F₁ p ε) x + w) ∧
      0 < τ ∧
      duality p (x + τ • y - z) y = 0 ∧ next = x + τ • y

/-- An iteration follows a continuing step, or repeats the terminal state and
potential after the stopping criterion in part (a) is met. -/
def Iteration (F₀ F₁ : X → EReal) (p ε : ℝ) (w : X →L[ℝ] ℝ) (x next : X)
    (v : X →L[ℝ] ℝ) : Prop :=
  Step F₀ F₁ p ε w x next v ∨
    (v = w + (fderiv ℝ (regularized F₁ p ε) x - fderiv ℝ (regularized F₀ p ε) x) ∧
      v = -fderiv ℝ (regularized F₀ p ε) x ∧ next = x)

/-- Strong convergence in the infinite-dimensional case of Theorem 23 of
arXiv:2003.05389v3. The convexified domain is allowed to be unbounded, as in Remark 12.
The external potential and initial state are arbitrary. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ FiniteDimensional ℝ X →
    ∀ p q ε : ℝ, 1 < p → 1 < q → p⁻¹ + q⁻¹ = 1 → 0 < ε →
      PowerConvex X p → PowerConvex (X →L[ℝ] ℝ) q →
    ∀ F₀ F₁ : X → EReal, ClosedProperConvex F₀ → ClosedProperConvex F₁ →
      (∀ v : X →L[ℝ] ℝ, ground F₀ v ≠ ⊥ ∧ ground F₀ v ≠ ⊤) →
    ∀ (w : X →L[ℝ] ℝ) (x : ℕ → X) (v : ℕ → X →L[ℝ] ℝ),
      (∀ n, Iteration F₀ F₁ p ε w (x n) (x (n+1)) (v n)) →
      ∃ z z', Tendsto x atTop (𝓝 z) ∧ Tendsto v atTop (𝓝 z') ∧
        GroundState F₀ p ε z' z ∧ GroundState F₁ p ε w z := by
  sorry

end OMA.S_arxiv_2003_05389
