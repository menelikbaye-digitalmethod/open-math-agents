import Mathlib

/-!
# Commutator subgroup of a surface group

Source: https://mathoverflow.net/questions/38413 (Andy Putman, 2010-09-11; CC BY-SA).
Credit: @Toolbloxindex

Assume now that $p$ lies on one of the boundary components of $\Sigma_{g,n}$. Question : Does $S$ still generate $[\pi_1(\Sigma_{g,n},p),\pi_1(\Sigma_{g,n},p)]$?
Here $g \geq 1$, and $S$ consists of the based homotopy classes with a simple closed representative
whose complement has two components and whose image is the boundary of a one-holed torus on one side.

Conventions: The genus and boundary count are natural numbers. The surface is the boundary of a
real rectangular prism with $g$ square holes running through it, with $n$ further open squares
deleted from its top face. The rims of those deletions are the surface boundary. The surface and the
reference one-holed torus carry the subspace topology. A simple closed based curve is a Mathlib
`Path p p` on the real unit interval with only the required coincidence of its endpoints. The
complement has two Mathlib `connectedComponentIn` components. One component is the image of the
interior of the reference one-holed torus under an embedding that sends its boundary onto the
curve. The loop gives its class in Mathlib's `FundamentalGroup`, and generation means equality of
`Subgroup.closure` with `commutator`.

Not stated here: the interior-basepoint result, the observations about conjugates and the
diffeomorphism action, the finite-orbit-generation question, and the Torelli-group motivation.
-/

namespace OMA.S_mo_38413

/-- The open unit square in the plane with lower left corner at $(3i+1,1)$. -/
def inOpenSquare {R : Type*} [Semiring R] [LinearOrder R] (i : ℕ)
    (u : R × R) : Prop :=
  (↑(3 * i + 1) : R) < u.1 ∧ u.1 < (↑(3 * i + 2) : R) ∧ 1 < u.2 ∧ u.2 < 2

/-- The four edges of the closed unit square at index `i`. -/
def onSquareRim {R : Type*} [Semiring R] [LinearOrder R] (i : ℕ)
    (u : R × R) : Prop :=
  (↑(3 * i + 1) : R) ≤ u.1 ∧ u.1 ≤ (↑(3 * i + 2) : R) ∧
    1 ≤ u.2 ∧ u.2 ≤ 2 ∧ ¬ inOpenSquare i u

/-- A point on the prism boundary after removing the through-holes and top punctures. -/
def surfacePoint {R : Type*} [Semiring R] [LinearOrder R] (g n : ℕ)
    (q : (R × R) × R) : Prop :=
  let x := q.1.1
  let y := q.1.2
  let z := q.2
  let width : R := ↑(3 * (g + n) + 3)
  (0 ≤ x ∧ x ≤ width ∧ 0 ≤ y ∧ y ≤ 4 ∧ 0 ≤ z ∧ z ≤ 1) ∧
    (∀ i : Fin g, ¬ inOpenSquare i.val q.1) ∧
    (z = 0 ∨ z = 1 ∨ x = 0 ∨ x = width ∨ y = 0 ∨ y = 4 ∨
      ∃ i : Fin g, onSquareRim i.val q.1) ∧
    (z = 1 → ∀ j : Fin n, ¬ inOpenSquare (g + j.val) q.1)

/-- A point on the rim of one of the top-face punctures. -/
def punctureRimPoint {R : Type*} [Semiring R] [LinearOrder R] (g n : ℕ)
    (q : (R × R) × R) : Prop :=
  q.2 = 1 ∧ ∃ j : Fin n, onSquareRim (g + j.val) q.1

/-- A real coordinate model of the compact orientable genus-`g` surface with `n` boundary components. -/
abbrev Surface (g n : ℕ) := {q : (ℝ × ℝ) × ℝ // surfacePoint g n q}

/-- The manifold boundary in the chosen coordinate model. -/
def surfaceBoundary (g n : ℕ) : Set (Surface g n) :=
  {q | punctureRimPoint g n q.val}

/-- A loop whose parameter is injective after identifying the endpoints of the unit interval. -/
def simpleLoop {g n : ℕ} {p : Surface g n} (γ : Path p p) : Prop :=
  ∀ s t : unitInterval, (γ s = γ t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))

/-- The curve separates the surface into two components and bounds a one-holed torus on one side. -/
def cutsOffTorus {g n : ℕ} {p : Surface g n} (γ : Path p p) : Prop :=
  let curve := Set.range (fun t : unitInterval => γ t)
  let complement := curveᶜ
  ∃ (e : Surface 1 1 → Surface g n) (x y : Surface g n),
    Topology.IsEmbedding e ∧
      e '' surfaceBoundary 1 1 = curve ∧
      x ∈ complement ∧ y ∈ complement ∧
      connectedComponentIn complement x = e '' (surfaceBoundary 1 1)ᶜ ∧
      y ∉ connectedComponentIn complement x ∧
      connectedComponentIn complement x ∪ connectedComponentIn complement y = complement

/-- The based homotopy classes represented by simple loops cutting off a one-holed torus. -/
def torusLoopClasses {g n : ℕ} (p : Surface g n) :
    Set (FundamentalGroup (Surface g n) p) :=
  {a | ∃ γ : Path p p, simpleLoop γ ∧ cutsOffTorus γ ∧
    (Path.Homotopic.Quotient.mk γ : FundamentalGroup (Surface g n) p) = a}

theorem main : ∀ g n : ℕ, (1 ≤ g → ∀ p : Surface g n,
    (p ∈ surfaceBoundary g n →
      Subgroup.closure (torusLoopClasses p) = commutator (FundamentalGroup (Surface g n) p))) := by
  sorry

end OMA.S_mo_38413
