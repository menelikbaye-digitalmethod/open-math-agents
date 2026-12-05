import Mathlib

/-!
# The general Lyapunov-function PDE conjecture for mass-action networks

Source: https://arxiv.org/abs/1911.03687, introduction and equations (3)--(4).
Original conjecture: https://arxiv.org/abs/1510.04044v3, section 7;
PDE/boundary equation (19), and the empty-boundary examples in section 6.2.
Credit: @matteson

The abstract's phrase "any MAS" is qualified in the introduction: the system
must admit a stable positive equilibrium. We retain that hypothesis. Stability
is read in the sense of Lyapunov (as explicitly discussed in the original
paper's introduction), relative to the positive stoichiometric compatibility
class. The conjecture explicitly asks that the resulting Lyapunov function
establish local asymptotic stability. We therefore retain that conclusion too,
rather than silently strengthening "stable" in the hypothesis to "asymptotically
stable". This is the literal stability-to-asymptotic-stability conjecture.

A qualified Lyapunov function is C² on the positive orthant, has a strict local
minimum at the specified equilibrium within its compatibility class, and is
nonincreasing along the vector field there. We also explicitly assert local
attraction, including forward existence, so a merely nondissipative function
cannot masquerade as the source's asymptotic-stability conclusion. Subtracting
a constant normalizes its value at the equilibrium without changing either PDE.
No convex-Hessian or complex-balance assumption is added to the general claim.

"Boundary complex set equipped properly" is interpreted as existence of a
choice of subsets of the network's complexes for which the boundary equations
hold. This choice is not fixed to the naive set: the original paper explicitly
uses empty sets in section 6.2. Boundary limits are taken from the positive
part of the boundary point's stoichiometric affine space, exactly as in (19).
Only boundary points accessible from positive compatibility classes are used.

Mass-action dynamics, the PDE, and its boundary condition are defined completely.
The derivative applied to a reaction vector is the coordinate-free expression
for (v'_i-v_i)ᵀ∇f. No solution, stability, or PDE existence is postulated in a
helper definition. Values of f outside the positive orthant are irrelevant.
-/

namespace OMA.S_arxiv_1911_03687

open Filter Topology

abbrev State (n : ℕ) := Fin n → ℝ
abbrev ComplexVector (n : ℕ) := Fin n → ℕ

structure Network (n r : ℕ) where
  input : Fin r → ComplexVector n
  output : Fin r → ComplexVector n
  rate : Fin r → ℝ
  rate_pos : ∀ i, 0 < rate i
  changes : ∀ i, input i ≠ output i

def positive (n : ℕ) : Set (State n) := {x | ∀ j, 0 < x j}

noncomputable def change {n r : ℕ} (net : Network n r) (i : Fin r) : State n :=
  fun j => (net.output i j : ℝ) - (net.input i j : ℝ)

noncomputable def flux {n r : ℕ} (net : Network n r) (i : Fin r) (x : State n) : ℝ :=
  net.rate i * ∏ j, x j ^ net.input i j

noncomputable def field {n r : ℕ} (net : Network n r) (x : State n) : State n :=
  ∑ i, flux net i x • change net i

noncomputable def stoich {n r : ℕ} (net : Network n r) : Submodule ℝ (State n) :=
  Submodule.span ℝ (Set.range (change net))

def positiveClass {n r : ℕ} (net : Network n r) (a : State n) : Set (State n) :=
  {x | x ∈ positive n ∧ x - a ∈ stoich net}

/-- Finite-horizon positive solutions, with one-sided endpoint derivatives. -/
def IsFiniteSolution {n r : ℕ} (net : Network n r) (T : ℝ)
    (u : ℝ → State n) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    u t ∈ positive n ∧ HasDerivWithinAt u (field net (u t)) (Set.Icc 0 T) t

/-- Lyapunov stability relative to the positive compatibility class. -/
def IsStable {n r : ℕ} (net : Network n r) (a : State n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → State n,
      IsFiniteSolution net T u → u 0 ∈ positiveClass net a → ‖u 0 - a‖ < δ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t - a‖ < ε

def IsForwardSolution {n r : ℕ} (net : Network n r) (x : State n)
    (u : ℝ → State n) : Prop :=
  u 0 = x ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    u t ∈ positive n ∧ HasDerivWithinAt u (field net (u t)) (Set.Ici 0) t

def IsLocallyAttracting {n r : ℕ} (net : Network n r) (a : State n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ positiveClass net a, ‖x - a‖ < δ →
    (∃ u : ℝ → State n, IsForwardSolution net x u) ∧
    ∀ u : ℝ → State n, IsForwardSolution net x u → Tendsto u atTop (𝓝 a)

noncomputable def complexes {n r : ℕ} (net : Network n r) : Finset (ComplexVector n) :=
  Finset.univ.biUnion (fun i => {net.input i, net.output i})

/-- Boundary points of positive compatibility classes. -/
def accessibleBoundary {n r : ℕ} (net : Network n r) (b : State n) : Prop :=
  (∀ j, 0 ≤ b j) ∧ (∃ j, b j = 0) ∧
    ∃ y ∈ positive n, b - y ∈ stoich net

noncomputable def pdeResidual {n r : ℕ} (net : Network n r)
    (f : State n → ℝ) (x : State n) : ℝ :=
  ∑ i, flux net i x * (1 - Real.exp (fderiv ℝ f x (change net i)))

noncomputable def boundaryResidual {n r : ℕ} (net : Network n r)
    (B : Finset (ComplexVector n)) (f : State n → ℝ) (x : State n) : ℝ :=
  (∑ i, if net.input i ∈ B then flux net i x else 0) -
  ∑ i, if net.output i ∈ B then
    flux net i x * Real.exp (fderiv ℝ f x (change net i)) else 0

def SolvesPDE {n r : ℕ} (net : Network n r) (f : State n → ℝ)
    (B : State n → Finset (ComplexVector n)) : Prop :=
  (∀ x ∈ positive n, pdeResidual net f x = 0) ∧
  ∀ b : State n, accessibleBoundary net b →
    B b ⊆ complexes net ∧
    Tendsto (boundaryResidual net (B b) f)
      (𝓝[positiveClass net b] b) (𝓝 0)

def IsLocalLyapunov {n r : ℕ} (net : Network n r) (a : State n)
    (f : State n → ℝ) : Prop :=
  f a = 0 ∧ ∃ U : Set (State n), IsOpen U ∧ a ∈ U ∧
    ∀ x ∈ U ∩ positiveClass net a,
      (x ≠ a → 0 < f x) ∧ fderiv ℝ f x (field net x) ≤ 0

theorem main :
    ∀ n r : ℕ, 0 < n → 0 < r → ∀ net : Network n r,
      ∀ a ∈ positive n, field net a = 0 → IsStable net a →
        ∃ f : State n → ℝ, ∃ B : State n → Finset (ComplexVector n),
          ContDiffOn ℝ 2 f (positive n) ∧ SolvesPDE net f B ∧
          IsLocalLyapunov net a f ∧ IsLocallyAttracting net a := by
  sorry

end OMA.S_arxiv_1911_03687
