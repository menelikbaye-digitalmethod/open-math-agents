import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Support

/-!
# Robust stabilization of a smooth stochastic flow by noise

Source: https://mathoverflow.net/questions/475330
Credit: @ruben-deev

We use embedded compact connected manifolds without boundary, presented as smooth
neighbourhood retracts. Their tangent spaces are the ranges of the differentials of
the retraction. Whitney embedding, tubular neighbourhoods and smooth cutoffs give this
presentation for every manifold and list of smooth fields in the question. Equivalent
Riemannian metrics on a compact manifold have the same Lyapunov exponents.

For a fixed integer horizon T, the inner mesh limit below is the weak Euler
approximation to the joint Itô equation for position and derivative. Independent
symmetric signs have mean zero and identity covariance. The step uses the full
Stratonovich-to-Itô correction, and its derivative propagates the tangent map.
The terminal test is bounded and continuous, so this inner limit gives its expectation
for the actual flow. This follows by the diffusion approximation on each bounded set
and localization: smooth compactly supported coefficients give linear growth in the
derivative variable and a nonexplosive lifted equation.

The outer test is equivalent to strict negativity of the deterministic top exponent
whose almost-sure existence is part of the source preliminaries. If it is negative,
choose c between zero and its negative and apply bounded convergence. Conversely, if
the exponent were greater than -c, the clipped test would converge to one. Composing
with the retraction differential only changes the tangent operator norm by fixed
multiplicative bounds at the starting point.
-/

namespace OMA.S_mo_475330
open Filter
open scoped Topology BigOperators ContDiff
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Field (n : ℕ) := E n → E n

def manifold {n : ℕ} (U : Set (E n)) (r : Field n) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ r U ∧ r '' U ⊆ U ∧
  (∀ x ∈ U, r (r x) = r x) ∧ IsCompact (r '' U) ∧ IsConnected (r '' U)

def smoothTangent {n : ℕ} (U : Set (E n)) (r V : Field n) : Prop :=
  ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
  ∀ x ∈ r '' U, fderiv ℝ r x (V x) = V x

def bracket {n : ℕ} (V W : Field n) : Field n :=
  fun x => fderiv ℝ W x (V x) - fderiv ℝ V x (W x)

inductive Word {n : ℕ} (fields : List (Field n)) : Field n → Prop where
  | gen {V} : V ∈ fields → Word fields V
  | lie {V W} : Word fields V → Word fields W → Word fields (bracket V W)

def hormander {n : ℕ} (U : Set (E n)) (r : Field n) (fields : List (Field n)) : Prop :=
  ∀ x ∈ r '' U, ∀ v : E n, fderiv ℝ r x v = v →
    v ∈ Submodule.span ℝ {w | ∃ V, Word fields V ∧ w = V x}

/-- One weak Euler step of size h with one independent sign per noise field. -/
def step {n : ℕ} (b : Field n) (s : List (Field n)) (h : ℝ)
    (signs : Fin s.length → Bool) : Field n := fun x =>
  x + h • (b x + (1/2 : ℝ) • ∑ i : Fin s.length,
    fderiv ℝ (s.get i) x (s.get i x)) +
    Real.sqrt h • ∑ i : Fin s.length, (if signs i then (1:ℝ) else -1) • s.get i x

/-- Average a bounded terminal test over k independent steps.
J is the tangent map from the fixed initial ambient space. -/
def average {n : ℕ} (b : Field n) (s : List (Field n)) (h scale : ℝ) :
    ℕ → E n → (E n →L[ℝ] E n) → ℝ
  | 0, _, J => min 1 (scale * ‖J‖)
  | k+1, x, J =>
    (∑ e : Fin s.length → Bool, average b s h scale k
      (step b s h e x) ((fderiv ℝ (step b s h e) x).comp J)) /
      (2:ℝ)^s.length

def negativeTop {n : ℕ} (U : Set (E n)) (r b : Field n) (s : List (Field n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ r '' U, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      average b s ((T:ℝ) / N) (Real.exp (c*T)) N x (fderiv ℝ r x) < ε

theorem main : ∀ (n : ℕ) (U : Set (E n)) (r b : Field n),
    manifold U r → smoothTangent U r b →
    ∃ s : List (Field n), (∀ V ∈ s, smoothTangent U r V) ∧ hormander U r s ∧
      ∀ t : List (Field n), (∀ V ∈ t, smoothTangent U r V) → negativeTop U r b (s ++ t) := by
  sorry

end
end OMA.S_mo_475330
