import Mathlib

/-!
# Differential forms on the simplex which are "constant towards the boundary"

Source: https://mathoverflow.net/questions/67861 (domenico fiorenza, 15 June 2011)
Credit: @sobrien032

Question. "is $\Omega^\bullet_{ctb}(\Delta^k)\hookrightarrow \Omega^\bullet(\Delta^k)$ a
quasiisomorphism? (equivalently, is $\Omega^\bullet_{ctb}(\Delta^k)$ acyclic in positive degree?).
Or, in completely explicit terms, is it true that if $\omega$ is a closed differential form on
$\Delta^k$ which is constant towards the boundary, one can find a primitive $\eta$ which is
constant towards the boundary?"

`main` states the affirmative answer in the question's explicit positive-degree formulation.

Conventions:
* The standard simplex has nonnegative barycentric coordinates summing to one. This is the
  standard reading of the term simplex and the mention of its faces. `coord` restores the
  zeroth barycentric coordinate from the remaining `k` coordinates, an affine chart of the
  sum-one hyperplane. `simplex` uses Mathlib's `stdSimplex` in this chart.
* `faceSupport p` consists of the positive barycentric coordinates at `p`, the vertices of
  its smallest face. The projection is to that face's affine span in Euclidean barycentric
  coordinates. `faceProj` sets the coordinates outside the support to zero and redistributes
  their total equally over the support. The support is nonempty for every `p` in the simplex.
* A form on the simplex is represented by an ambient function in the affine chart with values
  in Mathlib's continuous alternating maps; `Smooth` requires the function to be C^∞ on an
  open neighborhood of the simplex. The tangent directions are those of the sum-one hyperplane.
  Mathlib's `extDeriv` is applied to the extension and tested on the simplex. Extensions
  agreeing on the simplex have the same derivative on the interior and hence, by
  continuity, on its closure.
* `pull` precomposes the alternating map by the derivative of the map between charts. Since
  the face projection lands in the smallest face for points in the simplex, this expresses
  pullback of the restricted form. The eventual equality uses a neighborhood within the
  simplex and is required at every point, including all boundary strata.
* `k` ranges over all natural dimensions and `n + 1` over all positive form degrees. The
  explicit primitive formulation already expresses the requested acyclicity. Degree zero of
  the inclusion agrees because closed functions are constant on the connected simplex.
  Historical remarks, examples and suggestions for proof methods do not add claims.
-/

open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators

namespace OMA.S_mo_67861

abbrev Model (k : ℕ) := Fin k → ℝ

def coord {k : ℕ} (x : Model k) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ i, x i) x

def simplex (k : ℕ) : Set (Model k) :=
  {x | coord x ∈ stdSimplex ℝ (Fin (k + 1))}

open Classical in
noncomputable def faceSupport {k : ℕ} (p : Model k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i => 0 < coord p i

noncomputable def faceProj {k : ℕ} (s : Finset (Fin (k + 1))) (x : Model k) : Model k :=
  fun j => if j.succ ∈ s then coord x j.succ +
    (1 - ∑ i ∈ s, coord x i) / s.card else 0

abbrev Form (k n : ℕ) := Model k → Model k [⋀^Fin n]→L[ℝ] ℝ

def Smooth {k n : ℕ} (w : Form k n) : Prop :=
  ∃ U : Set (Model k), IsOpen U ∧ simplex k ⊆ U ∧ ContDiffOn ℝ ∞ w U

noncomputable def pull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : E → F) (w : F → F [⋀^Fin n]→L[ℝ] ℝ) (x : E) : E [⋀^Fin n]→L[ℝ] ℝ :=
  (w (f x)).compContinuousLinearMap (fderiv ℝ f x)

def ConstantTowardsBoundary {k n : ℕ} (w : Form k n) : Prop :=
  ∀ p ∈ simplex k,
    w =ᶠ[𝓝[simplex k] p] pull (faceProj (faceSupport p)) w

/-- In each positive degree, every closed boundary-constant form has a boundary-constant primitive. -/
theorem main : ∀ k n : ℕ, ∀ w : Form k (n + 1), Smooth w →
    ConstantTowardsBoundary w → (∀ x ∈ simplex k, extDeriv w x = 0) →
    ∃ a : Form k n, Smooth a ∧ ConstantTowardsBoundary a ∧
      (∀ x ∈ simplex k, extDeriv a x = w x) := by
  sorry

end OMA.S_mo_67861
