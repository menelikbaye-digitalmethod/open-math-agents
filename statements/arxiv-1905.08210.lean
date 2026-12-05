import Mathlib

/-!
# Inequalities for doubly nonnegative functions

Source: https://arxiv.org/abs/1905.08210
Credit: @max-otc

Conjecture: for every finite graph G and every bounded symmetric measurable nonnegative g on [0,1]^2
with nonnegative spectrum, t(G,g) ≥ (∫ g)^{|E(G)|}.
Conventions: [0,1] is `unitInterval` with Lebesgue measure. 'Nonnegative spectrum' means the integral
operator of g is positive semidefinite: ∫∫ g(x,y) f(x) f(y) ≥ 0 for all f in L². Edges are counted as pairs i < j
with G.Adj i j. Vertices are Fin n.
-/

open MeasureTheory

namespace OMA.S_arxiv_1905_08210

open scoped Classical in
/-- The set of edges of G as ordered pairs `i < j`. -/
noncomputable def edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)

/-- The homomorphism density `t(G,g)`. -/
noncomputable def t {n : ℕ} (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ) : ℝ :=
  ∫ x : Fin n → unitInterval, ∏ e ∈ edgePairs G, g (x e.1) (x e.2)

/-- The norm `‖g‖ = ∫ g`. -/
noncomputable def nrm (g : unitInterval → unitInterval → ℝ) : ℝ :=
  ∫ p : unitInterval × unitInterval, g p.1 p.2

/-- Nonnegative spectrum: the integral operator is positive semidefinite. -/
def NonnegSpectrum (g : unitInterval → unitInterval → ℝ) : Prop :=
  ∀ f : unitInterval → ℝ, MemLp f 2 volume →
    0 ≤ ∫ p : unitInterval × unitInterval, g p.1 p.2 * f p.1 * f p.2

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    NonnegSpectrum g →
    nrm g ^ (edgePairs G).card ≤ t G g := by
  sorry

end OMA.S_arxiv_1905_08210
