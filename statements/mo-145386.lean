import Mathlib

/-!
# Quasi-isometry of giant components in Erdős–Rényi graphs

Source: https://mathoverflow.net/questions/145386 (Michał Kotowski, 2013-10-20; CC BY-SA).
Credit: @Toolbloxindex

For each real $c > 1$, take two independent $G(n,c/n)$ graphs. The question asks, “Are those giant components quasi-isometric with high probability (with a quasi-isometry constant independent of $n$)?” The claim is that there are constants $C,L$ for which, with probability tending to one as $n$ tends to infinity, there are maps in both directions between the giant components satisfying the stated two-sided distance bounds.

Conventions: The vertex count $n$ is natural, and a graph is a Mathlib `SimpleGraph` on `Fin n`. Each giant is represented by the connected component whose vertex count strictly exceeds that of every other component. Pairs with a tie for largest in either graph are outside the event. The graph pair has the product of two Mathlib `SimpleGraph.binomialRandom` laws with parameter $c/n$. The probability, valued in the extended nonnegative reals, tends to $1$ along `Filter.atTop`. Its value is set to $0$ at the finitely many indices where $c/n$ is undefined or outside $[0,1]$ for $c>1$. The distances are Mathlib shortest-path distances in the induced graphs on the component vertex sets, cast to the reals. The real constants satisfy $C\geq 1$ and $L\geq 0$, may depend on $c$, and are shared by both directions. The maps may depend on the sampled pair, and each map separately satisfies the displayed inequalities for every pair of vertices in its domain.

Not stated here: The suggested extension to $c=1$.
-/

namespace OMA.S_mo_145386

open MeasureTheory
open scoped ENNReal

/-- The component `A` has strictly more vertices than every other component of `G`. -/
def IsUniqueLargest {n : ℕ} {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent) : Prop :=
  ∀ B : G.ConnectedComponent, (B ≠ A → B.supp.ncard < A.supp.ncard)

/-- The two-sided shortest-path distance bounds of the question for a map of components. -/
def HasDistanceBounds {n : ℕ} {G H : SimpleGraph (Fin n)}
    (A : G.ConnectedComponent) (B : H.ConnectedComponent)
    (C L : ℝ) (f : A.supp → B.supp) : Prop :=
  ∀ x y : A.supp,
    let d : ℝ := (G.induce A.supp).dist x y
    let d' : ℝ := (H.induce B.supp).dist (f x) (f y)
    (1 / C) * d - L ≤ d' ∧ d' ≤ C * d + L

/-- Both graphs have a unique largest component, with maps satisfying the bounds in both directions. -/
def giantComparisonEvent (n : ℕ) (C L : ℝ) :
    Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
  {graphs | ∃ (A : graphs.1.ConnectedComponent) (B : graphs.2.ConnectedComponent),
    IsUniqueLargest A ∧ IsUniqueLargest B ∧
      ∃ (f : A.supp → B.supp) (g : B.supp → A.supp),
        HasDistanceBounds A B C L f ∧ HasDistanceBounds B A C L g}

/-- Probability of the event under two independent draws, extended by zero at invalid indices. -/
noncomputable def giantComparisonProbability (c C L : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if h : 0 < n ∧ 0 ≤ c ∧ c ≤ (n : ℝ) then
    let p : unitInterval :=
      ⟨c / (n : ℝ), div_nonneg h.2.1 (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr h.1)).mpr h.2.2⟩
    let law := SimpleGraph.binomialRandom (Fin n) p
    (law.prod law) (giantComparisonEvent n C L)
  else 0

theorem main : ∀ c : ℝ, (1 < c →
    ∃ C L : ℝ, 1 ≤ C ∧ 0 ≤ L ∧
      Filter.Tendsto (giantComparisonProbability c C L) Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_145386
