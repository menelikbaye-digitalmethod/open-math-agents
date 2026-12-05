import Mathlib

/-!
# A polygon-forcing conjecture

Source: https://mathoverflow.net/questions/277192, posed by yberman.
Credit: @matteson

This is the displayed conjecture in the source's My Problem section, with the
usual nondegenerate parameter range k,l >= 3. The standard cup/cap convention
for general position includes distinct x-coordinates, as well as no three
collinear points; see https://iti.mff.cuni.cz/series/2005/271.pdf, first page.
Both boundary chains include the two common endpoints, so a (k,l)-polygon has
k+l-2 vertices. The strict threshold is doubled rather than rounded.
-/

namespace OMA.S_mo_277192

abbrev Point := Fin 2 → ℝ

/-- General position for a finite planar point set in cup/cap problems. -/
def GeneralPosition (X : Finset Point) : Prop :=
  Set.InjOn (fun p : Point => p 0) (X : Set Point) ∧
    ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X,
      p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ ({p, q, r} : Set Point)

/-- The slope between two points; chains below have strictly increasing x. -/
noncomputable def slope (p q : Point) : ℝ := (q 1 - p 1) / (q 0 - p 0)

/-- Slopes of successive edges, in their left-to-right order. -/
noncomputable def edgeSlopes (L : List Point) : List ℝ :=
  (L.zip L.tail).map (fun e => slope e.1 e.2)

/-- An x-increasing chain whose successive slopes strictly decrease. -/
def IsCap (L : List Point) : Prop :=
  L.Pairwise (fun p q => p 0 < q 0) ∧ (edgeSlopes L).Pairwise (· > ·)

/-- An x-increasing chain whose successive slopes strictly increase. -/
def IsCup (L : List Point) : Prop :=
  L.Pairwise (fun p q => p 0 < q 0) ∧ (edgeSlopes L).Pairwise (· < ·)

/-- The source's C(X;k,l): a convex polygon with a k-cap and an l-cup as
its upper and lower boundary chains, including their common endpoints. -/
def HasPolygon (X : Finset Point) (k l : ℕ) : Prop := by
  classical
  exact ∃ cap cup : List Point,
    cap.length = k ∧ cup.length = l ∧ IsCap cap ∧ IsCup cup ∧
    cap.head? = cup.head? ∧ cap.getLast? = cup.getLast? ∧
    (cap.toFinset ∩ cup.toFinset =
      (cap.take 1 ++ cap.reverse.take 1).toFinset) ∧
    (∀ p ∈ cap ++ cup, p ∈ X) ∧
    ConvexIndependent ℝ
      (fun p : ((cap ++ cup).toFinset : Set Point) => (p : Point))

/-- The proposed bound, with no asymptotic or integer-division relaxation. -/
theorem main :
    ∀ k l : ℕ, 3 ≤ k → 3 ≤ l →
      ∀ X : Finset Point, GeneralPosition X →
        (k - 1) * (l - 1) < 2 * X.card →
        HasPolygon X 2 l ∨ HasPolygon X 3 3 ∨ HasPolygon X k 2 := by
  sorry

end OMA.S_mo_277192
