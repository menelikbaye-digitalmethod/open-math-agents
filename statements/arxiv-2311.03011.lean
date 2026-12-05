import Mathlib

/-!
Full grid lattice polygons with maximal sum of squares of edge-lengths,
by Oliver Mantas Ališauskas, Giedrius Alkauskas and Valdas Dičiūnas.
Source: https://arxiv.org/abs/2311.03011, Conjecture in Section 1.3.

Translate the grid to coordinates from zero to n minus one. Since the polygon
visits every grid point exactly once, each side must be a primitive lattice
segment. For primitive sides with distinct endpoints, an interior intersection
can only be a proper crossing. Straight angles are permitted.
-/

namespace OMA.S_arxiv_2311_03011

abbrev Point := ℤ × ℤ
abbrev Side := Point × Point

def sides (p : List Point) : List Side :=
  p.zip (p.drop 1 ++ p.take 1)

def orient (a b c : Point) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def crosses (e f : Side) : Bool :=
  decide (orient e.1 e.2 f.1 * orient e.1 e.2 f.2 < 0) &&
    decide (orient f.1 f.2 e.1 * orient f.1 f.2 e.2 < 0)

def fullPolygon (n : ℕ) (p : List Point) : Prop :=
  p.length = n*n ∧ p.Nodup ∧
  p.all (fun a => decide (0 ≤ a.1 ∧ a.1 < (n : ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (n : ℤ))) = true ∧
  (sides p).all (fun (a,b) => (a.1-b.1).natAbs.gcd (a.2-b.2).natAbs == 1) = true ∧
  (sides p).Pairwise (fun e f => crosses e f = false)

def weight (p : List Point) : ℤ :=
  ((sides p).map (fun (a,b) => (a.1-b.1)^2 + (a.2-b.2)^2)).sum

/-- The integer polynomial for 729 times the conjectured maximum. -/
def scaledAlpha (n : ℕ) : ℤ :=
  let x : ℤ := n
  216*x^4 - 464*x^3 + (match n % 9 with
  | 0 => -972*x^2 + 4374*x - 1458
  | 1 => -876*x^2 + 2766*x - 1642
  | 2 => -924*x^2 + 2838*x - 1724
  | 3 => -972*x^2 + 4266*x - 1728
  | 4 => -876*x^2 + 2658*x - 1804
  | 5 => -924*x^2 + 2622*x - 1400
  | 6 => -972*x^2 + 4266*x - 1188
  | 7 => -876*x^2 + 2658*x - 1264
  | _ => -924*x^2 + 2838*x - 1292)

theorem main : ∀ n : ℕ, 9 ≤ n →
    IsGreatest {s : ℤ | ∃ p : List Point, fullPolygon n p ∧ s = 729 * weight p}
      (scaledAlpha n) := by sorry

end OMA.S_arxiv_2311_03011
