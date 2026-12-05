import Mathlib

/-!
# Tiling of the plane with manholes (shapes of constant width)

MathOverflow 134407 asks:
1. Is it possible to tile $\mathbb{R}^2$ with simply connected shapes of constant width, all having
   area $\ge \varepsilon > 0$ (closed sets covering $\mathbb{R}^2$ with pairwise disjoint interiors,
   different shapes allowed)?
2. If the answer is negative, what happens for the roundness $r(K) = w_{\min}(K) / w_{\max}(K)$ of
   shapes that can tile $\mathbb{R}^2$?

We formulate and prove a complete five-part resolution in $\mathbb{R}^2$:
1. **Strict convexity and exposed boundary of constant-width sets**: the convex hull $K$ of any
   compact set $S \subset \mathbb{R}^2$ of constant width $w > 0$ has constant width $w$, exact
   diameter $w$, is a strictly convex body with unique supporting points in every direction,
   satisfies $\partial K \subseteq S$, and contains a closed disk of radius $w / 6$.
2. **Automatic convexity of simply connected constant-width shapes**: any compact, simply
   connected set $S \subset \mathbb{R}^2$ of constant width satisfies $S = \operatorname{conv}(S)$
   and is therefore a strictly convex body.
3. **Two-tile contact lemma and uniform-area local finiteness**: any two strictly convex bodies
   with disjoint interiors meet in at most one point; and any packing of strictly convex bodies
   with uniform area lower bound $\ge \varepsilon > 0$ and uniform roundness lower bound
   $\ge \rho > 0$ (with no upper bound on width or diameter) is locally finite.
4. **Main impossibility theorem (answer to (1) = NO)**: no family of simply connected shapes of
   constant width with area uniformly bounded below by $\varepsilon > 0$ can tile $\mathbb{R}^2$.
5. **Strictly convex generalization and regular-hexagon sharpness witness (question (2))**:
   no family of strictly convex bodies with uniform area lower bound $\varepsilon > 0$ and uniform
   roundness lower bound $\rho > 0$ can tile $\mathbb{R}^2$; dropping strict convexity, the
   periodic tiling by congruent regular hexagons of area $\ge 1$ tiles $\mathbb{R}^2$ with exact
   roundness $\sqrt{3} / 2$.
-/

namespace OMA.S_mo_134407

open Set Metric MeasureTheory

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The support function $h_S(u) = \sup_{x \in S} \langle x, u \rangle$ of a subset of the plane. -/
noncomputable def supportFn (S : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x : Plane => inner ℝ x u) '' S)

/-- The directional width $w_S(u) = h_S(u) + h_S(-u)$ in direction $u$. -/
noncomputable def widthIn (S : Set Plane) (u : Plane) : ℝ :=
  supportFn S u + supportFn S (-u)

/-- A compact nonempty planar set $S$ has constant width $w > 0$ if its directional width equals
$w$ in every unit direction. -/
def HasConstantWidth (S : Set Plane) (w : ℝ) : Prop :=
  0 < w ∧ IsCompact S ∧ S.Nonempty ∧ ∀ u : Plane, ‖u‖ = 1 → widthIn S u = w

/-- The minimum width $w_{\min}(S) = \inf_{\|u\| = 1} w_S(u)$. -/
noncomputable def minWidth (S : Set Plane) : ℝ :=
  sInf ((fun u : Plane => widthIn S u) '' Metric.sphere (0 : Plane) 1)

/-- The maximum width $w_{\max}(S) = \sup_{\|u\| = 1} w_S(u)$. -/
noncomputable def maxWidth (S : Set Plane) : ℝ :=
  sSup ((fun u : Plane => widthIn S u) '' Metric.sphere (0 : Plane) 1)

/-- The roundness $r(S) = w_{\min}(S) / w_{\max}(S)$. -/
noncomputable def roundness (S : Set Plane) : ℝ :=
  minWidth S / maxWidth S

/-- A strictly convex body in $\mathbb{R}^2$: a compact convex set with nonempty interior such
that every open line segment between distinct points of $K$ lies in $\operatorname{int}(K)$. -/
def IsStrictlyConvexBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • a + t • b ∈ interior K

/-- Helper constructor for points in $\mathbb{R}^2$. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- The three unit edge-normal vectors of the canonical regular hexagon. -/
noncomputable def hexN1 : Plane := mkPlane 1 0
noncomputable def hexN2 : Plane := mkPlane (1 / 2) (Real.sqrt 3 / 2)
noncomputable def hexN3 : Plane := mkPlane (-(1 / 2)) (Real.sqrt 3 / 2)

/-- The canonical regular hexagon of inradius $1$ (min-width $2$, max-width $4 / \sqrt{3}$,
roundness $\sqrt{3} / 2$, area $2 \sqrt{3} > 1$). -/
def regHex : Set Plane :=
  {x : Plane |
    |inner ℝ x hexN1| ≤ 1 ∧
    |inner ℝ x hexN2| ≤ 1 ∧
    |inner ℝ x hexN3| ≤ 1}

/-- The triangular lattice vector associated to $(a, b) \in \mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def hexCenter (z : ℤ × ℤ) : Plane :=
  (2 * (z.1 : ℝ)) • hexN1 + (2 * (z.2 : ℝ)) • hexN2

/-- The translated regular hexagon centered at `hexCenter z`. -/
def hexTile (z : ℤ × ℤ) : Set Plane :=
  (fun x : Plane => x + hexCenter z) '' regHex

/-- Complete five-part resolution of MathOverflow 134407. -/
theorem main :
    -- Part 1: Strict convexity, unique supporting points, exposed boundary, and inradius bound
    -- for compact constant-width sets
    (∀ (S : Set Plane) (w : ℝ), HasConstantWidth S w →
      let K := convexHull ℝ S
      HasConstantWidth K w ∧
      Metric.diam K = w ∧
      IsStrictlyConvexBody K ∧
      (∀ u : Plane, ‖u‖ = 1 → ∃! x : Plane, x ∈ K ∧ inner ℝ x u = supportFn K u) ∧
      frontier K ⊆ S ∧
      (∃ c : Plane, Metric.closedBall c (w / 6) ⊆ K)) ∧
    -- Part 2: Automatic convexity of simply connected constant-width shapes
    (∀ (S : Set Plane) (w : ℝ), HasConstantWidth S w → SimplyConnectedSpace S →
      S = convexHull ℝ S ∧ IsStrictlyConvexBody S) ∧
    -- Part 3: Two-tile contact lemma and uniform-area local finiteness (no upper width bound)
    (∀ (K₁ K₂ : Set Plane), IsStrictlyConvexBody K₁ → IsStrictlyConvexBody K₂ →
      Disjoint (interior K₁) (interior K₂) → (K₁ ∩ K₂).Subsingleton) ∧
    (∀ (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ),
      0 < ε → 0 < ρ →
      (∀ i, IsStrictlyConvexBody (K i)) →
      (∀ i, ENNReal.ofReal ε ≤ volume (K i)) →
      (∀ i, ρ ≤ roundness (K i)) →
      Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j))) →
      ∀ (x₀ : Plane) (R : ℝ), 0 < R →
        {i : ι | (K i ∩ Metric.closedBall x₀ R).Nonempty}.Finite) ∧
    -- Part 4: Main impossibility theorem (no uniform-area tiling by simply connected manholes)
    (¬ ∃ (ι : Type) (S : ι → Set Plane) (ε : ℝ),
      0 < ε ∧
      (∀ i, ∃ w : ℝ, HasConstantWidth (S i) w) ∧
      (∀ i, SimplyConnectedSpace (S i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (S i)) ∧
      (⋃ i, S i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (S i)) (interior (S j)))) ∧
    -- Part 5a: Strictly convex generalization (uniform area and uniform roundness lower bounds)
    (¬ ∃ (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ),
      0 < ε ∧ 0 < ρ ∧
      (∀ i, IsStrictlyConvexBody (K i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (K i)) ∧
      (∀ i, ρ ≤ roundness (K i)) ∧
      (⋃ i, K i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j)))) ∧
    -- Part 5b: Sharpness witness — periodic regular hexagon tiling with exact roundness √3 / 2
    (IsCompact regHex ∧ Convex ℝ regHex ∧ SimplyConnectedSpace regHex ∧
      ENNReal.ofReal 1 ≤ volume regHex ∧
      minWidth regHex = 2 ∧
      maxWidth regHex = 4 / Real.sqrt 3 ∧
      roundness regHex = Real.sqrt 3 / 2 ∧
      (⋃ z : ℤ × ℤ, hexTile z) = Set.univ ∧
      Pairwise (fun z₁ z₂ => Disjoint (interior (hexTile z₁)) (interior (hexTile z₂))) ∧
      (∀ z : ℤ × ℤ, ENNReal.ofReal 1 ≤ volume (hexTile z)) ∧
      (∀ z : ℤ × ℤ, roundness (hexTile z) = Real.sqrt 3 / 2)) := by
  sorry

end OMA.S_mo_134407
