import Mathlib

/-!
# Hard Lefschetz and Hodge–Riemann for the intersection polytope algebra

Thomas Wannerer, arXiv:2504.16678v3, Conjecture 1.8.
https://arxiv.org/html/2504.16678v3#S1
-/

namespace OMA.S_arxiv_2504_16678

open MeasureTheory

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev Polytope (n : ℕ) := {P : Set (Space n) //
  ∃ s : Finset (Space n), convexHull ℝ (s : Set (Space n)) = P}

abbrev Lines (n : ℕ) := Finset (Submodule ℝ (Space n))

def spanningLines {n : ℕ} (E : Lines n) : Prop :=
  (∀ L ∈ E, Module.finrank ℝ L = 1) ∧
    Submodule.span ℝ {u : Space n | ∃ L ∈ E, u ∈ L} = ⊤

def dot {n : ℕ} (u x : Space n) : ℝ := ∑ j, u j * x j

/-- A nonzero functional exposing a face of ambient codimension one. -/
def facetConormal {n : ℕ} (P : Polytope n) (u : Space n) : Prop :=
  u ≠ 0 ∧ ∃ a : ℝ,
    (∀ x ∈ P.val, dot u x ≤ a) ∧
      {x ∈ P.val | dot u x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ P.val | dot u x = a}).direction = n - 1

def supportedBy {n : ℕ} (E : Lines n) (P : Polytope n) : Prop :=
  ∀ u, facetConormal P u → ∃ L ∈ E, u ∈ L

def centrallySymmetric {n : ℕ} (P : Polytope n) : Prop :=
  ∃ c : Space n, ∀ x : Space n, x ∈ P.val ↔ (2 : ℝ) • c - x ∈ P.val

/-- Representatives of the cone in Definition 1.7. -/
def coneRepresentative {n : ℕ} (E : Lines n) (P : Polytope n) : Prop :=
  supportedBy E P ∧ centrallySymmetric P ∧
    ∀ L ∈ E, ∃ u ∈ L, facetConormal P u

/-- The coefficient of degree `d` of the Lagrange basis polynomial at sample `s`.
The positive samples `1,...,n+1` recover homogeneous components by dilation. -/
noncomputable def projectionWeight (n d s : ℕ) : ℝ :=
  let p : Polynomial ℝ := ∏ j ∈ (Finset.Icc 1 (n+1)).erase s,
    (Polynomial.X - Polynomial.C (j : ℝ)) * Polynomial.C (((s : ℝ) - (j : ℝ))⁻¹)
  p.coeff d

/-- Euler evaluation of an intersection product of ordinary polytope classes.
This is the volume of relative translations for which their intersection is nonempty. -/
noncomputable def relativeTranslationVolume {n : ℕ} : List (Set (Space n)) → ℝ
  | [] => 1
  | A :: rest =>
    (volume {z : Fin rest.length → Space n | ∃ x ∈ A, ∀ i, x - z i ∈ rest.get i}).toReal

abbrev Factor (n : ℕ) := ℕ × Set (Space n)

/-- A factor stores the dilation degree and a polytope. This evaluates the Euler
characteristic of the product after projecting each factor to that degree. -/
noncomputable def scalarProduct {n : ℕ} (factors : List (Factor n)) : ℝ :=
  ∑ t : Fin factors.length → Fin (n+1),
    (∏ i : Fin factors.length,
      projectionWeight n (factors.get i).1 ((t i).val+1)) *
      relativeTranslationVolume (List.ofFn (fun i : Fin factors.length =>
        (fun x : Space n => (((t i).val+1 : ℕ) : ℝ) • x) '' (factors.get i).2))

/-- A finite real linear combination of products of `k` degree-one generators. -/
abbrev Combination (n k : ℕ) := List (ℝ × (Fin k → Polytope n))

def allowedCombination {n k : ℕ} (E : Lines n) (x : Combination n k) : Prop :=
  ∀ a ∈ x, ∀ i, supportedBy E (a.2 i)

def generatorFactors {n : ℕ} (ps : List (Polytope n)) : List (Factor n) :=
  ps.map (fun P => (n-1, P.val))

def reflectedFactors {n : ℕ} (ps : List (Polytope n)) : List (Factor n) :=
  ps.map (fun P => (n-1, (fun x : Space n => -x) '' P.val))

/-- Vanishing after multiplication by additional degree-one generators.
Poincaré duality in the full intersection algebra detects a class of
intersection degree `r` by pairing with dilation degree `r` classes `[Q]_r`.
Intersection degrees above `n` vanish. -/
noncomputable def vanishesAfter {n k : ℕ} (x : Combination n k) (tail : List (Polytope n)) : Prop :=
  let r := k + tail.length
  if r ≤ n then
    ∀ Q : Polytope n,
      (x.map (fun a => a.1 * scalarProduct
        (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r, Q.val)]))).sum = 0
  else True

/-- Euler–Verdier sends `ℓ_P` to `-ℓ_{-P}`. On a product of `k` such factors
it reflects every polytope and introduces the sign `(-1)^k`. -/
noncomputable def hodgeValue {n k : ℕ} (x : Combination n k) (tail : List (Polytope n)) : ℝ :=
  (x.map (fun a => (x.map (fun b => (-1 : ℝ)^k * a.1 * b.1 *
    scalarProduct (reflectedFactors (List.ofFn a.2) ++
      generatorFactors (List.ofFn b.2 ++ tail)))).sum)).sum

/-- The statements of Conjecture 1.8 in homogeneous scalar coordinates.
At the top degree, Euler evaluation gives the coefficient of the point class. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n-2*k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])) := by
  sorry

end OMA.S_arxiv_2504_16678
