import Mathlib

/-!
# Uniform degree bounds for affine parabolic Kazhdan–Lusztig polynomials

Source: https://mathoverflow.net/questions/497012 (naf, 2025-07-01; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Is the degree of $n_{y,x}$ bounded as $x,y$ runs through all pairs of elements in $W$ corresponding to alcoves in the dominant Weyl chamber?” For each affine Weyl group associated to a simple root system, a single bound must work for all such pairs with Soergel's normalization of Deodhar's polynomials.

Conventions: Simple root systems are finite, reduced, irreducible and crystallographic.
The classified affine diagrams present these groups via Mathlib's `CoxeterMatrix`.
Node 0 is affine, the other nodes generate the finite Weyl group `W_f`,
an edge label 0 represents infinite order, and a missing edge has label 2.
The fundamental alcove is in the dominant chamber, and the alcove of an element
is its left action on that alcove. Dominant alcoves are indexed by the minimal
representatives of the cosets `W_f x`, detected by Mathlib's Coxeter length.
Bruhat order uses the reduced subword condition. The antispherical right module
uses `H_s^2 = (v⁻¹ - v) H_s + 1` and the finite sign character `H_s ↦ -v`.
Its standard-basis vectors are encoded by finitely supported functions with
coefficients in Mathlib's `LaurentPolynomial ℤ`. The polynomial `n_{y,x}` is
the coefficient at `y` in the bar-invariant vector with leading term at `x`
and lower coefficients in `v ℤ[v]`. Degree is the largest exponent of `v`
in `WithBot ℤ` with degree bottom for zero, and the bound is a natural number.

Not stated here: The suggested comparison with the maximum degree of Lusztig's polynomials, including the rank-at-most-two observation, their finiteness and the tentative positive-root bound, and Soergel's relation for sufficiently deep alcoves.
-/

namespace OMA.S_mo_497012

/-- The irreducible affine Weyl types, with parameters starting at each family's minimum rank. -/
inductive AffineType
  | A (k : ℕ)
  | B (k : ℕ)
  | C (k : ℕ)
  | D (k : ℕ)
  | E6
  | E7
  | E8
  | F4
  | G2

/-- The finite root system's rank. The affine diagram has one additional node, labelled 0. -/
def AffineType.rank : AffineType → ℕ
  | .A k => k + 1
  | .B k => k + 3
  | .C k => k + 2
  | .D k => k + 4
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .G2 => 2

/-- The label of the edge between increasing node indices in an affine E diagram.
In the finite diagram, node 2 attaches to 4, and the remaining nodes form a path. -/
def exceptionalELabel (affineNeighbor i j : ℕ) : ℕ :=
  if (i = 0 ∧ j = affineNeighbor) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
      (3 ≤ i ∧ j = i + 1) then 3 else 2

/-- The label of the edge between distinct nodes in increasing order, with 2 for no edge. -/
def AffineType.edgeLabel (d : AffineType) (i j : ℕ) : ℕ :=
  match d with
  | .A 0 => 0
  | .A (k + 1) => if j = i + 1 ∨ (i = 0 ∧ j = k + 2) then 3 else 2
  | .B k =>
      if (i = 0 ∧ j = 2) ∨ (1 ≤ i ∧ j = i + 1) then
        if j = k + 3 then 4 else 3
      else 2
  | .C k =>
      if j = i + 1 then
        if i = 0 ∨ j = k + 2 then 4 else 3
      else 2
  | .D k =>
      if (i = 0 ∧ j = 2) ∨ (1 ≤ i ∧ j = i + 1 ∧ j < k + 4) ∨
          (i = k + 2 ∧ j = k + 4) then 3 else 2
  | .E6 => exceptionalELabel 2 i j
  | .E7 => exceptionalELabel 1 i j
  | .E8 => exceptionalELabel 8 i j
  | .F4 => if j = i + 1 then (if i = 2 then 4 else 3) else 2
  | .G2 => if i = 1 ∧ j = 2 then 6 else (if i = 0 ∧ j = 2 then 3 else 2)

/-- The entries of the marked affine Coxeter matrix. -/
def AffineType.exponent (d : AffineType) (i j : Fin (d.rank + 1)) : ℕ :=
  if i = j then 1 else d.edgeLabel (min i.val j.val) (max i.val j.val)

/-- Minimal representatives for the cosets obtained by acting on the left by the finite
simple reflections. Their alcoves lie in the dominant chamber. -/
def IsDominant {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group) : Prop :=
  ∀ s : Fin (r + 1), (s.val ≠ 0 →
    M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x))

/-- Non-strict Bruhat order by the reduced subword criterion. -/
def bruhatLE {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y x : M.Group) : Prop :=
  ∃ u w : List (Fin (r + 1)),
    u.Sublist w ∧ M.toCoxeterSystem.IsReduced u ∧ M.toCoxeterSystem.IsReduced w ∧
      M.toCoxeterSystem.wordProd u = y ∧ M.toCoxeterSystem.wordProd w = x

/-- The monomial terms of the inverse simple generator action on a standard-basis vector,
as triples of basis index, Laurent exponent, and integer coefficient. -/
def inverseSimpleTerms {W : Type} (x xs : W) (dominant increasing : Bool) :
    List (W × ℤ × ℤ) :=
  if dominant then
    if increasing then [(xs, 0, 1), (x, 1, 1), (x, -1, -1)] else [(xs, 0, 1)]
  else
    [(x, -1, -1)]

open Classical in
/-- The bar of a standard-basis vector given a reduced expression. Start at the fundamental
alcove and act on the right by the inverse simple Hecke generators in word order. -/
noncomputable def barOfWord {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ LaurentPolynomial ℤ :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := inverseSimpleTerms x xs (decide (IsDominant M xs))
        (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length xs))
      terms.foldl (fun acc (y, exponent, coeff) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C coeff * LaurentPolynomial.T exponent)) 0)
    (Finsupp.single 1 1)

/-- Invariance under the semilinear bar that inverts the Laurent variable and bars each
standard-basis vector using a reduced expression. -/
def IsBarInvariant {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (c : M.Group →₀ LaurentPolynomial ℤ) : Prop :=
  c = c.sum (fun x p =>
    let word := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
    (LaurentPolynomial.invert p) • barOfWord M word)

open Classical in
/-- The canonical antispherical vector indexed by a dominant element, characterized by its
leading coefficient, lower Bruhat terms in `v ℤ[v]`, and bar invariance. -/
def IsCanonical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ LaurentPolynomial ℤ) : Prop :=
  c x = 1 ∧
    (∀ y : M.Group, (y ≠ x →
      if IsDominant M y ∧ bruhatLE M y x then
        ∃ p : Polynomial ℤ, c y = LaurentPolynomial.T 1 * Polynomial.toLaurent p
      else
        c y = 0)) ∧
    IsBarInvariant M c

theorem main :
    ∀ d : AffineType, ∃ M : CoxeterMatrix (Fin (d.rank + 1)),
      (∀ i j, M.M i j = d.exponent i j) ∧
      ∃ bound : ℕ, ∀ x y : M.Group,
        ((IsDominant M x ∧ IsDominant M y) →
          ∃ c : M.Group →₀ LaurentPolynomial ℤ,
            IsCanonical M x c ∧ (c y).degree ≤ ((bound : ℤ) : WithBot ℤ)) := by
  sorry

end OMA.S_mo_497012
