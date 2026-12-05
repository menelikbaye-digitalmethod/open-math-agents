import Mathlib

/-!
# Nontrivial complex supersolvable line arrangements have a double point

Source: https://arxiv.org/abs/1907.07712 (Krishna Hanumanthu and Brian Harbourne, Real and complex
supersolvable line arrangements in the projective plane, 2019)
Credit: @K0-3A

The abstract states: "This provides at least a little evidence for our conjecture that every
nontrivial complex supersolvable line arrangement has at least one point of multiplicity 2"
(Conjecture 11 of the introduction: at least one crossing point of multiplicity 2). It is a step
toward the stronger conjecture of Anzis and Tohăneanu (`t₂ ≥ s/2`), which is not stated here.

Status: known. T. Abe, Double points of free projective line arrangements (arXiv:1911.10754, 2019)
proves the Anzis–Tohăneanu conjecture over any field of characteristic zero, which implies `main`.
This file states the paper's conjecture exactly; it is a known result, formalized for a proof.

Definitions, verbatim from Section 1 of the paper:
* "A line arrangement is simply a finite set of s>1 distinct lines" (here in `ℙ²(ℂ)`).
* "We refer to the number of lines of an arrangement containing a point as the multiplicity of the
  point." A crossing point is "a point where two (or more) of the lines meet".
* "A modular point for L is a crossing point p ... with the additional property that whenever q is
  any other crossing point, then the line through p and q is L_i for some i." "We say L is
  supersolvable if it has a modular point."
* A pencil: the `s` lines are concurrent. A near pencil: exactly `s - 1` of the lines are
  concurrent. Nontrivial: "not a pencil or near pencil".

Conventions.
* Points of `ℙ²(ℂ)` are `Projectivization ℂ (Fin 3 → ℂ)`. A line is the zero set of a nonzero
  linear form, given up to a scalar, so lines are also elements of `Projectivization ℂ (Fin 3 → ℂ)`
  (the dual plane), and `p` lies on
  `ℓ` when `∑ i, ℓ i * p i = 0` for representatives (independent of the representatives chosen).
  A `Finset` of lines is a finite set of distinct lines.
* Two distinct points lie on exactly one line, so "the line through `p` and `q` is one of the `L_i`"
  is "some line of the arrangement contains both `p` and `q`".
* "Exactly `s - 1` of the lines are concurrent" is "some point has multiplicity `s - 1`".
* Sanity check (Python, complex floats): on the braid arrangement `xyz(x-y)(y-z)(x-z)` these
  definitions give 4 modular points, nontrivial, with 3 double points; on the Fermat arrangement
  `(x³-y³)(y³-z³)(z³-x³)` (all 12 crossing points triple) they give no modular point, as the paper's
  theorem on arrangements with only triple and quadruple points requires; on the full monomial
  arrangement (Fermat plus `xyz`) they give 3 modular points of multiplicity 5 and 9 double points;
  three concurrent lines plus one more line is a near pencil.
-/

namespace OMA.S_arxiv_1907_07712

open Classical

/-- The complex projective plane (and its dual, the plane of lines). -/
abbrev P2 : Type := Projectivization ℂ (Fin 3 → ℂ)

/-- The point `p` lies on the line `ℓ`. -/
def OnLine (ℓ p : P2) : Prop :=
  ∑ i, ℓ.rep i * p.rep i = 0

/-- The multiplicity of the point `p` in the arrangement `A`: the number of its lines through `p`. -/
noncomputable def mult (A : Finset P2) (p : P2) : ℕ :=
  (A.filter fun ℓ => OnLine ℓ p).card

/-- A crossing point of `A`: a point where two or more of its lines meet. -/
def IsCrossing (A : Finset P2) (p : P2) : Prop :=
  2 ≤ mult A p

/-- A modular point of `A`: a crossing point `p` such that for every other crossing point `q`, the
line through `p` and `q` is a line of `A`. -/
def IsModular (A : Finset P2) (p : P2) : Prop :=
  IsCrossing A p ∧ ∀ q, IsCrossing A q → q ≠ p → ∃ ℓ ∈ A, OnLine ℓ p ∧ OnLine ℓ q

/-- `A` is supersolvable: it has a modular point. -/
def IsSupersolvable (A : Finset P2) : Prop :=
  ∃ p, IsModular A p

/-- `A` is a pencil: all its lines are concurrent. -/
def IsPencil (A : Finset P2) : Prop :=
  ∃ p, ∀ ℓ ∈ A, OnLine ℓ p

/-- `A` is a near pencil: exactly `s - 1` of its `s` lines are concurrent. -/
def IsNearPencil (A : Finset P2) : Prop :=
  ∃ p, mult A p = A.card - 1

/-- Conjecture 11 of Hanumanthu–Harbourne: every nontrivial complex supersolvable line
arrangement has a crossing point of multiplicity 2. -/
theorem main :
    ∀ A : Finset P2, 1 < A.card → ¬ IsPencil A → ¬ IsNearPencil A → IsSupersolvable A →
      ∃ p, mult A p = 2 := by
  sorry

end OMA.S_arxiv_1907_07712
