import Mathlib

/-!
# Elementary support of a skew Jack P-function at zero

Source: https://mathoverflow.net/questions/474725 (the edited question).

A partition is specified by its column heights; a row-length function indexes the
elementary basis element obtained by multiplying one elementary function per column.
Thus multiplying elementary basis elements adds their row-length functions.

At parameter zero the straight monic Jack basis specializes to these elementary
basis elements. Its skew coefficients are obtained by the ordinary skew-P branching
identity on two alphabets: the coefficient of the inner straight basis element in
the second alphabet gives the skew function on the first. Both specialized straight
bases are bases, so this coefficient extraction is regular at zero. We order the
alphabets as inner shape, then remaining weight. The elementary coproduct is
Δ(e_h) = ∑_{i=0}^h e_i ⊗ e_(h-i), where e_0 = 1.

For the branching convention see Macdonald, *Symmetric Functions and Hall Polynomials*,
Chapter VI, §§7,10. The Littlewood–Richardson rule identifies a positive coefficient
with the existence of a semistandard lattice-word tableau.
-/

namespace OMA.S_mo_474725

open Finset

/-- The row lengths obtained by horizontally adding a finite family of columns. -/
def heightSum {ι : Type*} [Fintype ι] (h : ι → ℕ) (r : ℕ) : ℕ :=
  ∑ j, if r < h j then 1 else 0

/-- An LR tableau encoded by the multiplicity of each label in each row. Each
row is filled in increasing order. The fourth condition makes columns strict
and the fifth is the lattice condition for rows read right to left. -/
def Certificate (outer inner weight : ℕ → ℕ) : Prop :=
  ∃ (R T : ℕ) (A : ℕ → ℕ → ℕ),
    (∀ r t, R ≤ r ∨ T ≤ t → A r t = 0) ∧
    (∀ r, inner r + ∑ t ∈ range T, A r t = outer r) ∧
    (∀ t, ∑ r ∈ range R, A r t = weight t) ∧
    (∀ r t, inner (r + 1) + ∑ s ∈ range (t + 1), A (r + 1) s
      ≤ inner r + ∑ s ∈ range t, A r s) ∧
    (∀ r t, ∑ i ∈ range (r + 1), A i (t + 1) ≤ ∑ i ∈ range r, A i t)

def column (h r : ℕ) : ℕ := if r < h then 1 else 0

/-- The two elementary-basis indices store row-length vectors of their partitions. -/
abbrev BasisAlgebra := AddMonoidAlgebra ℤ ((ℕ → ℕ) × (ℕ → ℕ))

/-- Coproduct of one elementary generator on two alphabets. -/
noncomputable def splitColumn (h : ℕ) : BasisAlgebra :=
  ∑ i : Fin (h+1), AddMonoidAlgebra.single (column i.val, column (h - i.val)) 1

/-- Coefficient of the elementary basis index ν in the skew Jack P of outer columns h and inner rows μ, at zero. -/
noncomputable def jackZeroCoeff {m : ℕ} (h : Fin m → ℕ) (μ ν : ℕ → ℕ) : ℤ :=
  (∏ j, splitColumn (h j)).coeff (μ,ν)

/-- Every elementary term occurring at zero has positive Littlewood–Richardson coefficient. -/
theorem main : ∀ (m : ℕ) (h : Fin m → ℕ) (μ ν : ℕ → ℕ),
    jackZeroCoeff h μ ν ≠ 0 → Certificate (heightSum h) μ ν := by
  sorry

end OMA.S_mo_474725
