import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.Order.Hom.PowersetCard

/-!
# Which polynomials in the minors of a matrix are invariant under conjugation?

Source: https://mathoverflow.net/questions/311151

The coordinates of an exterior power are indexed by increasing subsets of the standard
basis. The induced map in these coordinates is the compound matrix, whose entries are
the corresponding minors. The variable matrix on the exterior power is arbitrary.

In each degree bound the invariant polynomials are the nullspace of an explicit matrix.
Its columns are indexed by input monomials and its rows by the monomials occurring in the
displayed polynomial expressions. The entries come from determinant expansions of generic
matrices. The equation columns are fixed by the two dimensions and the degree bound.
The degree bound may be taken to be the total degree of the input polynomial.

The second assertion exhibits a quadratic invariant on the exterior square in
dimension five. It also distinguishes two compound matrices whose source matrices
both have determinant one. The last assertion uses the exterior pairing to give a
quadratic extension of the determinant in every dimension (2k), with the stated
failure of invariance under the full general linear group.
-/

namespace OMA.S_mo_311151

open MvPolynomial

abbrev WedgeIndex (n k : ℕ) : Type := Set.powersetCard (Fin n) k

noncomputable def compound {R : Type*} [CommRing R] {n k : ℕ}
    (g : Matrix (Fin n) (Fin n) R) : Matrix (WedgeIndex n k) (WedgeIndex n k) R :=
  fun i j => (g.submatrix (Set.powersetCard.ofFinEmbEquiv.symm i)
    (Set.powersetCard.ofFinEmbEquiv.symm j)).det

abbrev Entries (ι : Type*) := ι × ι

abbrev Variables (ι κ : Type*) := Sum (Entries ι) (Entries κ)

noncomputable def genericLeft (ι κ : Type*) :
    Matrix ι ι (MvPolynomial (Variables ι κ) ℝ) :=
  fun i j => X (.inl (i, j))

noncomputable def genericRight (ι κ : Type*) :
    Matrix κ κ (MvPolynomial (Variables ι κ) ℝ) :=
  fun i j => X (.inr (i, j))

noncomputable def equationColumn (n k d : ℕ) (e : Entries (WedgeIndex n k) →₀ ℕ) :
    MvPolynomial (Variables (Fin n) (WedgeIndex n k)) ℝ := by
  classical
  let G := genericLeft (Fin n) (WedgeIndex n k)
  let A := genericRight (Fin n) (WedgeIndex n k)
  let D := G.det ^ k
  let B : Matrix (WedgeIndex n k) (WedgeIndex n k) _ :=
    compound G * A * compound G.adjugate
  exact D ^ (d - e.sum (fun _ m => m)) * e.prod (fun ij m => B ij.1 ij.2 ^ m) -
    D ^ d * e.prod (fun ij m => A ij.1 ij.2 ^ m)

/-- The finite set of monomials of total degree at most (d). -/
noncomputable def boundedMonomials (ι : Type*) [Fintype ι] (d : ℕ) :
    Finset (ι →₀ ℕ) := by
  classical
  exact (Finset.univ.image (fun f : ι → Fin (d+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))).filter
      (fun e => e.sum (fun _ m => m) ≤ d)

noncomputable def equationRows (n k d : ℕ) :
    Finset (Variables (Fin n) (WedgeIndex n k) →₀ ℕ) := by
  classical
  exact (boundedMonomials (Entries (WedgeIndex n k)) d).biUnion
    (fun e => (equationColumn n k d e).support)

def Invariant {n k : ℕ} (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (a : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ),
    eval (fun ij => (compound (↑g) * a * compound (↑(g⁻¹)) :
      Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) ij.1 ij.2) p =
    eval (fun ij => a ij.1 ij.2) p

def FullyInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial (Entries ι) ℝ) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup ι ℝ) (a : Matrix ι ι ℝ),
    eval (fun ij => ((↑g : Matrix ι ι ℝ) * a * (↑(g⁻¹) : Matrix ι ι ℝ)) ij.1 ij.2) p =
    eval (fun ij => a ij.1 ij.2) p

noncomputable def evalCompound {n k : ℕ} (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  eval (fun ij => (compound g : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) ij.1 ij.2) p

theorem main :
    (∀ (n k d : ℕ), 1 < k → k < n →
      ∀ (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ), p.totalDegree ≤ d →
        (Invariant p ↔ ∀ r ∈ equationRows n k d,
          ∑ e ∈ p.support, p.coeff e * (equationColumn n k d e).coeff r = 0)) ∧
    (∃ p : MvPolynomial (Entries (WedgeIndex 5 2)) ℝ, p.totalDegree ≤ 2 ∧
      Invariant p ∧ ¬ FullyInvariant p ∧
      ∃ g h : Matrix (Fin 5) (Fin 5) ℝ, g.det = 1 ∧ h.det = 1 ∧
        evalCompound p g ≠ evalCompound p h) ∧
    (∀ k : ℕ, 1 < k →
      ∃ p : MvPolynomial (Entries (WedgeIndex (k+k) k)) ℝ, p.totalDegree ≤ 2 ∧
        Invariant p ∧ ¬ FullyInvariant p ∧
        ∀ g : Matrix (Fin (k+k)) (Fin (k+k)) ℝ, evalCompound p g = g.det) := by sorry

end OMA.S_mo_311151
