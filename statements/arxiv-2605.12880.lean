import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2605_12880

abbrev Cell := ℤ × ℤ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev PolynomialFamily (n : ℕ) := Perm n → Perm n → Polynomial ℤ

def content (p : Cell) : ℤ := p.2 - p.1

def InfiniteRibbon (box : ℤ → Cell) : Prop :=
  (∀ c, content (box c) = c) ∧
  (∀ c, box (c + 1) - box c = (-1, 0) ∨ box (c + 1) - box c = (0, 1)) ∧
  ∃ lo hi : ℤ, lo ≤ hi ∧
    ∃ leftStep rightStep : Cell,
      (∀ c, c < lo → box (c + 1) - box c = leftStep) ∧
      (∀ c, hi ≤ c → box (c + 1) - box c = rightStep)

def diagramCells (D : YoungDiagram) : Finset Cell :=
  D.cells.image fun p => ((p.1 : ℤ), (p.2 : ℤ))

def copyIndex (box : ℤ → Cell) (p : Cell) : ℤ :=
  p.1 - (box (content p)).1

def RibbonDecomposition {n : ℕ} (box : ℤ → Cell) (shape : Finset Cell)
    (copies lower upper : Fin n → ℤ) : Prop :=
  StrictMono copies ∧ Set.range copies = ((shape.image (copyIndex box)) : Set ℤ) ∧
    ∀ i, lower i < upper i ∧
      ((shape.filter fun p => copyIndex box p = copies i).image content) =
        Finset.Ico (lower i) (upper i)

noncomputable def skewSchur (shape : Finset Cell) (alphabetSize : ℕ) :
    MvPolynomial (Fin alphabetSize) ℤ := by
  classical
  exact ∑ T : (↥shape → Fin alphabetSize),
    if (∀ a b : ↥shape,
      (a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a ≤ T b) ∧
      (a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)) then
      ∏ a : ↥shape, MvPolynomial.X (T a)
    else 0

noncomputable def ribbonEntry (box : ℤ → Cell) (a b : ℤ) (alphabetSize : ℕ) :
    MvPolynomial (Fin alphabetSize) ℤ :=
  if b < a then 0 else skewSchur ((Finset.Ico a b).image box) alphabetSize

noncomputable def inversionCount {n : ℕ} (w : Perm n) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1).card

noncomputable def upperPrefixCount {n : ℕ} (w : Perm n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k ≤ i ∧ j ≤ w k).card

def BruhatLE {n : ℕ} (u v : Perm n) : Prop :=
  ∀ i j : Fin n, upperPrefixCount u i j ≤ upperPrefixCount v i j

def RPolynomials {n : ℕ} (R : PolynomialFamily n) : Prop :=
  (∀ u, R u u = 1) ∧ (∀ u v, ¬ BruhatLE u v → R u v = 0) ∧
    ∀ (u v : Perm n) (i j : Fin n), j.val = i.val + 1 →
      let s : Perm n := Equiv.swap i j
      inversionCount (v * s) < inversionCount v →
        R u v = if inversionCount (u * s) < inversionCount u then R (u * s) (v * s)
          else Polynomial.X * R (u * s) (v * s) + (Polynomial.X - 1) * R u (v * s)

noncomputable def reverseAt (d : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ (d - i)

def KLPolynomials {n : ℕ} (R K : PolynomialFamily n) : Prop := by
  classical
  exact (∀ u, K u u = 1) ∧ (∀ u v, ¬ BruhatLE u v → K u v = 0) ∧
    ∀ u v, BruhatLE u v → u ≠ v →
      let d := inversionCount v - inversionCount u
      2 * (K u v).natDegree < d ∧
        reverseAt d (K u v) =
          ∑ z : Perm n, R u z * K z v

noncomputable def immanant {n alphabetSize : ℕ} (K : PolynomialFamily n) (v : Perm n)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin alphabetSize) ℤ)) :
    MvPolynomial (Fin alphabetSize) ℤ :=
  ∑ w : Perm n,
    MvPolynomial.C ((-1 : ℤ) ^ (inversionCount w - inversionCount v) *
      (K (Fin.revPerm * w) (Fin.revPerm * v)).eval 1) * ∏ i : Fin n, A i (w i)

def SchurPositive (F : ∀ alphabetSize : ℕ, MvPolynomial (Fin alphabetSize) ℤ) : Prop :=
  ∃ coeff : YoungDiagram →₀ ℕ, ∀ alphabetSize,
    F alphabetSize = coeff.sum (fun D a =>
      MvPolynomial.C (a : ℤ) * skewSchur (diagramCells D) alphabetSize)

/-- Schur positivity of Kazhdan–Lusztig immanants of ribbon decomposition matrices. -/
theorem main :
    ∀ n : ℕ, ∃ R K : PolynomialFamily n, RPolynomials R ∧ KLPolynomials R K ∧
      ∀ (box : ℤ → Cell), InfiniteRibbon box →
        ∀ (outer inner : YoungDiagram), inner ≤ outer →
          ∀ copies lower upper : Fin n → ℤ,
            RibbonDecomposition box (diagramCells outer \ diagramCells inner) copies lower upper →
              ∀ v : Perm n, SchurPositive (fun alphabetSize =>
                immanant K v (fun i j => ribbonEntry box (lower j) (upper i) alphabetSize)) := by
  sorry

end OMA.S_arxiv_2605_12880
