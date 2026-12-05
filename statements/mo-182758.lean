import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Containing an interval family of ellipsoids in an ordinary ellipsoid
Source: https://mathoverflow.net/questions/182758 (CC BY-SA).
Credit: @davidNbreslauer

The center and symmetric shape entries range over closed intervals specified by midpoint and
nonnegative radius. Only positive definite shapes in the interval box are admissible. The
input includes at least one admissible shape. Symmetric inputs describe any nonempty family:
intersect the (i,j) and (j,i) intervals before taking their common midpoint and radius.

The quadratic definition uses the inverse shape matrix. The volume is the unit ball volume times
the square root of the shape determinant, so minimizing volume is equivalent to minimizing that
determinant. The result identifies the center, characterizes every optimum by directional tests,
reduces the tests to finitely many ordinary ellipsoids when the signed extreme shapes are positive
definite, and gives a direct inexpensive enclosure even if that extra hypothesis fails.
-/
noncomputable section
namespace OMA.S_mo_182758
open Matrix
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def qform {n : ℕ} (P : Mat n) (u : Vec n) : ℝ :=
  dotProduct u (P.mulVec u)

def ell {n : ℕ} (c : Vec n) (P : Mat n) : Set (Vec n) :=
  {x | qform P⁻¹ (x - c) ≤ 1}

def supportEll {n : ℕ} (c : Vec n) (P : Mat n) (u : Vec n) : ℝ :=
  dotProduct u c + Real.sqrt (qform P u)

def centerBox {n : ℕ} (o r : Vec n) : Set (Vec n) := {c | ∀ i, |c i - o i| ≤ r i}

def shapeBox {n : ℕ} (M R : Mat n) : Set (Mat n) :=
  {P | P.PosDef ∧ ∀ i j, |P i j - M i j| ≤ R i j}

def fuzzy {n : ℕ} (o r : Vec n) (M R : Mat n) : Set (Vec n) :=
  {x | ∃ c ∈ centerBox o r, ∃ P ∈ shapeBox M R, x ∈ ell c P}

def signedCenter {n : ℕ} (o r : Vec n) (s : Fin n → Bool) : Vec n :=
  fun i => o i + if s i then r i else -r i

def signedShape {n : ℕ} (M R : Mat n) (s : Fin n → Bool) : Mat n :=
  fun i j => M i j + if s i = s j then R i j else -R i j

end OMA.S_mo_182758

noncomputable section
namespace OMA.S_mo_182758
open Matrix

/-- The absolute row sums of the shape uncertainty, placed on the diagonal. -/
def row_envelope {n : ℕ} (M R : Mat n) : Mat n :=
  M + diagonal (fun i => ∑ j, R i j)

/-- Explicit quadratic enclosure using only the input midpoints and radii. -/
def cheapShape {n : ℕ} (M R : Mat n) (r : Vec n) (β : ℝ) : Mat n :=
  (1+β) • row_envelope M R + ((1+β⁻¹)*(n:ℝ)) • diagonal (fun i => r i^2)


/-- Supporting displacement of the interval of centers, measured from its midpoint. -/
def boxRadius {n : ℕ} (r u : Vec n) : ℝ := ∑ i, r i * |u i|

def encloses {n : ℕ} (o r : Vec n) (M R : Mat n) (c : Vec n) (Q : Mat n) : Prop :=
  fuzzy o r M R ⊆ ell c Q

def optimal {n : ℕ} (o r : Vec n) (M R : Mat n) (c : Vec n) (Q : Mat n) : Prop :=
  Q.PosDef ∧ encloses o r M R c Q ∧
    ∀ (b : Vec n) (L : Mat n), L.PosDef → encloses o r M R b L → Q.det ≤ L.det


/-- A centered candidate shape contains every possible point precisely under these
directional inequalities. Each possible shape is tested only on quadratic forms. -/
def directional {n : ℕ} (r : Vec n) (M R Q : Mat n) : Prop :=
  ∀ (u : Vec n) (P : Mat n), P ∈ shapeBox M R →
    boxRadius r u + Real.sqrt (qform P u) ≤ Real.sqrt (qform Q u)


end OMA.S_mo_182758

noncomputable section
namespace OMA.S_mo_182758
open Matrix

theorem main : ∀ {n : ℕ} (o r : Vec n) (M R : Mat n)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j) (hM : M.IsHermitian)
    (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty),
    (∃ Q : Mat n, optimal o r M R o Q) ∧
    (∀ (c : Vec n) (Q : Mat n), optimal o r M R c Q ↔
      c = o ∧ Q.PosDef ∧ directional r M R Q ∧
      ∀ A : Mat n, A.PosDef → directional r M R A → Q.det ≤ A.det) ∧
    ((∀ s : Fin n → Bool, (signedShape M R s).PosDef) →
      ∀ (c : Vec n) (Q : Mat n), Q.PosDef → (encloses o r M R c Q ↔
        ∀ s : Fin n → Bool, ell (signedCenter o r s) (signedShape M R s) ⊆ ell c Q)) ∧
    (∀ β : ℝ, 0 < β →
      (cheapShape M R r β).PosDef ∧ encloses o r M R o (cheapShape M R r β)) := by
  sorry

end OMA.S_mo_182758
