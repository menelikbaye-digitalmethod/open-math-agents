import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_401206

abbrev Affine (K : Type) (n : ℕ) := Fin n → K
abbrev Proj (K : Type) [Field K] (n : ℕ) := Projectivization K (Affine K (n + 1))

variable {K : Type} [Field K]

def chartVector {n : ℕ} (x : Affine K n) : Affine K (n + 1) := Fin.cons 1 x

noncomputable def chart {n : ℕ} (x : Affine K n) : Proj K n :=
  Projectivization.mk K (chartVector x) (by
    intro h
    have h0 := congrFun h 0
    simp [chartVector] at h0)

def affineClosed {n : ℕ} (X : Set (Affine K n)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin n) K),
    X = {x | ∀ q ∈ I, MvPolynomial.eval x q = 0}

def affineZero {n : ℕ} (q : MvPolynomial (Fin n) K) : Set (Affine K n) :=
  {x | MvPolynomial.eval x q = 0}

def homogeneousZero {n : ℕ} (q : MvPolynomial (Fin (n + 1)) K) : Set (Proj K n) :=
  {z | ∀ p (hp : p ≠ 0), Projectivization.mk K p hp = z → MvPolynomial.eval p q = 0}

def projectiveClosed {n : ℕ} (Y : Set (Proj K n)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin (n + 1)) K),
    (∀ q ∈ I, ∃ d, q.IsHomogeneous d) ∧
    Y = {z | ∀ q ∈ I, z ∈ homogeneousZero q}

/-- A nonempty algebraic set is irreducible if each cover by two
hypersurfaces already has a single hypersurface that covers it. -/
def affineVariety {n : ℕ} (X : Set (Affine K n)) : Prop :=
  affineClosed X ∧ X.Nonempty ∧
    ∀ p q, X ⊆ affineZero p ∪ affineZero q → X ⊆ affineZero p ∨ X ⊆ affineZero q

def projectiveVariety {n : ℕ} (Y : Set (Proj K n)) : Prop :=
  projectiveClosed Y ∧ Y.Nonempty ∧
    ∀ (p q : MvPolynomial (Fin (n + 1)) K) (d e : ℕ),
      p.IsHomogeneous d → q.IsHomogeneous e →
      Y ⊆ homogeneousZero p ∪ homogeneousZero q →
        Y ⊆ homogeneousZero p ∨ Y ⊆ homogeneousZero q

def projectiveClosure {n : ℕ} (X : Set (Affine K n)) : Set (Proj K n) :=
  {z | ∀ (q : MvPolynomial (Fin (n + 1)) K) (d : ℕ), q.IsHomogeneous d →
    chart '' X ⊆ homogeneousZero q → z ∈ homogeneousZero q}

/-- A morphism to projective space on an affine algebraic set is locally
represented by polynomial coordinates that do not vanish simultaneously. -/
def affineRegularOn {n m : ℕ} (X : Set (Affine K n)) (f : Affine K n → Proj K m) : Prop :=
  ∀ x ∈ X, ∃ (q : MvPolynomial (Fin n) K)
    (P : Fin (m + 1) → MvPolynomial (Fin n) K),
    MvPolynomial.eval x q ≠ 0 ∧
    ∀ y ∈ X, MvPolynomial.eval y q ≠ 0 →
      ∃ h : (fun i => MvPolynomial.eval y (P i)) ≠ 0,
        Projectivization.mk K (fun i => MvPolynomial.eval y (P i)) h = f y

/-- On a projective domain the local coordinate polynomials are homogeneous
of the same degree, and principal neighbourhoods are homogeneous opens. -/
def projectiveRegularOn {n m : ℕ} (Z : Set (Proj K n)) (F : Proj K n → Proj K m) : Prop :=
  ∀ p (hp : p ≠ 0), Projectivization.mk K p hp ∈ Z →
    ∃ (q : MvPolynomial (Fin (n + 1)) K) (e d : ℕ)
      (P : Fin (m + 1) → MvPolynomial (Fin (n + 1)) K),
      q.IsHomogeneous e ∧ (∀ i, (P i).IsHomogeneous d) ∧ MvPolynomial.eval p q ≠ 0 ∧
      ∀ y (hy : y ≠ 0), Projectivization.mk K y hy ∈ Z → MvPolynomial.eval y q ≠ 0 →
        ∃ h : (fun i => MvPolynomial.eval y (P i)) ≠ 0,
          Projectivization.mk K (fun i => MvPolynomial.eval y (P i)) h =
            F (Projectivization.mk K y hy)

/-- MathOverflow 401206 over an algebraically closed field. Does every morphism
from an affine variety to a projective variety extend to the
projective closure of the given affine embedding? -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n m : ℕ)
      (X : Set (Affine K n)) (Y : Set (Proj K m)) (f : Affine K n → Proj K m),
      affineVariety X → projectiveVariety Y → Set.MapsTo f X Y → affineRegularOn X f →
      ∃ F : Proj K n → Proj K m, Set.MapsTo F (projectiveClosure X) Y ∧
        projectiveRegularOn (projectiveClosure X) F ∧ ∀ x ∈ X, F (chart x) = f x := by
  sorry

end OMA.S_mo_401206
