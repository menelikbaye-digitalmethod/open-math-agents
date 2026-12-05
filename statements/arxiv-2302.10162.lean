import Mathlib

/-!
# Completeness in the three exceptional extension degrees

Korchmáros, Nagy, and Szőnyi, "Algebraic approach to the completeness
problem for (k,n)-arcs in planes over finite fields",
https://arxiv.org/abs/2302.10162.

These are the completeness conclusions left open in the introduction:
the Hermitian curve for r = 3, and the rational BKS curve for r = 3 and 4.
In odd degree the proposed extension leaves precisely the exterior points
of the base plane uncovered and completes the arc by adjoining them.
-/

namespace OMA.S_arxiv_2302_10162

/-- Points with respective homogeneous coordinates (x,y,1), (1,m,0), (0,1,0). -/
inductive Point (K : Type) where
  | affine (x y : K)
  | infinity (m : K)
  | vertical
  deriving DecidableEq

/-- The lines y = mx + b, x = a, and the line at infinity. -/
inductive Line (K : Type) where
  | slope (m b : K)
  | vertical (a : K)
  | infinity

def incident {K : Type} [Field K] : Line K → Point K → Prop
  | .slope m b, .affine x y => y = m*x+b
  | .slope m _, .infinity n => n = m
  | .vertical a, .affine x _ => x = a
  | .vertical _, .vertical => True
  | .infinity, .infinity _ => True
  | .infinity, .vertical => True
  | _, _ => False

def intersection {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (S : Point K → Bool) : Line K → ℕ
  | .slope m b =>
    (Finset.univ.filter fun x => S (.affine x (m*x+b))).card + (S (.infinity m)).toNat
  | .vertical a =>
    (Finset.univ.filter fun y => S (.affine a y)).card + (S .vertical).toNat
  | .infinity =>
    (Finset.univ.filter fun m => S (.infinity m)).card + (S .vertical).toNat

def hermitian {K : Type} [Field K] [DecidableEq K] (q : ℕ) : Point K → Bool
  | .affine x y => decide (x^(q+1) + y^q + y = 0)
  | .infinity _ => false
  | .vertical => true

def bks {K : Type} [Field K] [DecidableEq K] (q : ℕ) : Point K → Bool
  | .affine x y => decide (y^(q+1) - (x^q + x) + (y^2 - 2*x)^((q+1)/2) = 0)
  | .infinity m => decide (m^(q+1) + (m^2)^((q+1)/2) = 0)
  | .vertical => decide (1 + 1 = (0 : K))

def inBase {K : Type} [Field K] [DecidableEq K] (q : ℕ) : Point K → Bool
  | .affine x y => decide (x^q = x ∧ y^q = y)
  | .infinity m => decide (m^q = m)
  | .vertical => true

def Covered {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (S : Point K → Bool) (d : ℕ) (P : Point K) : Prop :=
  ∃ l, incident l P ∧ intersection S l = d

def CompleteArc {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (S : Point K → Bool) (d : ℕ) : Prop :=
  (∀ l, intersection S l ≤ d) ∧ (∃ l, intersection S l = d) ∧
    ∀ P, S P = false → Covered S d P

theorem main :
    (∀ (q : ℕ), IsPrimePow q → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = q^6 → CompleteArc (hermitian (K := K) q) (q+1)) ∧
    (∀ (q : ℕ), IsPrimePow q → Odd q →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = q^3 →
      (∀ (P : Point K), bks q P = false → (¬ Covered (bks q) (q+1) P ↔ inBase q P = true)) ∧
      CompleteArc (fun P : Point K => bks q P || inBase q P) (q+1)) ∧
    (∀ (q : ℕ), IsPrimePow q → Odd q →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = q^4 →
      CompleteArc (bks (K := K) q) (q+1)) := by sorry

end OMA.S_arxiv_2302_10162
