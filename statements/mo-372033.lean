import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Dimensions in a minimal injective coresolution of a lattice projective

Source: https://mathoverflow.net/questions/372033 (Mare, final displayed
question). This is the precise monotonicity question, not Frankl's conjecture.

Use covariant vector space representations of a finite lattice L, equivalently
right modules over its incidence algebra. The indecomposable injective at t
is one-dimensional on the lower ideal of t, with identity maps between its
nonzero fibers. Thus a multiplicity function m describes an injective and
its fiber at v has coordinates Idx m v. Restriction along v ≤ w forgets
coordinates. Every finite-dimensional injective is such a sum.

The projective at x is one-dimensional on the upper ideal of x. Its hull
is the constant representation I(top). A first differential has exactly the projective as its kernel and essential image in the next injective; these conditions are required explicitly.

Subsequent pairs of terms are allowed exactly when the sequence is exact
at the intervening term and the new image is essential in its codomain.
For a finite-length module essentiality is equivalent to containing the
socle; at v this consists of coordinates belonging to I(v) itself.
Every such finite prefix extends by taking successive injective hulls.
-/

namespace OMA.S_mo_372033

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [DecidableLE L]
  [DecidableEq L]

def topMult (t : L) : ℕ := if t = ⊤ then 1 else 0

def Idx (m : L → ℕ) (v : L) := (t : { t : L // v ≤ t }) × Fin (m t.1)

def restrictVec {K : Type} {m : L → ℕ} {v w : L} (h : v ≤ w)
    (z : Idx m v → K) : Idx m w → K :=
  fun j => z ⟨⟨j.1.1, h.trans j.1.2⟩, j.2⟩

structure Arrow (K : Type) [Field K] (m n : L → ℕ) where
  atV : ∀ v, (Idx m v → K) →ₗ[K] (Idx n v → K)
  commutes : ∀ {v w : L} (h : v ≤ w) (a : Idx m v → K),
    restrictVec h (atV v a) = atV w (restrictVec h a)

def hitsSocle {K : Type} [Field K] {m n : L → ℕ} (f : Arrow K m n) : Prop :=
  ∀ (v : L) (z : Idx n v → K), (∀ j, j.1.1 ≠ v → z j = 0) →
    ∃ y, f.atV v y = z

inductive Consecutive (K : Type) [Field K] (x : L) :
    {m n : L → ℕ} → Arrow K m n → Prop where
  | start {n : L → ℕ} (g : Arrow K topMult n)
      (kernel : ∀ (v : L) (a : Idx topMult v → K), g.atV v a = 0 ↔ x ≤ v ∨ a = 0)
      (minimal : hitsSocle g) : Consecutive K x g
  | next {m n p : L → ℕ} {f : Arrow K m n} (g : Arrow K n p)
      (prev : Consecutive K x f)
      (exactAt : ∀ (v : L) (b : Idx n v → K), g.atV v b = 0 ↔ ∃ a, f.atV v a = b)
      (minimal : hitsSocle g) : Consecutive K x g

def totalDim (m : L → ℕ) : ℕ :=
  ∑ t : L, m t * (Finset.univ.filter (fun v : L => v ≤ t)).card

theorem main : ∀ (K L : Type) [Field K] [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableLE L] [DecidableEq L] (x : L), x ≠ ⊥ →
    (∀ a b : L, a ⊔ b = x → a = x ∨ b = x) →
    ∀ {m n : L → ℕ} (f : Arrow K m n), Consecutive K x f → totalDim n ≤ totalDim m := by
  sorry

end OMA.S_mo_372033
