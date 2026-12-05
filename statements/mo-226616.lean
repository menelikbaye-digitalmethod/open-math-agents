import Mathlib

/-!
# Finding regular-ring axes in a finite quaternion point cloud

Source: noncom, https://mathoverflow.net/questions/226616 (CC BY-SA 4.0).
Formalization: @thomasharvey94.

The input consists of distinct, signed unit quaternions as points in Euclidean
four-space. A ring is a two-point diameter, an equilateral triangle, or a square.
Its center lies on a common line through the origin and its offsets are
perpendicular to that line. Different rings may use different planes or share
a latitude. This interpretation of the source's axis question allows multiple
axes. Shared orientation after a further projection is an additional condition.

The test considers finitely many partitions. A nonzero block center supplies
the only possible line for that partition. With all centers zero, a nonzero
axis exists exactly when the sample matrix has rank less than four. A nonzero
cloud sum also identifies the line before any search, for every partition.
-/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace OMA.S_mo_226616
abbrev Point := EuclideanSpace ℝ (Fin 4)

def center (B : Finset Point) : Point := (B.card : ℝ)⁻¹ • ∑ x ∈ B, x

def regular (B : Finset Point) : Prop :=
  B.card = 2 ∨
    (B.card = 3 ∧ ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = dist p q) ∨
    (B.card = 4 ∧ ∃ p ∈ B, ∃ q ∈ B,
      let u := p - center B
      let v := q - center B
      ‖u‖ = ‖v‖ ∧ ⟪u,v⟫ = 0 ∧ B = {center B + u, center B - u, center B + v, center B - v})

def cover (X : Finset Point) (P : Finset (Finset Point)) : Prop :=
  P.biUnion id = X ∧ (P : Set (Finset Point)).PairwiseDisjoint id ∧ ∀ B ∈ P, regular B

def along (a c : Point) : Prop := ∃ t : ℝ, c = t • a

def fits (P : Finset (Finset Point)) (a : Point) : Prop :=
  ∀ B ∈ P, along a (center B) ∧ ∀ x ∈ B, ⟪a, x - center B⟫ = 0

/-- Fixed-direction test from dot products and exact coordinate comparisons. -/
def checks (P : Finset (Finset Point)) (a : Point) : Prop :=
  ∀ B ∈ P, center B = (⟪a, center B⟫ / ⟪a, a⟫) • a ∧ ∀ x ∈ B, ⟪a, x - center B⟫ = 0

def axis (X : Finset Point) (a : Point) : Prop :=
  a ≠ 0 ∧ ∃ P : Finset (Finset Point), cover X P ∧ fits P a

def finiteTest (X : Finset Point) : Prop := ∃ P ∈ X.powerset.powerset, cover X P ∧
  ((∃ B ∈ P, center B ≠ 0 ∧ checks P (center B)) ∨
   ((∀ B ∈ P, center B = 0) ∧ Submodule.span ℝ (X : Set Point) ≠ ⊤))

def mean {n : ℕ} (p : Fin n → Point) : Point := (n : ℝ)⁻¹ • ∑ i, p i




variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rdot (p q : V) : ℝ := inner ℝ p q
def proj (n p : V) : V := p - rdot p n • n
def sqdist (p q : V) : ℝ := rdot (p - q) (p - q)
def equilateral (p q r : V) : Prop := sqdist p q = sqdist q r ∧ sqdist q r = sqdist r p


theorem main :
    (∀ X : Finset Point, (∃ a, axis X a) ↔ finiteTest X) ∧
    (∀ (X : Finset Point) (a : Point), axis X a → along a (∑ x ∈ X, x)) ∧
    (∀ (X : Finset Point) (a b : Point), axis X a → axis X b → (∑ x ∈ X, x) ≠ 0 → along a b) ∧
    (∀ (n : ℕ), n ≠ 0 → ∀ (p q : Fin n → Point) (ε : ℝ), (∀ i, ‖p i-q i‖ ≤ ε) →
      ‖mean p - mean q‖ ≤ ε ∧
      ∀ (u : Point), ‖u‖ = 1 → ⟪u, mean p⟫ = 0 → |⟪u, mean q⟫| ≤ ε) ∧
(∀ (n p q r : Point), rdot n n = 1 → equilateral p q r →
      (equilateral (proj n p) (proj n q) (proj n r) ↔ rdot p n = rdot q n ∧ rdot q n = rdot r n)) ∧
    (∀ (n u v : Point), rdot n n = 1 → rdot u u = rdot v v → rdot u v = 0 →
      ((rdot (proj n u) (proj n u) = rdot (proj n v) (proj n v) ∧ rdot (proj n u) (proj n v) = 0) ↔
        rdot u n = 0 ∧ rdot v n = 0)) := by
  sorry

end OMA.S_mo_226616
