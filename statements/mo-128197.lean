import Mathlib

/-!
# Certified maximum displacement after random sequential adsorption of disks

Question by A.T., https://mathoverflow.net/questions/128197 (CC BY-SA 3.0).
Formalization: @thomasharvey94.

For an observed deposition in the unit square with hard walls and tangency
allowed, freeze all disks except a uniformly chosen one. Its displacement is
the supremum of the Euclidean distance from its initial center along feasible
paths. The final conjunct bounds the conditional mean for this random choice.

A finite box cover supplies a computable enclosure. Join intersecting closed
boxes. Guaranteed-free boxes have minimum squared distance to every locked
center at least (2r)^2. Possibly-free boxes instead pass the maximum-distance
test. Start in all admissible boxes containing the mobile center. Farthest
corners in the reachable box graphs bound travel from below and above. The
numerical gap remains informative when a tangency prevents mesh convergence.
An expectation over distinct depositions additionally requires the RSA ensemble.
-/
open Set Finset
noncomputable section
namespace OMA.S_mo_128197
abbrev Point := ℝ × ℝ

def sqDist (p q : Point) := (p.1-q.1)^2+(p.2-q.2)^2
def room (r : ℝ) : Set Point := Icc (r,r) (1-r,1-r)
def free (r : ℝ) (locked : Finset Point) : Set Point := {p | p ∈ room r ∧ ∀ z ∈ locked, (2*r)^2 ≤ sqDist p z}
def travel (r : ℝ) (locked : Finset Point) (p : Point) :=
  sSup ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p)

structure Box where
  lo : Point
  hi : Point
  ordered : lo ≤ hi

def Box.area (b : Box) : Set Point := Icc b.lo b.hi
def near (l u z : ℝ) := max 0 (max (l-z) (z-u))
def far (l u z : ℝ) := max |l-z| |u-z|
def nearSq (b : Box) (z : Point) := (near b.lo.1 b.hi.1 z.1)^2+(near b.lo.2 b.hi.2 z.2)^2
def farSq (b : Box) (z : Point) := (far b.lo.1 b.hi.1 z.1)^2+(far b.lo.2 b.hi.2 z.2)^2
def inside (r : ℝ) (locked : Finset Point) (b : Box) := ∀ z ∈ locked, (2*r)^2 ≤ nearSq b z
def possible (r : ℝ) (locked : Finset Point) (b : Box) := ∀ z ∈ locked, (2*r)^2 ≤ farSq b z

inductive Visits {n : ℕ} (boxes : Fin n → Box) (ok : Fin n → Prop) (p : Point) : Fin n → Prop where
  | start (i) : ok i → p ∈ (boxes i).area → Visits boxes ok p i
  | step {i j} : Visits boxes ok p i → ok j → ((boxes i).area ∩ (boxes j).area).Nonempty → Visits boxes ok p j

def region {n : ℕ} (boxes : Fin n → Box) (ok : Fin n → Prop) := ⋃ i ∈ {j | ok j}, (boxes i).area

def innerRegion {n : ℕ} (boxes : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point) :=
  insert p (region boxes (Visits boxes (fun i => inside r locked (boxes i)) p))
def outerRegion {n : ℕ} (boxes : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point) :=
  region boxes (Visits boxes (fun i => possible r locked (boxes i)) p)

def others {N : ℕ} (c : Fin N → Point) (i : Fin N) := (Finset.univ.erase i).image c
def meanTravel {N : ℕ} (r : ℝ) (c : Fin N → Point) := (N:ℝ)⁻¹ * ∑ i, travel r (others c i) (c i)

theorem main :
    (∀ {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point),
      p ∈ free r locked → (∀ i, (B i).area ⊆ room r) →
      (∀ q ∈ room r, ∃ i, q ∈ (B i).area) → ∀ l u : ℝ,
      (l ≤ 0 ∨ ∃ i, Visits B (fun j => inside r locked (B j)) p i ∧ l ≤ Real.sqrt (farSq (B i) p)) →
      (∀ i, Visits B (fun j => possible r locked (B j)) p i → Real.sqrt (farSq (B i) p) ≤ u) →
      l ≤ travel r locked p ∧ travel r locked p ≤ u) ∧
    (∀ {N : ℕ} (r : ℝ) (c : Fin N → Point) (lo hi : Fin N → ℝ),
      (∀ i, lo i ≤ travel r (others c i) (c i) ∧ travel r (others c i) (c i) ≤ hi i) →
      (N:ℝ)⁻¹ * ∑ i, lo i ≤ meanTravel r c ∧ meanTravel r c ≤ (N:ℝ)⁻¹ * ∑ i, hi i) := by
  sorry

end OMA.S_mo_128197
