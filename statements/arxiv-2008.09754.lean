import Mathlib

/-!
# Local antimagic coloring of spiders

Source: https://arxiv.org/abs/2008.09754, Conjecture 5.1. The phrase
“almost all” in the abstract is made precise there by a list of thirteen
excluded spiders. Edge (i,j) is the (j+1)-st edge out from the center on leg i.
Its outward endpoint is a vertex, so these endpoints and the center enumerate
every vertex exactly once.
-/
namespace OMA.S_arxiv_2008_09754

abbrev Lab (d : ℕ) := Fin d × ℕ → ℕ

def edges {d : ℕ} (y : Fin d → ℕ) : Finset (Fin d × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.range (y i)).image fun j => (i,j)

def size {d : ℕ} (y : Fin d → ℕ) : ℕ := ∑ i, y i

def center {d : ℕ} (f : Lab d) : ℕ := ∑ i, f (i,0)

def endpoint {d : ℕ} (y : Fin d → ℕ) (f : Lab d) (e : Fin d × ℕ) : ℕ :=
  if e.2+1 < y e.1 then f e + f (e.1,e.2+1) else f e

def colors {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Finset ℕ :=
  insert (center f) ((edges y).image (endpoint y f))

def labeling {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Prop :=
  Set.BijOn f (edges y : Set (Fin d × ℕ)) (Finset.Icc 1 (size y) : Finset ℕ)

def admissible {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Prop :=
  labeling y f ∧ ∀ e ∈ edges y, endpoint y f e ≠
    (if e.2 = 0 then center f else endpoint y f (e.1,e.2-1))

def listed {d : ℕ} (y : Fin d → ℕ) : Prop :=
  (∀ i, y i = 2 ∨ y i = 3) ∧
    ((Finset.univ.filter fun i => y i = 2).card,
      (Finset.univ.filter fun i => y i = 3).card) ∈
    ({(4,0),(5,0),(6,0),(0,10),(1,8),(1,9),(2,7),(2,8),(3,5),(3,6),
      (4,4),(4,5),(5,3)} : Finset (ℕ × ℕ))

theorem main : ∀ (d : ℕ) (y : Fin d → ℕ), 3 ≤ d → (∀ i, 2 ≤ y i) →
    d*(d+1) ≤ 2*(2*size y-1) → ¬ listed y →
    (∃ f, admissible y f ∧ (colors y f).card = d+1) ∧
      ∀ f, admissible y f → d+1 ≤ (colors y f).card := by sorry

end OMA.S_arxiv_2008_09754
