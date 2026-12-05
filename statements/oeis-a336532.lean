import Mathlib

/-!
# The two colours of the toothpick automaton

Source: https://oeis.org/A336532
Growth rule: https://oeis.org/A139250
Credit: @romechenko

A cell is coloured at the first stage at which it is cut off from the
unbounded region. Conjecture 1 compares the two colour counts at powers
of two. For Conjecture 2, a region is a connected component of cells of
the same colour after removing the walls between cells of that colour,
as in the construction of Figure 2. Connectivity uses shared sides.
-/

namespace OMA.S_oeis_a336532

abbrev Point := ℤ × ℤ
abbrev Toothpick := Point × Bool

/-- A true orientation is vertical. -/
def axis (t : Toothpick) : Point :=
  if t.2 then (0, 1) else (1, 0)

def IsEndpoint (t : Toothpick) (p : Point) : Prop :=
  p = t.1 + axis t ∨ p = t.1 - axis t

def Touches (t : Toothpick) (p : Point) : Prop :=
  p = t.1 ∨ IsEndpoint t p

/-- Place a perpendicular toothpick at each exposed endpoint. -/
def grow (T : Set Toothpick) : Set Toothpick :=
  T ∪ {t | ∃ s ∈ T, IsEndpoint s t.1 ∧ t.2 = !s.2 ∧
    ∀ u ∈ T, Touches u t.1 → u = s}

def toothpicks : ℕ → Set Toothpick
  | 0 => ∅
  | 1 => {((0, 0), true)}
  | n + 2 => grow (toothpicks (n + 1))

/-- A unit lattice edge covered by a toothpick. -/
def IsWall (T : Set Toothpick) (p q : Point) : Prop :=
  ∃ t ∈ T, (p = t.1 ∧ IsEndpoint t q) ∨ (q = t.1 ∧ IsEndpoint t p)

/-- The cells are indexed by their lower-left lattice points. -/
def CanStepForward (T : Set Toothpick) (c d : Point) : Prop :=
  (d = c + (1, 0) ∧ ¬ IsWall T d (d + (0, 1))) ∨
  (d = c + (0, 1) ∧ ¬ IsWall T d (d + (1, 0)))

def cellGraph (T : Set Toothpick) : SimpleGraph Point where
  Adj c d := c ≠ d ∧ (CanStepForward T c d ∨ CanStepForward T d c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, or_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Enclosed (n : ℕ) (c : Point) : Prop :=
  {d | (cellGraph (toothpicks n)).Reachable c d}.Finite

/-- Parity 1 is colour 1, and parity 0 is colour 2. -/
def colouredCells (n parity : ℕ) : Set Point :=
  {c | ∃ j : ℕ, j < n ∧ ¬ Enclosed j c ∧ Enclosed (j + 1) c ∧
    (j + 1) % 2 = parity}

def colourGraph (n parity : ℕ) : SimpleGraph (colouredCells n parity) :=
  (cellGraph ∅).induce (colouredCells n parity)

theorem main :
    (∀ k : ℕ,
      (colouredCells (2 ^ k) 1).ncard = (colouredCells (2 ^ k) 0).ncard) ∧
    (∀ k : ℕ, 2 ≤ k →
      Nat.card (colourGraph (2 ^ k) 1).ConnectedComponent = 1 ∧
      Nat.card (colourGraph (2 ^ k) 0).ConnectedComponent = 2) := by
  sorry

end OMA.S_oeis_a336532
