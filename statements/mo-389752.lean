import Mathlib

/-!
# Winning openings in Hex
Source: https://mathoverflow.net/questions/389752
Red moves first and connects top to bottom. A uniform opening gives the
fraction of winning cells. The first question has a known negative answer
already on a 3 by 3 board; the second asks about the limit.
-/
namespace OMA.S_mo_389752

abbrev Cell (n : ℕ) := Fin n × Fin n

def adjacent {n : ℕ} (x y : Cell n) : Prop :=
  let dr := (y.1.val : ℤ) - x.1.val
  let dc := (y.2.val : ℤ) - x.2.val
  (dr = 0 ∧ dc.natAbs = 1) ∨ (dc = 0 ∧ dr.natAbs = 1) ∨ (dr = -dc ∧ dr.natAbs = 1)

def connected {n : ℕ} (red : Finset (Cell n)) : Prop :=
  ∃ x ∈ red, ∃ y ∈ red, x.1.val = 0 ∧ y.1.val+1 = n ∧
    Relation.ReflTransGen (fun a b => a ∈ red ∧ b ∈ red ∧ adjacent a b) x y

/-- Filling unused cells after a first connection preserves the winner. -/
def redWins {n : ℕ} : ℕ → Bool → Finset (Cell n) → Finset (Cell n) → Prop
  | 0, _, red, _ => connected red
  | k+1, true, red, free => ∃ x ∈ free, redWins k false (insert x red) (free.erase x)
  | k+1, false, red, free => ∀ x ∈ free, redWins k true red (free.erase x)

def winsOpening {n : ℕ} (x : Cell n) : Prop :=
  redWins (n*n-1) false {x} (Finset.univ.erase x)

def edgeCell {n : ℕ} (x : Cell n) : Prop :=
  x.1.val=0 ∨ x.2.val=0 ∨ x.1.val+1=n ∨ x.2.val+1=n

noncomputable def fraction (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun x : Cell n => winsOpening x)).card : ℝ) / (n*n : ℕ)

theorem main :
    (∃ (n : ℕ) (x : Cell n), 2<n ∧ edgeCell x ∧ winsOpening x) ∧
    (Filter.Tendsto fraction Filter.atTop (nhds 0) ∨
     Filter.Tendsto fraction Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_389752
