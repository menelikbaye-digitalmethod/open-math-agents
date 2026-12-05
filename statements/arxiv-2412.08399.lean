import Mathlib

/-!
# Limiting slopes of the P-positions in three-dimensional L¹-Nim

Source: https://arxiv.org/html/2412.08399v3, Conjecture 1

Theorem 1 identifies the P-positions through the mex algorithm in
Section 2. Each step uses the coordinates and differences from the
positions already listed, beginning at (0, 0, 0).
-/

namespace OMA.S_arxiv_2412_08399

abbrev Position := ℕ × ℕ × ℕ

def UsedCoordinate (v : ℕ → Position) (n x : ℕ) : Prop :=
  ∃ i ≤ n, x = (v i).1 ∨ x = (v i).2.1 ∨ x = (v i).2.2

def UsedDifference (v : ℕ → Position) (n d : ℕ) : Prop :=
  ∃ i ≤ n,
    d = (v i).2.1 - (v i).1 ∨
      d = (v i).2.2 - (v i).2.1 ∨
      d = (v i).2.2 - (v i).1

def AvailableAfter (v : ℕ → Position) (n x y : ℕ) : Prop :=
  x < y ∧ ¬ UsedCoordinate v n y ∧ ¬ UsedDifference v n (y - x)

def IsMexEnumeration (v : ℕ → Position) : Prop :=
  v 0 = (0, 0, 0) ∧
    ∀ n : ℕ,
      let (x, y, z) := v (n + 1)
      IsLeast {m | ¬ UsedCoordinate v n m} x ∧
        IsLeast {m | AvailableAfter v n x m} y ∧
        IsLeast {m | AvailableAfter v n y m} z

theorem main :
    ∃ v : ℕ → Position, IsMexEnumeration v ∧
      ∃ a b c : ℝ,
        Filter.Tendsto (fun n : ℕ =>
          ((v n).1 / (n : ℝ), (v n).2.1 / (n : ℝ), (v n).2.2 / (n : ℝ)))
          Filter.atTop (nhds (a, b, c)) := by
  sorry

end OMA.S_arxiv_2412_08399
