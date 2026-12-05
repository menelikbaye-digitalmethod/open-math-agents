import Mathlib

/-!
# Edge counts for the three-point ray arrangement

Source: https://oeis.org/A338124 (Lars Blomberg).
Drawing convention and illustrations: https://oeis.org/A338122.
Credit: @OrcaWhisper
-/

namespace OMA.S_oeis_a338124

abbrev Point := ℝ × ℝ
abbrev Ray (n : ℕ) := Fin 3 × Fin n

noncomputable def unitVector (angle : ℝ) : Point := (Real.cos angle, Real.sin angle)

noncomputable def startPoint (i : Fin 3) : Point :=
  unitVector (2 * Real.pi * ((i.val : ℝ) / 3))

/-- The first ray points radially outward. The other directions are equally spaced. -/
noncomputable def direction {n : ℕ} (r : Ray n) : Point :=
  unitVector (2 * Real.pi * ((r.1.val : ℝ) / 3 + (r.2.val : ℝ) / n))

noncomputable def pointAt {n : ℕ} (r : Ray n) (t : ℝ) : Point :=
  startPoint r.1 + t • direction r

def hitsOtherStart {n : ℕ} (r : Ray n) (t : ℝ) : Prop :=
  0 < t ∧ ∃ i : Fin 3, i ≠ r.1 ∧ pointAt r t = startPoint i

/-- The ray includes its first hit at another starting point. -/
def rayTrace {n : ℕ} (r : Ray n) : Set Point :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ pointAt r t = p ∧ ∀ u < t, ¬ hitsOtherStart r u}

def rayDrawing (n : ℕ) : Set Point := ⋃ r : Ray n, rayTrace r

def nonparallel {n : ℕ} (r s : Ray n) : Prop :=
  let u := direction r
  let v := direction s
  u.1 * v.2 ≠ u.2 * v.1

/-- Collinear overlaps add no vertices beyond their finite endpoints, which are starting points. -/
def vertices (n : ℕ) : Set Point :=
  {p | (∃ i : Fin 3, startPoint i = p) ∨
    ∃ r s : Ray n, nonparallel r s ∧ p ∈ rayTrace r ∧ p ∈ rayTrace s}

/-- Each escaping ray meets the enclosing polygon once. Consecutive hits give one side each. -/
noncomputable def boundaryEdgeCount (n : ℕ) : ℕ :=
  Nat.card {r : Ray n // ∀ t : ℝ, ¬ hitsOtherStart r t}

/-- Removing the vertices leaves one component per edge on the rays, including the pieces
that extend to the enclosing polygon. The first two terms count the rays without that polygon. -/
noncomputable def edgeCount (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents ↥(rayDrawing n \ vertices n)) +
    (if 3 ≤ n then boundaryEdgeCount n else 0)

structure QuadraticRow where
  modulus : ℕ
  residues : List ℕ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  denominator : ℤ

def quadraticRows : List QuadraticRow :=
  [⟨12, [1, 5], 6, 21, -3, 4⟩,
   ⟨12, [2, 10], 3, 3, 12, 2⟩,
   ⟨12, [3], 6, 9, 15, 4⟩,
   ⟨12, [6], 3, -6, 48, 2⟩,
   ⟨12, [7], 6, 21, 39, 4⟩,
   ⟨12, [9], 6, 9, 33, 4⟩,
   ⟨12, [11], 6, 21, -9, 4⟩,
   ⟨24, [4, 20], 3, -6, 48, 2⟩,
   ⟨24, [8, 16], 3, -6, 84, 2⟩,
   ⟨120, [0], 3, -33, -12, 2⟩,
   ⟨120, [12, 36, 84, 108], 3, -33, 240, 2⟩,
   ⟨120, [24, 48, 72, 96], 3, -33, 276, 2⟩,
   ⟨120, [60], 3, -33, -48, 2⟩]

def satisfiesQuadraticTable (n : ℕ) : Prop :=
  ∃ row ∈ quadraticRows, n % row.modulus ∈ row.residues ∧
    row.denominator * (edgeCount n : ℤ) =
      row.quadratic * (n : ℤ) ^ 2 + row.linear * (n : ℤ) + row.constant

/-- The conjectured recurrence and the quadratic table on the interval given in OEIS. -/
theorem main :
    (∀ n : ℕ, 78 < n →
      (edgeCount n : ℤ) = 4320 - (edgeCount (n - 4) : ℤ) + (edgeCount (n - 12) : ℤ) +
        (edgeCount (n - 16) : ℤ) + (edgeCount (n - 60) : ℤ) + (edgeCount (n - 64) : ℤ) -
        (edgeCount (n - 72) : ℤ) - (edgeCount (n - 76) : ℤ)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 → satisfiesQuadraticTable n) := by
  sorry

end OMA.S_oeis_a338124
