import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2
-- Credit: @bnb9001

/-! # Erdős 827, one dense radius per vertex: fan four-cycles, parallelograms and hyperbolas

Fix a vertex `a` and a radius `r`. The radius-`r` link at `a` joins `b` and `c` when the triangle
`abc` has circumradius `r`; by the fixed-chord bound it has maximum degree two. Call a four-set
`Q` a fan four-cycle at `a` when its points can be ordered `b₁ b₂ b₃ b₄` so that the four triangles
`a b₁ b₂`, `a b₂ b₃`, `a b₃ b₄`, `a b₄ b₁` have a common circumradius. Let `I` be the number of
pairs `(a, Q)` with `Q` a fan four-cycle at `a`, `P` the number of four-sets that are a fan
four-cycle at some vertex, and `M` the number of four-sets with at least four ordered pairs of
distinct faces of equal circumradius.

* H1 (the count). Redo the count of `n_five_le.R1.H3.R3` exactly: a pair of link edges at
  distance two has two middle edges only inside a four-cycle component, and the ordered equal-face
  pairs over a bad four-set number `2`, `4`, `6` or `12`. With at most one dense radius per vertex
  (`EX ≤ 37 * 864`) this gives `21 Def + 50 M + 34 d₃ + GN ≤ 8658`, where `GN` counts the good
  link edges outside four-cycle components. Edge counting gives `4 I ≥ 21978 - 2 Def - 16 d₃ - GN`.
  Hence a rainbow five-set exists, or `50 M ≤ 8658` and `4 I ≥ 13320 + 50 M`.
* H2 (parallelograms). If `b₁ b₂ b₃ b₄` is a fan four-cycle at `a` then `b₁ + b₃ = b₂ + b₄`
  (`b_i - a = u_{i-1} + u_i` with `|u_i| = r`). The point reflection in the centre of the
  parallelogram pairs up the faces of `Q` with equal circumradii, so `P ≤ M`.
* H3 (incidences). Every apex `a` of a fan four-cycle `Q` with centre `c`, sides `s = b₁ - b₄`,
  `t = b₂ - b₁` lies on `|s|² ⟨c - a, t⟩² - |t|² ⟨c - a, s⟩² = det(s,t)² (|t|² - |s|²) / 4`, a rectangular
  hyperbola centred at `c` or a line pair. Two such distinct conics share at most four points of a
  set with no three collinear. If some `Q` has at least 32 apexes, its hyperbola `H` contains all
  but five points; the four-sets with the same conic share the centre of `H`, so there are at most
  `C(18,2) = 153` of them, and every other four-set has at most `4 + 5 = 9` apexes. Hence
  `I ≤ 31 P` or `I ≤ 33 min(P,153) + 9 (P - min(P,153))`.

The three inequalities are incompatible (`main` is arithmetic): `124 P ≥ 13320 + 50 P` forces
`P ≥ 180 > 173`; `132 P ≥ 13320 + 50 P` forces `P ≥ 163 > 153`; and
`14688 + 36 P ≥ 13320 + 50 P` forces `P ≤ 97 < 153`. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The count: unless a rainbow five-set exists, `50 M ≤ 8658` and `4 I ≥ 13320 + 50 M`, where
`M` counts four-sets with at least four ordered pairs of distinct equal-radius faces and `I`
counts pairs `(a, Q)` with `Q` a fan four-cycle at `a`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ a ∈ X, ∀ r s : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card →
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card →
    r = s) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  (50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card ≤ 8658 ∧
   13320 + 50 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card ≤
    4 * ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card)

/-- Parallelograms: every four-set that is a fan four-cycle at some vertex has at least four
ordered pairs of distinct faces with equal circumradius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
  ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card

/-- Incidences: with `P` fan four-cycles and `I` pairs `(apex, fan four-cycle)`, either
`I ≤ 31 P` or `I ≤ 33 min(P,153) + 9 (P - min(P,153))`. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    31 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ∨
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    33 * min ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card 153 +
    9 * (((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card - 153)

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1.H2 := by
  intro count para inc X size gp _ uniq _ _ _
  rcases count X size gp uniq with h | ⟨hM, hI⟩
  · exact h
  · have hP := para X gp
    exfalso
    rcases inc X size gp with h | h <;> omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
