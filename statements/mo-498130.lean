import Mathlib

/-!
# Optimal margins for even-dimensional threshold functions

Source: https://mathoverflow.net/questions/498130
Credit: @marcusbuffett

The odd-dimensional case is given by Elser and Lal, arXiv:2602.17493,
Theorem III.4. Here we determine the sharp value and every optimizer in
the remaining even dimensions m ≥ 4. A subset specifies the coordinates
with sign +1. Inserting one coordinate flips precisely that input sign.
-/
namespace OMA.S_mo_498130

abbrev Coord (k : ℕ) := Fin (k+2) × Bool

def score {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I) : ℝ :=
  ∑ i, if i ∈ s then w i else -w i

noncomputable def margin {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Finset I => |score w s|)

def admissible {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = Fintype.card I ∧ 0 < margin w ∧
  ∀ i, ∃ s : Finset I, i ∉ s ∧ score w s < 0 ∧ 0 < score w (insert i s)

def profile {I : Type*} [DecidableEq I] (j : I) (r : ℝ) (i : I) : ℝ :=
  if i = j then 2*r else r

noncomputable def optimum (k : ℕ) : ℝ :=
  Real.sqrt ((Fintype.card (Coord k) : ℝ)/(Fintype.card (Coord k)+3))

theorem main : ∀ k : ℕ,
    (∀ j : Coord k, admissible (profile j (optimum k)) ∧ margin (profile j (optimum k)) = optimum k) ∧
    (∀ w : Coord k → ℝ, admissible w → margin w ≤ optimum k ∧
      (margin w = optimum k ↔ ∃ j, w = profile j (optimum k))) := by sorry

end OMA.S_mo_498130
