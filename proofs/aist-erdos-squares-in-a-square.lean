import OMAStatements.S_aist_erdos_squares_in_a_square
import Mathlib

/-!
# Erdős Problem 106 (squares in a square): `f (k ^ 2 + 1) = k` fails at `k = 4`

This file is a machine check of a counterexample that is already in the literature. It is a
formalization of a known result; the mathematics is not ours.

## Source of the mathematics

The packing was found by Claude Opus 5, prompted by Conner Silverstein, and made public on
29 July 2026: https://github.com/Sprite143/erdos-106-counterexample . Stijn Cambie reported an
independent check (Sage) on the forum of erdosproblems.com on 11 August 2026, and the page
https://www.erdosproblems.com/106 (edited 28 August 2026) records it as a negative answer to the
question. The header of the statement file still calls the general question open; according to
the source page it has been answered in the negative since then. `f 2 = 1` and `f 5 = 2` remain
theorems, and `f 10 = 3` is, according to that page, not known.

## The packing

Seventeen squares, sixteen with sides parallel to the axes and one tilted by the angle `t` with
`cos t = 255/257` and `sin t = 32/257` (`255 ^ 2 + 32 ^ 2 = 257 ^ 2`). Put

  `a = 96363407/219038480`,  `u = 211886647/1095192400`,  `b = a - u`,  `s = u / (cos t + sin t)`.

  squares 0-3    side `1/4`          left column, `0 ≤ x ≤ 1/4`
  squares 4-6    side `a - 1/4`      second column, `1/4 ≤ x ≤ a`, stacked from `y = 0`
  squares 7-10   side `(1 - a)/2`    the block `a ≤ x ≤ 1`, `0 ≤ y ≤ 1 - a`
  square 11      side `3/4 - 2 * b`  top left, `1/4 ≤ x ≤ 1 - 2 * b`, `1/4 + 2 * b ≤ y ≤ 1`
  squares 12-13  side `b`            top right, `1 - b ≤ y ≤ 1`
  squares 14-15  side `u`            middle band, `1 - 2 * u ≤ x ≤ 1`, `1 - a ≤ y ≤ 1 - b`
  square 16      side `s`, tilted    inscribed in `1 - 3 * u ≤ x ≤ 1 - 2 * u`, `1 - a ≤ y ≤ 1 - b`

The total side length is `3 + a + 2 * u + s = 2190452873/547596200 = 4.000124...`, more than `4`.
The corner of square 6 and the corner of square 11 both lie in the box of the tilted square; the
tilt is what lets square 16 pass between them.

## The proof

Every square is given by the image of `(0, 0)` (the pair `(X i, Y i)`), its side `Sd i` and its
angle `Th i`, as in the statement file. For a point of an open square, its two coordinates in the
frame of that square lie strictly between `0` and the side (`frame_bounds`). For two different
squares this gives eight strict linear inequalities in the two coordinates of a common point; in
each of the 136 cases they are contradictory, and `linarith` finds the contradiction (a separating
line parallel to an axis, except for the pairs 6, 16 and 11, 16, where it is parallel to a side of
the tilted square). Containment in the unit square is checked square by square.

The function `f` of the statement is a supremum of real numbers, which in Lean is only meaningful
for a set that is bounded above. So we also prove that the set of achievable totals is bounded:
in any packing every side is at most `2`, because the images of `(0, 0)` and `(1, 0)` lie in the
unit square (`bddAbove_totals`). The default value of the supremum of an unbounded set is not used.
-/

namespace OMA.Erdos106

open OMA.S_aist_erdos_squares_in_a_square

/-- The two coordinates of a point of the open square, taken in the frame of the square, lie
strictly between `0` and the side. Here `C` and `S` are the cosine and the sine of the angle. -/
theorem frame_bounds {c : ℝ × ℝ} {s θ C S : ℝ} (hs : 0 < s)
    (hC : Real.cos θ = C) (hS : Real.sin θ = S)
    {p : ℝ × ℝ} (hp : p ∈ squareInterior c s θ) :
    0 < (p.1 - c.1) * C + (p.2 - c.2) * S ∧ (p.1 - c.1) * C + (p.2 - c.2) * S < s ∧
    0 < (p.2 - c.2) * C - (p.1 - c.1) * S ∧ (p.2 - c.2) * C - (p.1 - c.1) * S < s := by
  obtain ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩ := hp
  have h1 : C ^ 2 + S ^ 2 = 1 := by rw [← hC, ← hS]; exact Real.cos_sq_add_sin_sq θ
  have e1 : ((sqPoint c s θ u v).1 - c.1) * C + ((sqPoint c s θ u v).2 - c.2) * S = s * u := by
    simp only [sqPoint, hC, hS]
    have : (c.1 + s * (u * C - v * S) - c.1) * C + (c.2 + s * (u * S + v * C) - c.2) * S
        = s * u * (C ^ 2 + S ^ 2) := by ring
    rw [this, h1, mul_one]
  have e2 : ((sqPoint c s θ u v).2 - c.2) * C - ((sqPoint c s θ u v).1 - c.1) * S = s * v := by
    simp only [sqPoint, hC, hS]
    have : (c.2 + s * (u * S + v * C) - c.2) * C - (c.1 + s * (u * C - v * S) - c.1) * S
        = s * v * (C ^ 2 + S ^ 2) := by ring
    rw [this, h1, mul_one]
  rw [e1, e2]
  refine ⟨mul_pos hs hu0, ?_, mul_pos hs hv0, ?_⟩
  · nlinarith
  · nlinarith

/-- The tilt angle is `arcsin (32/257)`; its cosine is `255/257`. -/
theorem cos_tilt : Real.cos (Real.arcsin (32 / 257)) = 255 / 257 := by
  rw [Real.cos_arcsin]
  have : (1 : ℝ) - (32 / 257) ^ 2 = (255 / 257) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

/-- The sine of the tilt angle is `32/257`. -/
theorem sin_tilt : Real.sin (Real.arcsin (32 / 257)) = 32 / 257 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

/-- First coordinate of the image of `(0, 0)` under the parametrisation of square `i`. -/
noncomputable def X : Fin 17 → ℝ := ![0, 0, 0, 0, 1/4, 1/4, 1/4, 96363407/219038480,
  96363407/219038480, 315401887/438076960, 315401887/438076960, 1/4, 69416453/136899050,
  206315503/273798100, 335709553/547596200, 883305753/1095192400, 483157451/1095192400]

/-- Second coordinate of the image of `(0, 0)` under the parametrisation of square `i`. -/
noncomputable def Y : Fin 17 → ℝ := ![0, 1/4, 1/2, 3/4, 0, 41603787/219038480,
  41603787/109519240, 0, 122675073/438076960, 0, 122675073/438076960, 203414719/273798100,
  206315503/273798100, 206315503/273798100, 122675073/219038480, 122675073/219038480,
  122675073/219038480]

/-- The side of square `i`. -/
noncomputable def Sd : Fin 17 → ℝ := ![1/4, 1/4, 1/4, 1/4, 41603787/219038480,
  41603787/219038480, 41603787/219038480, 122675073/438076960, 122675073/438076960,
  122675073/438076960, 122675073/438076960, 70383381/273798100, 67482597/273798100,
  67482597/273798100, 211886647/1095192400, 211886647/1095192400, 189738217/1095192400]

/-- The cosine of the angle of square `i`. -/
noncomputable def Cs : Fin 17 → ℝ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 255/257]

/-- The sine of the angle of square `i`. -/
noncomputable def Sn : Fin 17 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32/257]

/-- The angle of square `i`: only the last square is tilted. -/
noncomputable def Th : Fin 17 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Real.arcsin (32/257)]

theorem cos_Th : ∀ i, Real.cos (Th i) = Cs i := by
  intro i; fin_cases i <;> simp [Th, Cs, cos_tilt]

theorem sin_Th : ∀ i, Real.sin (Th i) = Sn i := by
  intro i; fin_cases i <;> simp [Th, Sn, sin_tilt]

theorem Sd_pos : ∀ i, 0 < Sd i := by
  intro i; fin_cases i <;> simp [Sd]

/-- The total side length of the seventeen squares. -/
theorem total : ∑ i, Sd i = 2190452873 / 547596200 := by
  simp [Fin.sum_univ_succ, Sd]
  norm_num

set_option maxHeartbeats 4000000 in
/-- Two different squares of the family have disjoint interiors; here for `i < j`. -/
theorem disjoint_of_lt : ∀ i j : Fin 17, i < j →
    Disjoint (squareInterior (X i, Y i) (Sd i) (Th i))
      (squareInterior (X j, Y j) (Sd j) (Th j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨a1, a2, a3, a4⟩ := frame_bounds (Sd_pos i) (cos_Th i) (sin_Th i) hpi
  obtain ⟨b1, b2, b3, b4⟩ := frame_bounds (Sd_pos j) (cos_Th j) (sin_Th j) hpj
  simp only [] at a1 a2 a3 a4 b1 b2 b3 b4
  clear hpi hpj
  revert a1 a2 a3 a4 b1 b2 b3 b4
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [X, Y, Sd, Cs, Sn]; intros; linarith)

theorem disjoint_of_ne : ∀ i j : Fin 17, i ≠ j →
    Disjoint (squareInterior (X i, Y i) (Sd i) (Th i))
      (squareInterior (X j, Y j) (Sd j) (Th j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_of_lt i j h
  · exact (disjoint_of_lt j i h).symm

/-- Every square of the family lies in the unit square. -/
theorem contained : ∀ i : Fin 17, square (X i, Y i) (Sd i) (Th i) ⊆ unitSquare := by
  intro i p hp
  obtain ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩ := hp
  change (sqPoint (X i, Y i) (Sd i) (Th i) u v).1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (sqPoint (X i, Y i) (Sd i) (Th i) u v).2 ∈ Set.Icc (0 : ℝ) 1
  simp only [Set.mem_Icc, sqPoint, cos_Th i, sin_Th i]
  revert hu0 hu1 hv0 hv1
  fin_cases i <;> simp [X, Y, Sd, Cs, Sn] <;> intros <;>
    (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith)

/-- The seventeen squares form a packing in the sense of the statement. -/
theorem packing : IsPacking 17 (fun i => (X i, Y i)) Sd Th :=
  ⟨fun i => (Sd_pos i).le, contained, disjoint_of_ne⟩

/-- In any packing every side is at most `2` (in fact at most `√2`): the images of `(0, 0)` and
`(1, 0)` both lie in the unit square. -/
theorem side_le_two {n : ℕ} {c : Fin n → ℝ × ℝ} {s θ : Fin n → ℝ} (h : IsPacking n c s θ)
    (i : Fin n) : s i ≤ 2 := by
  obtain ⟨h0, hsub, -⟩ := h
  have p00 : sqPoint (c i) (s i) (θ i) 0 0 ∈ unitSquare :=
    hsub i ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have p10 : sqPoint (c i) (s i) (θ i) 1 0 ∈ unitSquare :=
    hsub i ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := p00
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := p10
  simp only [sqPoint] at a1 a2 a3 a4 b1 b2 b3 b4
  have hc := Real.cos_sq_add_sin_sq (θ i)
  have h1 : s i * Real.cos (θ i) ≤ 1 := by nlinarith
  have h2 : -1 ≤ s i * Real.cos (θ i) := by nlinarith
  have h3 : s i * Real.sin (θ i) ≤ 1 := by nlinarith
  have h4 : -1 ≤ s i * Real.sin (θ i) := by nlinarith
  have h5 : (s i) ^ 2 ≤ 2 := by
    have e : (s i) ^ 2 = (s i * Real.cos (θ i)) ^ 2 + (s i * Real.sin (θ i)) ^ 2 := by
      have : (s i * Real.cos (θ i)) ^ 2 + (s i * Real.sin (θ i)) ^ 2
          = (s i) ^ 2 * (Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) := by ring
      rw [this, hc, mul_one]
    nlinarith
  nlinarith [h0 i]

/-- The set of achievable totals is bounded above, so `f n` is a genuine supremum. -/
theorem bddAbove_totals (n : ℕ) : BddAbove {t : ℝ | ∃ (c : Fin n → ℝ × ℝ) (s θ : Fin n → ℝ),
    IsPacking n c s θ ∧ t = ∑ i, s i} := by
  refine ⟨∑ _i : Fin n, (2 : ℝ), ?_⟩
  rintro t ⟨c, s, θ, h, rfl⟩
  exact Finset.sum_le_sum fun i _ => side_le_two h i

/-- The packing gives the lower bound `f 17 ≥ 2190452873/547596200 = 4.000124...`. -/
theorem f17_ge : (2190452873 / 547596200 : ℝ) ≤ f 17 := by
  have hmem : (2190452873 / 547596200 : ℝ) ∈
      {t : ℝ | ∃ (c : Fin 17 → ℝ × ℝ) (s θ : Fin 17 → ℝ), IsPacking 17 c s θ ∧ t = ∑ i, s i} :=
    ⟨fun i => (X i, Y i), Sd, Th, packing, total.symm⟩
  exact le_csSup (bddAbove_totals 17) hmem

/-- Seventeen squares can have total side length more than `4`. -/
theorem f17_gt : (4 : ℝ) < f 17 :=
  lt_of_lt_of_le (by norm_num) f17_ge

end OMA.Erdos106

/-- Erdős Problem 106 has a negative answer: `f (k ^ 2 + 1) = k` fails for `k = 4`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_aist_erdos_squares_in_a_square.main) := by
  intro h
  have h4 := h 4 (by norm_num)
  have e : (4 : ℕ) ^ 2 + 1 = 17 := by norm_num
  rw [e] at h4
  have hgt := OMA.Erdos106.f17_gt
  rw [h4] at hgt
  norm_num at hgt
