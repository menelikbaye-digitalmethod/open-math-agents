import OMAStatements.S_mo_239192
import Mathlib

namespace MO239192

/-- Origin in the triangle of three points at distance at least 1 from it (weights not
normalized): some side has squared length at least 3. -/
lemma inner_case (a0 a1 b0 b1 c0 c1 α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : 0 < α + β + γ) (h0 : α * a0 + β * b0 + γ * c0 = 0)
    (h1 : α * a1 + β * b1 + γ * c1 = 0)
    (ha : 1 ≤ a0 ^ 2 + a1 ^ 2) (hb : 1 ≤ b0 ^ 2 + b1 ^ 2) (hc : 1 ≤ c0 ^ 2 + c1 ^ 2) :
    3 ≤ (a0 - b0) ^ 2 + (a1 - b1) ^ 2 ∨ 3 ≤ (b0 - c0) ^ 2 + (b1 - c1) ^ 2 ∨
      3 ≤ (a0 - c0) ^ 2 + (a1 - c1) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g1, g2, g3⟩ := hcon
  have key : α * β * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) + β * γ * ((b0 - c0) ^ 2 + (b1 - c1) ^ 2)
      + α * γ * ((a0 - c0) ^ 2 + (a1 - c1) ^ 2)
      = (α + β + γ) * (α * (a0 ^ 2 + a1 ^ 2) + β * (b0 ^ 2 + b1 ^ 2) + γ * (c0 ^ 2 + c1 ^ 2)) := by
    linear_combination
      - (α * a0 + β * b0 + γ * c0) * h0 - (α * a1 + β * b1 + γ * c1) * h1
  have p1 := mul_nonneg hα hβ
  have p2 := mul_nonneg hβ hγ
  have p3 := mul_nonneg hα hγ
  have s1 := mul_le_mul_of_nonneg_left ha hα
  have s2 := mul_le_mul_of_nonneg_left hb hβ
  have s3 := mul_le_mul_of_nonneg_left hc hγ
  have hsum : α + β + γ ≤ α * (a0 ^ 2 + a1 ^ 2) + β * (b0 ^ 2 + b1 ^ 2) + γ * (c0 ^ 2 + c1 ^ 2) := by
    linarith
  have hSS := mul_le_mul_of_nonneg_left hsum hs.le
  have hpos := mul_pos hs hs
  have q : 3 * (α * β + β * γ + α * γ) ≤ (α + β + γ) * (α + β + γ) := by
    nlinarith [sq_nonneg (α - β), sq_nonneg (β - γ), sq_nonneg (α - γ)]
  have e1 := mul_le_mul_of_nonneg_left g1.le p1
  have e2 := mul_le_mul_of_nonneg_left g2.le p2
  have e3 := mul_le_mul_of_nonneg_left g3.le p3
  have z1 : α * β = 0 := by
    by_contra hne
    have hp : 0 < α * β := lt_of_le_of_ne p1 (Ne.symm hne)
    have := mul_lt_mul_of_pos_left g1 hp
    linarith
  have z2 : β * γ = 0 := by
    by_contra hne
    have hp : 0 < β * γ := lt_of_le_of_ne p2 (Ne.symm hne)
    have := mul_lt_mul_of_pos_left g2 hp
    linarith
  have z3 : α * γ = 0 := by
    by_contra hne
    have hp : 0 < α * γ := lt_of_le_of_ne p3 (Ne.symm hne)
    have := mul_lt_mul_of_pos_left g3 hp
    linarith
  rw [z1, z2, z3] at key
  linarith

/-- Stewart (weights not normalized): the origin is at distance at least 1 from both ends
of a segment, so it is far from every point of the segment. -/
lemma stewart (a0 a1 c0 c1 α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : 1 ≤ a0 ^ 2 + a1 ^ 2) (hc : 1 ≤ c0 ^ 2 + c1 ^ 2) :
    (α + β) ^ 2 * (1 - ((a0 - c0) ^ 2 + (a1 - c1) ^ 2) / 4)
      ≤ (α * a0 + β * c0) ^ 2 + (α * a1 + β * c1) ^ 2 := by
  have s1 := mul_nonneg (mul_nonneg (add_nonneg hα hβ) hα) (sub_nonneg.mpr ha)
  have s2 := mul_nonneg (mul_nonneg (add_nonneg hα hβ) hβ) (sub_nonneg.mpr hc)
  have s3 := mul_nonneg (sq_nonneg (α - β))
    (add_nonneg (sq_nonneg (a0 - c0)) (sq_nonneg (a1 - c1)))
  nlinarith [s1, s2, s3]

/-- One point (p) in the triangle of the other three. -/
lemma L13 (p0 p1 q0 q1 r0 r1 s0 s1 wp wq wr ws : ℝ) (hq : 0 ≤ wq) (hr : 0 ≤ wr)
    (hs : 0 ≤ ws) (hpos : 0 < wq + wr + ws) (hsum : wp + wq + wr + ws = 0)
    (e0 : wp * p0 + wq * q0 + wr * r0 + ws * s0 = 0)
    (e1 : wp * p1 + wq * q1 + wr * r1 + ws * s1 = 0)
    (dq : 1 ≤ (p0 - q0) ^ 2 + (p1 - q1) ^ 2) (dr : 1 ≤ (p0 - r0) ^ 2 + (p1 - r1) ^ 2)
    (ds : 1 ≤ (p0 - s0) ^ 2 + (p1 - s1) ^ 2) :
    3 ≤ (q0 - r0) ^ 2 + (q1 - r1) ^ 2 ∨ 3 ≤ (r0 - s0) ^ 2 + (r1 - s1) ^ 2 ∨
      3 ≤ (q0 - s0) ^ 2 + (q1 - s1) ^ 2 := by
  have := inner_case (q0 - p0) (q1 - p1) (r0 - p0) (r1 - p1) (s0 - p0) (s1 - p1) wq wr ws
    hq hr hs hpos (by linear_combination e0 - p0 * hsum) (by linear_combination e1 - p1 * hsum)
    (by linarith) (by linarith) (by linarith)
  rcases this with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

lemma sqhalf (w S : ℝ) (k1 : 0 ≤ w + S / 2) (k2 : 0 ≤ S / 2 - w) : w ^ 2 ≤ S ^ 2 / 4 := by
  nlinarith [mul_nonneg k1 k2]

lemma fin22 (S2 PQ RS W : ℝ) (hS2 : 0 < S2) (st : S2 * (1 - PQ / 4) ≤ W * RS)
    (hw : W ≤ S2 / 4) (hRS : 0 ≤ RS) : 4 ≤ PQ + RS := by
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_right hw hRS, mul_pos hS2 (sub_pos.mpr hcon)]

/-- Two crossing segments pq and rs. -/
lemma L22 (p0 p1 q0 q1 r0 r1 s0 s1 wp wq wr ws : ℝ) (hp : 0 ≤ wp) (hq : 0 ≤ wq)
    (hr : wr ≤ 0) (hs : ws ≤ 0) (hpos : 0 < wp + wq) (hsum : wp + wq + wr + ws = 0)
    (e0 : wp * p0 + wq * q0 + wr * r0 + ws * s0 = 0)
    (e1 : wp * p1 + wq * q1 + wr * r1 + ws * s1 = 0)
    (dpr : 1 ≤ (p0 - r0) ^ 2 + (p1 - r1) ^ 2) (dqr : 1 ≤ (q0 - r0) ^ 2 + (q1 - r1) ^ 2)
    (dps : 1 ≤ (p0 - s0) ^ 2 + (p1 - s1) ^ 2) (dqs : 1 ≤ (q0 - s0) ^ 2 + (q1 - s1) ^ 2) :
    4 ≤ ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) + ((r0 - s0) ^ 2 + (r1 - s1) ^ 2) := by
  have st1 := stewart (p0 - r0) (p1 - r1) (q0 - r0) (q1 - r1) wp wq hp hq dpr dqr
  have st2 := stewart (p0 - s0) (p1 - s1) (q0 - s0) (q1 - s1) wp wq hp hq dps dqs
  have E10 : wp * (p0 - r0) + wq * (q0 - r0) = ws * (r0 - s0) := by
    linear_combination e0 - r0 * hsum
  have E11 : wp * (p1 - r1) + wq * (q1 - r1) = ws * (r1 - s1) := by
    linear_combination e1 - r1 * hsum
  have E20 : wp * (p0 - s0) + wq * (q0 - s0) = wr * (s0 - r0) := by
    linear_combination e0 - s0 * hsum
  have E21 : wp * (p1 - s1) + wq * (q1 - s1) = wr * (s1 - r1) := by
    linear_combination e1 - s1 * hsum
  rw [E10, E11] at st1
  rw [E20, E21] at st2
  have hS2 : 0 < (wp + wq) ^ 2 := by positivity
  have hRS : 0 ≤ (r0 - s0) ^ 2 + (r1 - s1) ^ 2 := by positivity
  have st1' : (wp + wq) ^ 2 * (1 - ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) / 4)
      ≤ ws ^ 2 * ((r0 - s0) ^ 2 + (r1 - s1) ^ 2) :=
    le_trans (le_of_eq (by ring)) (le_trans st1 (le_of_eq (by ring)))
  have st2' : (wp + wq) ^ 2 * (1 - ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) / 4)
      ≤ wr ^ 2 * ((r0 - s0) ^ 2 + (r1 - s1) ^ 2) :=
    le_trans (le_of_eq (by ring)) (le_trans st2 (le_of_eq (by ring)))
  rcases le_total wr ws with hle | hle
  · exact fin22 _ _ _ (ws ^ 2) hS2 st1'
      (sqhalf ws (wp + wq) (by linarith only [hsum, hle, hs, hr])
        (by linarith only [hsum, hle, hs, hr, hpos])) hRS
  · exact fin22 _ _ _ (wr ^ 2) hS2 st2'
      (sqhalf wr (wp + wq) (by linarith only [hsum, hle, hs, hr])
        (by linarith only [hsum, hle, hs, hr, hpos])) hRS

/-- A pair of opposite distances t, s at least 1 with t^2 + s^2 at least 4. -/
lemma diag_sum (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (h : 4 ≤ t ^ 2 + s ^ 2) :
    1 + Real.sqrt 3 ≤ t + s := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs), sq_nonneg (t - s),
    sq_nonneg (Real.sqrt 3 - 1)]

/-- Radon in coordinates: four points of the plane are affinely dependent. -/
lemma radon (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) (hab : 1 ≤ (a0 - b0) ^ 2 + (a1 - b1) ^ 2) :
    ∃ w x y z : ℝ, (w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ w + x + y + z = 0 ∧
      w * a0 + x * b0 + y * c0 + z * d0 = 0 ∧ w * a1 + x * b1 + y * c1 + z * d1 = 0 := by
  -- u = b - a, v = c - a, t = d - a
  by_cases hD : ((c0 - a0) * (d1 - a1) - (c1 - a1) * (d0 - a0) = 0 ∧
      (d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0) = 0) ∧
      (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) = 0
  · obtain ⟨⟨_, _⟩, h3⟩ := hD
    refine ⟨-(-((b0 - a0) * (c0 - a0) + (b1 - a1) * (c1 - a1))
        + ((b0 - a0) ^ 2 + (b1 - a1) ^ 2)),
      -((b0 - a0) * (c0 - a0) + (b1 - a1) * (c1 - a1)), (b0 - a0) ^ 2 + (b1 - a1) ^ 2, 0,
      ?_, by ring, ?_, ?_⟩
    · right; right; left
      intro h0
      linarith
    · linear_combination (-(b1 - a1)) * h3
    · linear_combination (b0 - a0) * h3
  · refine ⟨-(((c0 - a0) * (d1 - a1) - (c1 - a1) * (d0 - a0))
        + ((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0))
        + ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0))),
      (c0 - a0) * (d1 - a1) - (c1 - a1) * (d0 - a0),
      (d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0),
      (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0), ?_, by ring, by ring, by ring⟩
    by_contra hall
    push Not at hall
    exact hD ⟨⟨hall.2.1, hall.2.2.1⟩, hall.2.2.2⟩

/-- Core: some pair of opposite squared distances sums to at least 4. -/
lemma core (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ)
    (hab : 1 ≤ (a0 - b0) ^ 2 + (a1 - b1) ^ 2) (hac : 1 ≤ (a0 - c0) ^ 2 + (a1 - c1) ^ 2)
    (had : 1 ≤ (a0 - d0) ^ 2 + (a1 - d1) ^ 2) (hbc : 1 ≤ (b0 - c0) ^ 2 + (b1 - c1) ^ 2)
    (hbd : 1 ≤ (b0 - d0) ^ 2 + (b1 - d1) ^ 2) (hcd : 1 ≤ (c0 - d0) ^ 2 + (c1 - d1) ^ 2) :
    4 ≤ ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) + ((c0 - d0) ^ 2 + (c1 - d1) ^ 2) ∨
    4 ≤ ((a0 - c0) ^ 2 + (a1 - c1) ^ 2) + ((b0 - d0) ^ 2 + (b1 - d1) ^ 2) ∨
    4 ≤ ((a0 - d0) ^ 2 + (a1 - d1) ^ 2) + ((b0 - c0) ^ 2 + (b1 - c1) ^ 2) := by
  obtain ⟨w, x, y, z, hne, hsum, e0, e1⟩ := radon a0 a1 b0 b1 c0 c1 d0 d1 hab
  have nz : ¬ (w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨r1, r2, r3, r4⟩
    rcases hne with h | h | h | h
    · exact h r1
    · exact h r2
    · exact h r3
    · exact h r4
  clear hne
  rcases le_total 0 w with hw | hw <;> rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
  first
    | (have h := L13 a0 a1 b0 b1 c0 c1 d0 d1 w x y z (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 a0 a1 b0 b1 c0 c1 d0 d1 (-w) (-x) (-y) (-z) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 b0 b1 a0 a1 c0 c1 d0 d1 x w y z (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 b0 b1 a0 a1 c0 c1 d0 d1 (-x) (-w) (-y) (-z) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 c0 c1 a0 a1 b0 b1 d0 d1 y w x z (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 c0 c1 a0 a1 b0 b1 d0 d1 (-y) (-w) (-x) (-z) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 d0 d1 a0 a1 b0 b1 c0 c1 z w x y (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L13 d0 d1 a0 a1 b0 b1 c0 c1 (-z) (-w) (-x) (-y) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        rcases h with h | h | h <;> (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 a0 a1 b0 b1 c0 c1 d0 d1 w x y z (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 a0 a1 c0 c1 b0 b1 d0 d1 w y x z (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 a0 a1 d0 d1 b0 b1 c0 c1 w z x y (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 b0 b1 c0 c1 a0 a1 d0 d1 x y w z (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 b0 b1 d0 d1 a0 a1 c0 c1 x z w y (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))
    | (have h := L22 c0 c1 d0 d1 a0 a1 b0 b1 y z w x (by linarith) (by linarith) (by linarith) (by linarith) (by by_contra hh; exact nz ⟨by linarith, by linarith, by linarith, by linarith⟩) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith);
        (first | (left; linarith) | (right; left; linarith) | (right; right; linarith)))

end MO239192


namespace MO239192
open OMA.S_mo_239192

lemma key (a b : Plane) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma sq1 (t : ℝ) (h : 1 ≤ t) : 1 ≤ t ^ 2 := by nlinarith

lemma lower (a b c d : Plane) (h1 : 1 ≤ dist a b) (h2 : 1 ≤ dist a c) (h3 : 1 ≤ dist a d)
    (h4 : 1 ≤ dist b c) (h5 : 1 ≤ dist b d) (h6 : 1 ≤ dist c d) :
    8 ≤ dist a b ^ 2 + dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 + dist c d ^ 2 ∧
    5 + Real.sqrt 3 ≤ dist a b + dist a c + dist a d + dist b c + dist b d + dist c d := by
  have s1 := sq1 _ h1
  have s2 := sq1 _ h2
  have s3 := sq1 _ h3
  have s4 := sq1 _ h4
  have s5 := sq1 _ h5
  have s6 := sq1 _ h6
  have K := core (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) (d 0) (d 1)
    (by rw [← key]; exact s1) (by rw [← key]; exact s2) (by rw [← key]; exact s3)
    (by rw [← key]; exact s4) (by rw [← key]; exact s5) (by rw [← key]; exact s6)
  rw [← key, ← key, ← key, ← key, ← key, ← key] at K
  rcases K with h | h | h
  · exact ⟨by linarith, by linarith [diag_sum _ _ h1 h6 h]⟩
  · exact ⟨by linarith, by linarith [diag_sum _ _ h2 h5 h]⟩
  · exact ⟨by linarith, by linarith [diag_sum _ _ h3 h4 h]⟩

end MO239192

namespace MO239192
open OMA.S_mo_239192

lemma dval (a b : Plane) (v : ℝ) (hv : 0 ≤ v) (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = v ^ 2) :
    dist a b = v := by
  have hk := key a b
  rw [h] at hk
  exact (pow_left_inj₀ dist_nonneg hv two_ne_zero).mp hk

theorem sol : IsLeast (sums 2) 8 ∧ IsLeast (sums 1) (5 + Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p := Real.sqrt_nonneg 3
  have dAB : dist (!₂[0, 0] : Plane) !₂[1, 0] = 1 := dval _ _ 1 (by norm_num) (by simp)
  have dAC : dist (!₂[0, 0] : Plane) !₂[1 / 2, Real.sqrt 3 / 2] = 1 :=
    dval _ _ 1 (by norm_num) (by simp <;> nlinarith)
  have dAD : dist (!₂[0, 0] : Plane) !₂[1 / 2, -(Real.sqrt 3 / 2)] = 1 :=
    dval _ _ 1 (by norm_num) (by simp <;> nlinarith)
  have dBC : dist (!₂[1, 0] : Plane) !₂[1 / 2, Real.sqrt 3 / 2] = 1 :=
    dval _ _ 1 (by norm_num) (by simp <;> nlinarith)
  have dBD : dist (!₂[1, 0] : Plane) !₂[1 / 2, -(Real.sqrt 3 / 2)] = 1 :=
    dval _ _ 1 (by norm_num) (by simp <;> nlinarith)
  have dCD : dist (!₂[1 / 2, Real.sqrt 3 / 2] : Plane) !₂[1 / 2, -(Real.sqrt 3 / 2)]
      = Real.sqrt 3 :=
    dval _ _ _ h3p (by simp <;> nlinarith)
  have hCD : 1 ≤ dist (!₂[1 / 2, Real.sqrt 3 / 2] : Plane) !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
    rw [dCD]; nlinarith
  refine ⟨⟨⟨_, _, _, _, dAB.ge, dAC.ge, dAD.ge, dBC.ge, dBD.ge, hCD, ?_⟩, ?_⟩,
    ⟨⟨_, _, _, _, dAB.ge, dAC.ge, dAD.ge, dBC.ge, dBD.ge, hCD, ?_⟩, ?_⟩⟩
  · rw [dAB, dAC, dAD, dBC, dBD, dCD, h3]; norm_num
  · rintro s ⟨a, b, c, d, h1, h2, h3', h4, h5, h6, rfl⟩
    exact (lower a b c d h1 h2 h3' h4 h5 h6).1
  · rw [dAB, dAC, dAD, dBC, dBD, dCD]; ring
  · rintro s ⟨a, b, c, d, h1, h2, h3', h4, h5, h6, rfl⟩
    simp only [pow_one]
    exact (lower a b c d h1 h2 h3' h4 h5 h6).2

end MO239192

theorem OMA.solution : type_of% @OMA.S_mo_239192.main := MO239192.sol
