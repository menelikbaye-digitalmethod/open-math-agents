import OMAStatements.S_mo_381784
import Mathlib

namespace MO381784Proof

open OMA.S_mo_381784

private def P3 (a b c : ℝ) : ℝ :=
  a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * (b + c) - b ^ 2 * (c + a) - c ^ 2 * (a + b) - a * b * c

private def Fpoly (a b c : ℝ) : ℝ :=
  (c ^ 8 + b ^ 8)
  - (b ^ 2 * c ^ 6 + b ^ 6 * c ^ 2)
  + 3 * a * (b * c ^ 6 + b ^ 6 * c)
  + 3 * a * (b ^ 2 * c ^ 5 + b ^ 5 * c ^ 2)
  + 3 * a * (b ^ 3 * c ^ 4 + b ^ 4 * c ^ 3)
  - 4 * a ^ 2 * (c ^ 6 + b ^ 6)
  - 3 * a ^ 2 * (b * c ^ 5 + b ^ 5 * c)
  - 2 * a ^ 2 * (b ^ 2 * c ^ 4 + b ^ 4 * c ^ 2)
  - 3 * a ^ 2 * b ^ 3 * c ^ 3
  - 6 * a ^ 3 * (b * c ^ 4 + b ^ 4 * c)
  - 6 * a ^ 3 * (b ^ 2 * c ^ 3 + b ^ 3 * c ^ 2)
  + 6 * a ^ 4 * (c ^ 4 + b ^ 4)
  + 6 * a ^ 4 * (b * c ^ 3 + b ^ 3 * c)
  + 7 * a ^ 4 * b ^ 2 * c ^ 2
  + 3 * a ^ 5 * (b * c ^ 2 + b ^ 2 * c)
  - 4 * a ^ 6 * (c ^ 2 + b ^ 2)
  - 3 * a ^ 6 * b * c
  + a ^ 8

private lemma P3_neg {a b : ℝ} (h1 : 1 < a + b) (h2 : a < b + 1) (h3 : b < 1 + a) :
    P3 a b 1 < 0 := by
  set x : ℝ := (b + 1 - a) / 2
  set y : ℝ := (1 + a - b) / 2
  set z : ℝ := (a + b - 1) / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hz : 0 < z := by dsimp [z]; linarith
  have hP : P3 a b 1 =
      -(3 * (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
        + 14 * x * y * z) := by
    dsimp [P3, x, y, z]
    ring
  rw [hP]
  have hpos : 0 < 3 * (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
      + 14 * x * y * z := by
    positivity
  linarith

private lemma circle_fermat (a b s : ℝ)
    (hs : s ^ 2 = 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1)) :
    let d := 3 * (a - b) * (b - 1) * (1 - a) * (a + b + 1) * P3 a b 1
    let u := (b - 1) * Fpoly a b 1
    let v := (1 - a) * Fpoly b 1 a
    let w := (a - b) * Fpoly 1 a b
    onCircle a b 1 d u v w (fermat a b 1 s) := by
  intro d u v w
  unfold onCircle fermat fermatCoord
  have hq :
      d * (a ^ 2 * (b ^ 4 - 2 * (1 ^ 2 - a ^ 2) ^ 2 + b ^ 2 * (1 ^ 2 + a ^ 2 + s)) *
            (1 ^ 4 - 2 * (a ^ 2 - b ^ 2) ^ 2 + 1 ^ 2 * (a ^ 2 + b ^ 2 + s)) +
          b ^ 2 * (1 ^ 4 - 2 * (a ^ 2 - b ^ 2) ^ 2 + 1 ^ 2 * (a ^ 2 + b ^ 2 + s)) *
            (a ^ 4 - 2 * (b ^ 2 - 1 ^ 2) ^ 2 + a ^ 2 * (b ^ 2 + 1 ^ 2 + s)) +
          1 ^ 2 * (a ^ 4 - 2 * (b ^ 2 - 1 ^ 2) ^ 2 + a ^ 2 * (b ^ 2 + 1 ^ 2 + s)) *
            (b ^ 4 - 2 * (1 ^ 2 - a ^ 2) ^ 2 + b ^ 2 * (1 ^ 2 + a ^ 2 + s))) -
      ((a ^ 4 - 2 * (b ^ 2 - 1 ^ 2) ^ 2 + a ^ 2 * (b ^ 2 + 1 ^ 2 + s)) +
        (b ^ 4 - 2 * (1 ^ 2 - a ^ 2) ^ 2 + b ^ 2 * (1 ^ 2 + a ^ 2 + s)) +
        (1 ^ 4 - 2 * (a ^ 2 - b ^ 2) ^ 2 + 1 ^ 2 * (a ^ 2 + b ^ 2 + s))) *
      (u * (a ^ 4 - 2 * (b ^ 2 - 1 ^ 2) ^ 2 + a ^ 2 * (b ^ 2 + 1 ^ 2 + s)) +
        v * (b ^ 4 - 2 * (1 ^ 2 - a ^ 2) ^ 2 + b ^ 2 * (1 ^ 2 + a ^ 2 + s)) +
        w * (1 ^ 4 - 2 * (a ^ 2 - b ^ 2) ^ 2 + 1 ^ 2 * (a ^ 2 + b ^ 2 + s))) =
      (d * (3 * a ^ 2 * b ^ 2) - (a ^ 2 + b ^ 2 + 1) * (u * a ^ 2 + v * b ^ 2 + w)) *
        (s ^ 2 - 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1)) := by
    dsimp [d, u, v, w, P3, Fpoly]
    ring
  rw [hs, sub_self, mul_zero] at hq
  linarith

end MO381784Proof

theorem OMA.solution : type_of% @OMA.S_mo_381784.main := by
  intro a b ha hb h1 h2 h3 hab hb1 ha1
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_381784.reflectedConcurrent OMA.S_mo_381784.x79
    constructor <;> ring
  · refine ⟨3 * (a - b) * (b - 1) * (1 - a) * (a + b + 1) * MO381784Proof.P3 a b 1,
      (b - 1) * MO381784Proof.Fpoly a b 1,
      (1 - a) * MO381784Proof.Fpoly b 1 a,
      (a - b) * MO381784Proof.Fpoly 1 a b,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hP : MO381784Proof.P3 a b 1 ≠ 0 := ne_of_lt (MO381784Proof.P3_neg h1 h2 h3)
      have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
      have h1a' : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      have hsum : a + b + 1 ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hab') hb1') h1a') hsum) hP
    · unfold OMA.S_mo_381784.onCircle MO381784Proof.P3 MO381784Proof.Fpoly
      ring
    · unfold OMA.S_mo_381784.onCircle OMA.S_mo_381784.x79 OMA.S_mo_381784.sideExpr
        MO381784Proof.P3 MO381784Proof.Fpoly
      ring
    · have hnn : 0 ≤ 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1) := by
        have hp1 : 0 < a + b + 1 := by linarith
        have hp2 : 0 < -a + b + 1 := by linarith
        have hp3 : 0 < a - b + 1 := by linarith
        have hp4 : 0 < a + b - 1 := by linarith
        positivity
      exact MO381784Proof.circle_fermat a b _ (Real.sq_sqrt hnn)
    · have hnn : 0 ≤ 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1) := by
        have hp1 : 0 < a + b + 1 := by linarith
        have hp2 : 0 < -a + b + 1 := by linarith
        have hp3 : 0 < a - b + 1 := by linarith
        have hp4 : 0 < a + b - 1 := by linarith
        positivity
      exact MO381784Proof.circle_fermat a b _ (by rw [neg_sq]; exact Real.sq_sqrt hnn)
