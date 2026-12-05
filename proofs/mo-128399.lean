import OMAStatements.S_mo_128399
import Mathlib

open OMA.S_mo_128399

/-!
Proof idea.  With `S = 1` each term has the shape `t / (1 + t - b)`, and writing
`c = 1 - t - b >= 0`, `D = 1 + t - b = 2 t + c`, one has for every real `mu`
`t / D <= 1/2 - mu c + mu^2/2 c D` (the gap is `c (1 - mu D)^2 / (2 D)`).
For `f_1` (`mu = 1`) and `f_2` (`mu = 5/6`) the sum of these bounds is at most the value at the
equal distribution: for `f_1` it is an identity, for `f_2` the defect is
`25/72 * sum_v (d_v - 2/5)^2`, where the ten variables are the edges of `K_5`
(`x 0 .. x 9` = `01 02 12 03 13 23 04 14 24 34`), the numerators are the triangles and `d_v`
is the weighted degree of vertex `v`.
For `f_3` the variables are again the edges of `K_5` (`01 02 03 04 12 13 14 23 24 34`), the
denominator of the term of the edge `ab` equals `d_a + d_b`, and
`x_ab / (d_a + d_b) <= x_ab / (4 d_a) + x_ab / (4 d_b)`; summing over edges gives
`sum_v d_v / (4 d_v) <= 5/4`.
-/

lemma key_mo128399 (t b μ : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (htb : t + b ≤ 1) :
    t / (1 + t - b) ≤ 1 / 2 - μ * (1 - t - b) + μ ^ 2 / 2 * ((1 - t - b) * (1 + t - b)) := by
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ 1 + t - b by linarith) with h | h
  · obtain rfl : t = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    norm_num
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - t - b by linarith) (sq_nonneg (1 - μ * (1 + t - b)))]

lemma key3_mo128399 (a b c e μ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : a + b + c + e ≤ 1) :
    (a + b + c) / (1 + a + b + c - e) ≤
      1 / 2 - μ * (1 - (a + b + c) - e) + μ ^ 2 / 2 * ((1 - (a + b + c) - e) * (1 + (a + b + c) - e)) := by
  rw [show (1:ℝ) + a + b + c - e = 1 + (a + b + c) - e by ring]
  exact key_mo128399 (a + b + c) e μ (by linarith) he (by linarith)

lemma half_mo128399 (xi p q y : ℝ) (hx : 0 ≤ xi) (hp : xi ≤ p) (hq : xi ≤ q)
    (h : 1 + xi - y = p + q) :
    xi / (1 + xi - y) ≤ xi * (1 / (4 * p)) + xi * (1 / (4 * q)) := by
  rw [h]
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0]; simp
  · have pp : 0 < p := by linarith
    have qq : 0 < q := by linarith
    have k : 1 / (p + q) ≤ 1 / (4 * p) + 1 / (4 * q) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p - q), mul_pos pp qq]
    calc xi / (p + q) = xi * (1 / (p + q)) := by ring
      _ ≤ xi * (1 / (4 * p) + 1 / (4 * q)) := mul_le_mul_of_nonneg_left k hx
      _ = _ := by ring

lemma vert_mo128399 (d : ℝ) : d * (1 / (4 * d)) ≤ 1 / 4 := by
  rcases eq_or_ne d 0 with h | h
  · rw [h]; norm_num
  · rw [show d * (1 / (4 * d)) = 1 / 4 by field_simp]

theorem OMA.solution : type_of% @OMA.S_mo_128399.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hs
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    have h5 := hx 5
    have hu : f1 (fun _ => 1 / 6) = 1 := by norm_num [f1]
    rw [hu]
    have e0 := key_mo128399 (x 0) (x 5) 1 h0 h5 (by linarith)
    have e1 := key_mo128399 (x 1) (x 4) 1 h1 h4 (by linarith)
    have e2 := key_mo128399 (x 2) (x 3) 1 h2 h3 (by linarith)
    have e3 := key_mo128399 (x 3) (x 2) 1 h3 h2 (by linarith)
    have e4 := key_mo128399 (x 4) (x 1) 1 h4 h1 (by linarith)
    have e5 := key_mo128399 (x 5) (x 0) 1 h5 h0 (by linarith)
    simp only [f1]
    linarith [e0, e1, e2, e3, e4, e5]
  · intro x hx hs
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8; have h9 := hx 9
    have hu : f2 (fun _ => 1 / 10) = 5 / 2 := by norm_num [f2]
    rw [hu]
    have e0 := key3_mo128399 (x 0) (x 1) (x 2) (x 9) (5 / 6) h0 h1 h2 h9 (by linarith)
    have e1 := key3_mo128399 (x 0) (x 3) (x 4) (x 8) (5 / 6) h0 h3 h4 h8 (by linarith)
    have e2 := key3_mo128399 (x 1) (x 3) (x 5) (x 7) (5 / 6) h1 h3 h5 h7 (by linarith)
    have e3 := key3_mo128399 (x 2) (x 4) (x 5) (x 6) (5 / 6) h2 h4 h5 h6 (by linarith)
    have e4 := key3_mo128399 (x 0) (x 6) (x 7) (x 5) (5 / 6) h0 h6 h7 h5 (by linarith)
    have e5 := key3_mo128399 (x 1) (x 6) (x 8) (x 4) (5 / 6) h1 h6 h8 h4 (by linarith)
    have e6 := key3_mo128399 (x 2) (x 7) (x 8) (x 3) (5 / 6) h2 h7 h8 h3 (by linarith)
    have e7 := key3_mo128399 (x 3) (x 6) (x 9) (x 2) (5 / 6) h3 h6 h9 h2 (by linarith)
    have e8 := key3_mo128399 (x 4) (x 7) (x 9) (x 1) (5 / 6) h4 h7 h9 h1 (by linarith)
    have e9 := key3_mo128399 (x 5) (x 8) (x 9) (x 0) (5 / 6) h5 h8 h9 h0 (by linarith)
    simp only [f2]
    linarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      sq_nonneg (x 0 + x 1 + x 3 + x 6 - 2 / 5), sq_nonneg (x 0 + x 2 + x 4 + x 7 - 2 / 5),
      sq_nonneg (x 1 + x 2 + x 5 + x 8 - 2 / 5), sq_nonneg (x 3 + x 4 + x 5 + x 9 - 2 / 5),
      sq_nonneg (x 6 + x 7 + x 8 + x 9 - 2 / 5)]
  · intro x hx hs
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8; have h9 := hx 9
    have hu : f3 (fun _ => 1 / 10) = 5 / 4 := by norm_num [f3]
    rw [hu]
    have e0 := half_mo128399 (x 0) (x 0 + x 1 + x 2 + x 3) (x 0 + x 4 + x 5 + x 6)
      (x 7 + x 8 + x 9) h0 (by linarith) (by linarith) (by linarith)
    have e1 := half_mo128399 (x 1) (x 0 + x 1 + x 2 + x 3) (x 1 + x 4 + x 7 + x 8)
      (x 5 + x 6 + x 9) h1 (by linarith) (by linarith) (by linarith)
    have e2 := half_mo128399 (x 2) (x 0 + x 1 + x 2 + x 3) (x 2 + x 5 + x 7 + x 9)
      (x 4 + x 6 + x 8) h2 (by linarith) (by linarith) (by linarith)
    have e3 := half_mo128399 (x 3) (x 0 + x 1 + x 2 + x 3) (x 3 + x 6 + x 8 + x 9)
      (x 4 + x 5 + x 7) h3 (by linarith) (by linarith) (by linarith)
    have e4 := half_mo128399 (x 4) (x 0 + x 4 + x 5 + x 6) (x 1 + x 4 + x 7 + x 8)
      (x 2 + x 3 + x 9) h4 (by linarith) (by linarith) (by linarith)
    have e5 := half_mo128399 (x 5) (x 0 + x 4 + x 5 + x 6) (x 2 + x 5 + x 7 + x 9)
      (x 1 + x 3 + x 8) h5 (by linarith) (by linarith) (by linarith)
    have e6 := half_mo128399 (x 6) (x 0 + x 4 + x 5 + x 6) (x 3 + x 6 + x 8 + x 9)
      (x 1 + x 2 + x 7) h6 (by linarith) (by linarith) (by linarith)
    have e7 := half_mo128399 (x 7) (x 1 + x 4 + x 7 + x 8) (x 2 + x 5 + x 7 + x 9)
      (x 0 + x 3 + x 6) h7 (by linarith) (by linarith) (by linarith)
    have e8 := half_mo128399 (x 8) (x 1 + x 4 + x 7 + x 8) (x 3 + x 6 + x 8 + x 9)
      (x 0 + x 2 + x 5) h8 (by linarith) (by linarith) (by linarith)
    have e9 := half_mo128399 (x 9) (x 2 + x 5 + x 7 + x 9) (x 3 + x 6 + x 8 + x 9)
      (x 0 + x 1 + x 4) h9 (by linarith) (by linarith) (by linarith)
    have v0 := vert_mo128399 (x 0 + x 1 + x 2 + x 3)
    have v1 := vert_mo128399 (x 0 + x 4 + x 5 + x 6)
    have v2 := vert_mo128399 (x 1 + x 4 + x 7 + x 8)
    have v3 := vert_mo128399 (x 2 + x 5 + x 7 + x 9)
    have v4 := vert_mo128399 (x 3 + x 6 + x 8 + x 9)
    simp only [f3]
    linarith
