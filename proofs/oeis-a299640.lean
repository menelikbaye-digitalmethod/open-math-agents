import OMAStatements.S_oeis_a299640
import Mathlib

open OMA.S_oeis_a299640 Real

namespace OMA.A299640Proof

noncomputable def R : ℝ := 2 * √2 * sin (1 / 2)

lemma s_pos : 0 < sin (1 / 2 : ℝ) :=
  sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])

lemma R_pos : 0 < R := by
  unfold R; have := s_pos; positivity

lemma L_eq : -2 * √(1 - cos 1) = -R := by
  have h1 : 1 - cos 1 = (√2 * sin (1 / 2)) ^ 2 := by
    have := cos_two_mul_eq_one_sub (1 / 2 : ℝ)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
    rw [this, mul_pow, sq_sqrt (by norm_num)]; ring
  rw [h1, sqrt_sq (by have := s_pos; positivity)]; unfold R; ring

lemma key_id (x : ℝ) :
    (cos (x + 1 / 2) + sin (x + 1 / 2)) - (cos (x - 1 / 2) + sin (x - 1 / 2)) =
      R * cos (x + π / 4) := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  rw [cos_add, sin_add, cos_sub, sin_sub, cos_add x (π / 4), cos_pi_div_four, sin_pi_div_four]
  unfold R
  linear_combination (sin (1 / 2) * (sin x - cos x)) * h2

lemma d_eq (n : ℕ) : d n = R * cos ((n : ℝ) + 1 / 2 + π / 4) := by
  have := key_id ((n : ℝ) + 1 / 2)
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = n + 1 by ring, show (n : ℝ) + 1 / 2 - 1 / 2 = n by ring] at this
  rw [← this]; rfl

lemma d_gt (n : ℕ) : -R < d n := by
  rw [d_eq]
  have hc : -1 < cos ((n : ℝ) + 1 / 2 + π / 4) := by
    refine lt_of_le_of_ne (neg_one_le_cos _) (fun h => ?_)
    have h1 : cos ((n : ℝ) + 1 / 2 + π / 4 - π) = 1 := by rw [cos_sub_pi, ← h]; ring
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h1
    have heq : π * (2 * k + 3 / 4) = n + 1 / 2 := by linarith
    have hden : (2 * (k : ℝ) + 3 / 4) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    apply irrational_pi
    refine ⟨((n : ℚ) + 1 / 2) / (2 * k + 3 / 4), ?_⟩
    push_cast
    rw [← heq]; exact mul_div_cancel_right₀ π hden
  nlinarith [mul_pos R_pos (show 0 < cos ((n : ℝ) + 1 / 2 + π / 4) + 1 by linarith)]

lemma approx (e T : ℝ) (he : e ≠ 0) (hT : 0 ≤ T / e) : ∃ t : ℕ, |t * e - T| < |e| := by
  refine ⟨⌈T / e⌉₊, ?_⟩
  have h1 := Nat.le_ceil (T / e)
  have h2 := Nat.ceil_lt_add_one hT
  have h3 : (⌈T / e⌉₊ : ℝ) * e - T = ((⌈T / e⌉₊ : ℝ) - T / e) * e := by
    field_simp
  rw [h3, abs_mul]
  have h4 : |(⌈T / e⌉₊ : ℝ) - T / e| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  exact mul_lt_of_lt_one_left (abs_pos.2 he) h4

lemma dense_aux (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, d m < -R + ε := by
  have hR := R_pos
  set μ : ℝ := min 1 (ε / R) with hμdef
  have hμ : 0 < μ := lt_min one_pos (div_pos hε hR)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / μ)
  have hpi := pi_pos
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hη : 2 * π / (N + 1) < μ := by
    rw [div_lt_iff₀ hμ] at hN
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (1 / (2 * π)) hNpos
  lift k to ℕ using hk0.le
  push_cast at hjk
  set e : ℝ := (k : ℝ) - 2 * π * j with he_def
  have he_abs : |e| < μ := by
    have : e = 2 * π * ((k : ℝ) * (1 / (2 * π)) - j) := by
      rw [he_def]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |(k : ℝ) * (1 / (2 * π)) - j| ≤ 2 * π * (1 / (N + 1)) :=
          mul_le_mul_of_nonneg_left hjk (by positivity)
      _ = 2 * π / (N + 1) := by ring
      _ < μ := hη
  have he0 : e ≠ 0 := by
    intro h0
    have hj : (j : ℝ) ≠ 0 := by
      intro hj
      rw [he_def, hj, mul_zero, sub_zero] at h0
      have : (0 : ℝ) < k := by exact_mod_cast hk0
      linarith
    apply irrational_pi
    refine ⟨(k : ℚ) / (2 * j), ?_⟩
    push_cast
    field_simp
    linarith
  have key : ∀ (T : ℝ) (s : ℤ), T + 1 / 2 + π / 4 = π + s * (2 * π) → 0 ≤ T / e →
      ∃ m : ℕ, d m < -R + ε := by
    intro T s hTs hT
    obtain ⟨t, ht⟩ := approx e T he0 hT
    refine ⟨t * k, ?_⟩
    set r : ℝ := t * e - T with hr
    have hθ : ((t * k : ℕ) : ℝ) + 1 / 2 + π / 4 = (r + π) + ((t * j + s : ℤ) : ℝ) * (2 * π) := by
      push_cast
      rw [hr, he_def]
      linear_combination hTs
    rw [d_eq, hθ, cos_add_int_mul_two_pi, cos_add_pi]
    have hc := one_sub_sq_div_two_le_cos (x := r)
    have hr1 : |r| < μ := lt_trans ht he_abs
    have hμ1 : μ ≤ 1 := min_le_left _ _
    have hμ2 : μ ≤ ε / R := min_le_right _ _
    have hr2 : r ^ 2 < ε / R := by
      have : r ^ 2 = |r| * |r| := by rw [abs_mul_abs_self r]; ring
      rw [this]
      have : 0 ≤ |r| := abs_nonneg r
      nlinarith
    have hr3 : R * r ^ 2 < ε := by
      rw [lt_div_iff₀ hR] at hr2; linarith
    nlinarith
  rcases he0.lt_or_gt with h | h
  · exact key (3 * π / 4 - 1 / 2 - 2 * π) (-1) (by push_cast; ring)
      (div_nonneg_of_nonpos (by linarith [pi_gt_three]) h.le)
  · exact key (3 * π / 4 - 1 / 2) 0 (by push_cast; ring)
      (div_nonneg (by linarith [pi_gt_three]) h.le)

lemma a_succ (n : ℕ) : a (n + 1) = sInf {m : ℕ | a n < m ∧ d m < d (a n)} := by
  rw [a]

lemma a_zero : a 0 = 0 := by rw [a]

lemma step (n : ℕ) (hP : ∀ m ≤ a n, d (a n) ≤ d m) :
    a n < a (n + 1) ∧ d (a (n + 1)) < d (a n) ∧
      ∀ m, a n < m → m < a (n + 1) → d (a n) ≤ d m := by
  obtain ⟨m0, hm0⟩ := dense_aux (d (a n) + R) (by linarith [d_gt (a n)])
  have hne : ({m : ℕ | a n < m ∧ d m < d (a n)} : Set ℕ).Nonempty := by
    refine ⟨m0, ?_, by linarith⟩
    by_contra hle
    push Not at hle
    linarith [hP m0 hle]
  have hmem := Nat.sInf_mem hne
  rw [← a_succ] at hmem
  refine ⟨hmem.1, hmem.2, fun m h1 h2 => ?_⟩
  rw [a_succ] at h2
  have := Nat.notMem_of_lt_sInf h2
  by_contra hlt
  push Not at hlt
  exact this ⟨h1, hlt⟩

lemma runmin (n : ℕ) : ∀ m ≤ a n, d (a n) ≤ d m := by
  induction n with
  | zero =>
    intro m hm
    rw [a_zero] at hm ⊢
    rw [Nat.le_zero.1 hm]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := step n ih
    intro m hm
    rcases le_or_gt m (a n) with h | h
    · linarith [ih m h]
    · rcases hm.lt_or_eq with h' | h'
      · linarith [h3 m h h']
      · rw [h']

end OMA.A299640Proof

open OMA.A299640Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a299640.main := by
  show Filter.Tendsto (fun n => OMA.S_oeis_a299640.d (OMA.S_oeis_a299640.a n))
    Filter.atTop (nhds (-2 * Real.sqrt (1 - Real.cos 1)))
  have mono : StrictMono OMA.S_oeis_a299640.a :=
    strictMono_nat_of_lt_succ (fun n => (step n (runmin n)).1)
  rw [L_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := dense_aux ε hε
  refine ⟨m, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have := runmin n m (le_trans hn (mono.id_le n))
  constructor
  · linarith [d_gt (OMA.S_oeis_a299640.a n)]
  · linarith
