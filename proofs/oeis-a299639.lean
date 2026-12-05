import OMAStatements.S_oeis_a299639
import Mathlib

/-!
# A299639: record values of the difference of cos k + sin k

With `d n = L cos (n + c)` and `n mod 2 pi` approaching `-c` (Dirichlet approximation),
the record values increase to `L = 2 sqrt (1 - cos 1)`.
-/

namespace A299639Proof

open OMA.S_oeis_a299639

theorem d_eq (n : ℕ) : d n = (2 * Real.sqrt (1 - Real.cos 1)) * Real.cos ((n : ℝ) + (1 / 2 + Real.pi / 4)) := by
  have h1 : 1 - Real.cos 1 = 2 * Real.sin (1 / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((1 : ℝ) / 2)
    have h5 := Real.sin_sq_add_cos_sq ((1 : ℝ) / 2)
    norm_num at h2
    nlinarith
  have hs : Real.sqrt (1 - Real.cos 1) = Real.sqrt 2 * Real.sin (1 / 2) := by
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).le
  rw [hs]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have e3 : (n : ℝ) + (1 / 2 + Real.pi / 4) = x + Real.pi / 4 := by rw [hx]; ring
  have e1 : (n : ℝ) + 1 = x + 1 / 2 := by rw [hx]; ring
  have e2 : (n : ℝ) = x - 1 / 2 := by rw [hx]; ring
  unfold d
  rw [e3, e1, e2]
  simp only [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (-(2 * Real.sin (1 / 2) * (Real.cos x - Real.sin x))) * this

theorem ne_two_pi (n : ℕ) (K : ℤ) : (n : ℝ) + (1 / 2 + Real.pi / 4) ≠ 2 * Real.pi * K := by
  intro h
  have h8 : (8 * (K : ℝ) - 1) ≠ 0 := by
    intro h0
    have : (8 * K - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  apply irrational_pi.ne_rat (((4 * (n : ℤ) + 2 : ℤ) : ℚ) / ((8 * K - 1 : ℤ) : ℚ))
  push_cast
  field_simp
  linarith

theorem exL (δ T c : ℝ) (hδ : δ ≠ 0) : ∃ L : ℤ, T ≤ (2 * Real.pi * L - c) / δ := by
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hδ with h | h
  · refine ⟨⌊(T * δ + c) / (2 * Real.pi)⌋, ?_⟩
    rw [le_div_iff_of_neg h]
    have := Int.floor_le ((T * δ + c) / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  · refine ⟨⌈(T * δ + c) / (2 * Real.pi)⌉, ?_⟩
    rw [le_div_iff₀ h]
    have := Int.le_ceil ((T * δ + c) / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at this
    linarith

theorem near (η : ℝ) (hη : 0 < η) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ K : ℤ, |(n : ℝ) + (1 / 2 + Real.pi / 4) - 2 * Real.pi * K| < η := by
  have hp := Real.pi_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / η)
  have hM0 : 0 < M + 1 := Nat.succ_pos M
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le (1 / (2 * Real.pi)) hM0
  set r := round ((k : ℝ) * (1 / (2 * Real.pi))) with hr
  set δ : ℝ := k - 2 * Real.pi * r with hδ
  have hδη : |δ| < η := by
    have : δ = 2 * Real.pi * ((k : ℝ) * (1 / (2 * Real.pi)) - r) := by
      rw [hδ]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    have h2 : 2 * Real.pi * (1 / (((M + 1 : ℕ) : ℝ) + 1)) < η := by
      have h3 : 2 * Real.pi < M * η := by rwa [div_lt_iff₀ hη] at hM
      have h4 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      push_cast
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc 2 * Real.pi * |(k : ℝ) * (1 / (2 * Real.pi)) - r|
        ≤ 2 * Real.pi * (1 / (((M + 1 : ℕ) : ℝ) + 1)) := by gcongr
      _ < η := h2
  have hδ0 : δ ≠ 0 := by
    intro h0
    have hk' : (k : ℝ) = 2 * Real.pi * r := by linarith
    have hr0 : (r : ℝ) ≠ 0 := by
      intro h; rw [h] at hk'; simp at hk'; omega
    apply irrational_pi.ne_rat ((k : ℚ) / (2 * r))
    push_cast
    field_simp
    linarith
  obtain ⟨L, hL⟩ := exL δ ((N : ℝ) + 1) (1 / 2 + Real.pi / 4) hδ0
  set x := (2 * Real.pi * L - (1 / 2 + Real.pi / 4)) / δ with hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hL
  set t := ⌈x⌉₊ with ht
  have ht1 : x ≤ t := Nat.le_ceil x
  have ht2 : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hT : ((N : ℝ) + 1) ≤ t := le_trans hL ht1
  refine ⟨t * k, ?_, L + t * r, ?_⟩
  · have : (N : ℝ) + 1 ≤ ((t * k : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith
    have : N + 1 ≤ t * k := by exact_mod_cast this
    omega
  · have e : (((t * k : ℕ) : ℝ) + (1 / 2 + Real.pi / 4) - 2 * Real.pi * ((L + t * r : ℤ) : ℝ))
        = (t - x) * δ := by
      have hxδ : x * δ = 2 * Real.pi * L - (1 / 2 + Real.pi / 4) := by
        rw [hx]; field_simp
      push_cast
      rw [sub_mul, hxδ, hδ]
      ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - x)]
    calc ((t : ℝ) - x) * |δ| ≤ 1 * |δ| := by
          apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < η := by linarith

theorem L_pos : 0 < 2 * Real.sqrt (1 - Real.cos 1) := by
  have : Real.cos 1 < 1 := by
    rw [lt_iff_le_and_ne]
    refine ⟨Real.cos_le_one 1, fun h => ?_⟩
    rw [Real.cos_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h1 : (m : ℝ) * (2 * Real.pi) = 1 := hm
    apply irrational_pi.ne_rat ((1 : ℚ) / (2 * m))
    have hm0 : (m : ℝ) ≠ 0 := by rintro h0; rw [h0] at h1; simp at h1
    push_cast
    field_simp
    linarith
  have := Real.sqrt_pos.2 (by linarith : 0 < 1 - Real.cos 1)
  linarith

theorem d_lt (n : ℕ) : d n < 2 * Real.sqrt (1 - Real.cos 1) := by
  rw [d_eq]
  have hL := L_pos
  have : Real.cos ((n : ℝ) + (1 / 2 + Real.pi / 4)) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    rw [Real.cos_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    exact ne_two_pi n m (by rw [← hm]; ring)
  nlinarith

theorem d_near (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 2 * Real.sqrt (1 - Real.cos 1) - ε < d n := by
  have hL := L_pos
  set L := 2 * Real.sqrt (1 - Real.cos 1) with hLdef
  have hη : 0 < min 1 (ε / L) := lt_min one_pos (by positivity)
  obtain ⟨n, hn, K, hK⟩ := near _ hη N
  refine ⟨n, hn, ?_⟩
  rw [d_eq]
  have hc : Real.cos ((n : ℝ) + (1 / 2 + Real.pi / 4)) =
      Real.cos ((n : ℝ) + (1 / 2 + Real.pi / 4) - 2 * Real.pi * K) := by
    rw [← Real.cos_sub_int_mul_two_pi _ K]; ring_nf
  set y := (n : ℝ) + (1 / 2 + Real.pi / 4) - 2 * Real.pi * K
  have h1 : 1 - y ^ 2 / 2 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y); linarith
  have h2 : |y| < min 1 (ε / L) := hK
  have h3 : |y| < 1 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h4 : |y| < ε / L := lt_of_lt_of_le h2 (min_le_right _ _)
  have h5 : y ^ 2 < ε / L := by
    have : y ^ 2 = |y| * |y| := by rw [abs_mul_abs_self]; ring
    rw [this]; nlinarith [abs_nonneg y]
  have h6 : y ^ 2 * L < ε := by rwa [lt_div_iff₀ hL] at h5
  rw [hc]
  nlinarith

theorem a_step (n : ℕ) : a n < a (n + 1) ∧ d (a n) < d (a (n + 1)) ∧
    ∀ k, a n < k → k < a (n + 1) → d k ≤ d (a n) := by
  have hne : {m : ℕ | a n < m ∧ d (a n) < d m}.Nonempty := by
    obtain ⟨m, hm, h⟩ := d_near (2 * Real.sqrt (1 - Real.cos 1) - d (a n))
      (by linarith [d_lt (a n)]) (a n)
    exact ⟨m, hm, by linarith⟩
  have h1 : a (n + 1) = sInf {m : ℕ | a n < m ∧ d (a n) < d m} := rfl
  have hmem := Nat.sInf_mem hne
  rw [← h1] at hmem
  refine ⟨hmem.1, hmem.2, fun k hk1 hk2 => ?_⟩
  by_contra hc
  rw [h1] at hk2
  exact Nat.notMem_of_lt_sInf hk2 ⟨hk1, not_le.1 hc⟩

theorem a_ge (n : ℕ) : n ≤ a n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := (a_step n).1; omega

theorem a_max (n : ℕ) : ∀ k, k ≤ a n → d k ≤ d (a n) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by have : a 0 = 0 := rfl; omega
    subst this; have : a 0 = 0 := rfl; rw [this]
  | succ n ih =>
    intro k hk
    obtain ⟨h1, h2, h3⟩ := a_step n
    rcases Nat.lt_or_ge (a n) k with h | h
    · rcases Nat.lt_or_ge k (a (n + 1)) with h' | h'
      · exact le_trans (h3 k h h') h2.le
      · have : k = a (n + 1) := le_antisymm hk h'
        rw [this]
    · exact le_trans (ih k h) h2.le

theorem fin :
    Filter.Tendsto (fun n => d (a n)) Filter.atTop
      (nhds (2 * Real.sqrt (1 - Real.cos 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, -, hm⟩ := d_near ε hε 0
  refine ⟨m, fun n hn => ?_⟩
  have h1 : d m ≤ d (a n) := a_max n m (le_trans hn (a_ge n))
  have h2 := d_lt (a n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end A299639Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299639.main := A299639Proof.fin
