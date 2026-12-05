import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1

open Finset

private noncomputable def w (x : ℕ) : ℝ := Real.log x ^ 2 / x

private lemma cube_step {x : ℕ} (hx : 4 ≤ x) :
    Real.log ((x + 1 : ℕ) : ℝ) ^ 3 - Real.log (x : ℝ) ^ 3 ≤ 15 / 4 * w (x + 1) := by
  have hx0 : (0 : ℝ) < x := by positivity
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  set a := Real.log ((x + 1 : ℕ) : ℝ)
  set b := Real.log (x : ℝ)
  have hb0 : 0 ≤ b := Real.log_nonneg (by linarith)
  have hab : b ≤ a := Real.log_le_log hx0 (by push_cast; linarith)
  have hd : a - b ≤ 1 / x := by
    have h1 : a - b = Real.log (((x + 1 : ℕ) : ℝ) / x) := (Real.log_div hx1.ne' hx0.ne').symm
    have h2 := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    have h3 : ((x + 1 : ℕ) : ℝ) / x - 1 = 1 / x := by push_cast; field_simp; ring
    linarith
  have h3 : a ^ 3 - b ^ 3 ≤ 3 * a ^ 2 * (a - b) := by
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ 2 * a + b)]
  have h4 : (1 : ℝ) / x ≤ (5 / 4) / ((x + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hx0 hx1]; push_cast; linarith
  calc a ^ 3 - b ^ 3 ≤ 3 * a ^ 2 * (a - b) := h3
    _ ≤ 3 * a ^ 2 * ((5 / 4) / ((x + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hd.trans h4) (by positivity)
    _ = 15 / 4 * w (x + 1) := by unfold w; ring

private lemma cube_le {N : ℕ} (hN : 4 ≤ N) :
    Real.log (N : ℝ) ^ 3 - Real.log 4 ^ 3 ≤ 15 / 4 * ∑ x ∈ Icc 1 N, w x := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show Real.log ((4 : ℕ) : ℝ) = Real.log 4 by norm_num, sub_self]
    exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => by unfold w; positivity)
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), mul_add]
    linarith [cube_step hn]

private lemma W_lower {N : ℕ} (hN : 16 ≤ N) :
    Real.log (N : ℝ) ^ 3 ≤ 5 * ∑ x ∈ Icc 1 N, w x := by
  have h1 := cube_le (by omega : 4 ≤ N)
  have hb : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 2 * Real.log 4 ≤ Real.log (N : ℝ) := by
    rw [show 2 * Real.log 4 = Real.log 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h2 := pow_le_pow_left₀ (by positivity) ha 3
  linarith [pow_pos hb 3, show (2 * Real.log 4) ^ 3 = 8 * Real.log 4 ^ 3 by ring]

private lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hx : x ∈ Icc 1 N) :
    ((range (2 * N)).filter fun τ => ∃ s ∈ S, x + N = s + τ).card = S.card := by
  have := mem_Icc.1 hx
  rw [show ((range (2 * N)).filter fun τ => ∃ s ∈ S, x + N = s + τ) = S.image fun s => x + N - s by
    ext τ; simp only [mem_filter, mem_range, mem_image]
    exact ⟨by rintro ⟨-, s, hs, h⟩; exact ⟨s, hs, by omega⟩,
      by rintro ⟨s, hs, rfl⟩; have := mem_Icc.1 (hS hs); exact ⟨by omega, s, hs, by omega⟩⟩]
  refine card_image_of_injOn fun s hs s' hs' h => ?_
  have := mem_Icc.1 (hS (mem_coe.1 hs)); have := mem_Icc.1 (hS (mem_coe.1 hs'))
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN S hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hW := W_lower hN
  have hdc : ∑ τ ∈ range (2 * N), ∑ x ∈ (Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x =
      (S.card : ℝ) * ∑ x ∈ Icc 1 N, w x := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, sum_const, fiber_card N x S hS hx, nsmul_eq_mul]
  obtain ⟨τ, _, hle⟩ : ∃ τ ∈ range (2 * N),
      (S.card : ℝ) * (∑ x ∈ Icc 1 N, w x) / (2 * N) ≤
        ∑ x ∈ (Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) ?_
    rw [hdc, sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by field_simp)
  refine ⟨(Icc 1 N).filter fun x => ∃ s ∈ S, x + N = s + τ, N, τ,
    filter_subset _ _, fun x hx => (mem_filter.1 hx).2, ?_⟩
  change (S.card : ℝ) * Real.log N ^ 3 ≤ 10 * N * ∑ x ∈ (Icc 1 N).filter _, w x
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg S.card)]
