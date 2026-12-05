import OMAStatements.S_oeis_a183063
-- Credit: @LordMike. Shortened from the proof by @xor2k.
import Mathlib
open Finset Real


/-!
Proof of Yanev's limit formula for A183063. Split the series at N = 2n: the finitely many
terms k < N give 1 for 2(k+1) | n (simple pole, handled with sinc) and 0 otherwise (continuity,
sin(Pi n) = 0); the tail is bounded by |x| * sum 1/(k+1)^2 using |cot y - 1/y| <= |y| for |y| <= 1,
and is killed by the factor sin x.
-/

namespace OMA.P183063

lemma cot_bound_pos {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : |cot y - 1 / y| ≤ y := by
  have hc := cos_bound (x := y) (by rw [abs_of_pos h0]; exact h1)
  have hs := sin_bound (x := y) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hc hs
  have hsp : 0 < sin y := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hsl : y - y ^ 3 / 6 < sin y := sin_gt_sub_cube h0
  rw [cot_eq_cos_div_sin, div_sub_div _ _ hsp.ne' h0.ne', abs_div,
    abs_of_pos (mul_pos hsp h0), div_le_iff₀ (mul_pos hsp h0)]
  set e1 := cos y - (1 - y ^ 2 / 2)
  set e2 := sin y - (y - y ^ 3 / 6)
  have hcos : cos y = 1 - y ^ 2 / 2 + e1 := by simp [e1]
  have hsin : sin y = y - y ^ 3 / 6 + e2 := by simp [e2]
  have h4 : y ^ 4 ≤ y ^ 3 := by
    have := pow_le_pow_of_le_one h0.le h1 (show 3 ≤ 4 by norm_num); exact this
  have h5 : y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one h0.le h1 (show 3 ≤ 5 by norm_num)
  have hy3 : 0 < y ^ 3 := by positivity
  have he1 := abs_le.mp hc
  have he2 := abs_le.mp hs
  have key : cos y * y - sin y * 1 = -y ^ 3 / 3 + y * e1 - e2 := by
    rw [hcos, hsin]; ring
  rw [key]
  have hye1 : |y * e1| ≤ y ^ 3 * (5 / 96) := by
    rw [abs_mul, abs_of_pos h0]
    calc y * |e1| ≤ y * (y ^ 4 * (5 / 96)) := by gcongr
      _ = y ^ 5 * (5 / 96) := by ring
      _ ≤ y ^ 3 * (5 / 96) := by gcongr
  have hrhs : y ^ 3 * (3 / 4) ≤ sin y * y * y := by
    have : y - y ^ 3 / 4 ≤ sin y := by
      have : y ^ 3 / 6 ≤ y ^ 3 / 4 := by linarith
      linarith
    nlinarith [sq_nonneg y, mul_pos h0 h0, h5]
  have hb := abs_le.mp hye1
  rw [abs_le]
  constructor <;> nlinarith [he2.1, he2.2, hb.1, hb.2, h5, hrhs]

lemma cot_bound {y : ℝ} (h1 : |y| ≤ 1) : |cot y - 1 / y| ≤ |y| := by
  rcases lt_trichotomy y 0 with h | h | h
  · have := cot_bound_pos (y := -y) (by linarith) (by rw [abs_of_neg h] at h1; exact h1)
    rw [cot_eq_cos_div_sin] at this ⊢
    rw [cos_neg, sin_neg, abs_of_neg h] at *
    rw [show cos y / sin y - 1 / y = -(cos y / -sin y - 1 / -y) by
      rw [div_neg, div_neg]; ring, abs_neg]
    exact this
  · subst h; simp [cot_eq_cos_div_sin]
  · rw [abs_of_pos h] at h1 ⊢; exact cot_bound_pos h h1


open Filter Topology

noncomputable def g (k : ℕ) (x : ℝ) : ℝ :=
  cot (x / (2 * ((k : ℝ) + 1))) / (2 * ((k : ℝ) + 1)) - 1 / x

lemma g_bound {k : ℕ} {x : ℝ} (hx : |x| ≤ 2 * ((k : ℝ) + 1)) :
    |g k x| ≤ |x| / (2 * ((k : ℝ) + 1)) ^ 2 := by
  have hc : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  set c := 2 * ((k : ℝ) + 1) with hcdef
  have hy : |x / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_one hc]; exact hx
  have key : g k x = (cot (x / c) - 1 / (x / c)) / c := by
    unfold g
    rw [← hcdef]
    rcases eq_or_ne x 0 with h | h
    · subst h; simp
    · field_simp
  rw [key, abs_div, abs_of_pos hc]
  calc |cot (x / c) - 1 / (x / c)| / c ≤ |x / c| / c := by
        exact div_le_div_of_nonneg_right (cot_bound hy) hc.le
    _ = |x| / c ^ 2 := by rw [abs_div, abs_of_pos hc]; ring

lemma g_tail_bound {N k : ℕ} {x : ℝ} (hx : |x| ≤ 2 * ((N : ℝ) + 1)) :
    |g (k + N) x| ≤ |x| * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hx' : |x| ≤ 2 * (((k + N : ℕ) : ℝ) + 1) := by
    push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (g_bound hx').trans ?_
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  push_cast
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma summable_inv_sq : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this


lemma lim_pole {n k m : ℕ} (hn1 : 1 ≤ n) (hn : n = 2 * (k + 1) * m) :
    Tendsto (fun x => sin x * g k x) (𝓝[≠] (Real.pi * n)) (𝓝 1) := by
  set c : ℝ := 2 * ((k : ℝ) + 1) with hcdef
  have hc : 0 < c := by positivity
  set x0 : ℝ := Real.pi * n with hx0
  have hx0c : x0 = c * (m * Real.pi) := by rw [hx0, hn, hcdef]; push_cast; ring
  have hx0ne : x0 ≠ 0 := by
    rw [hx0]
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos pi_pos this).ne'
  have h1 : sinc (x0 / c - m * Real.pi) ≠ 0 := by
    rw [hx0c, mul_div_cancel_left₀ _ hc.ne', sub_self, sinc_zero]; exact one_ne_zero
  have hFc : Tendsto (fun x => sinc (x - x0) * cos (x / c - m * Real.pi) /
      sinc (x / c - m * Real.pi)) (𝓝 x0) (𝓝 (sinc (x0 - x0) *
      cos (x0 / c - m * Real.pi) / sinc (x0 / c - m * Real.pi))) := by
    have : ContinuousAt (fun x => sinc (x - x0) * cos (x / c - m * Real.pi) /
      sinc (x / c - m * Real.pi)) x0 := ContinuousAt.div (by fun_prop) (by fun_prop) h1
    exact this.tendsto
  have hFv : sinc (x0 - x0) * cos (x0 / c - m * Real.pi) /
      sinc (x0 / c - m * Real.pi) = 1 := by
    rw [hx0c, mul_div_cancel_left₀ _ hc.ne', sub_self, sub_self, cos_zero, sinc_zero]
    norm_num
  have hsx : Tendsto (fun x => sin x / x) (𝓝 x0) (𝓝 (sin x0 / x0)) :=
    continuous_sin.continuousAt.tendsto.div tendsto_id hx0ne
  have hsv : sin x0 / x0 = 0 := by
    rw [hx0, mul_comm, sin_nat_mul_pi, zero_div]
  have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := {x0}ᶜ) (hFc.sub hsx)
  rw [hFv, hsv, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hu : x / c - m * Real.pi ≠ 0 := by
    intro h
    apply hx
    have : x = c * (m * Real.pi) := by
      have := sub_eq_zero.mp h
      field_simp at this; linarith
    rw [this, ← hx0c]; exact Set.mem_singleton _
  set u := x / c - m * Real.pi with hudef
  have hxu : x - x0 = c * u := by rw [hudef, hx0c]; field_simp
  have hxc : x / c = u + m * Real.pi := by rw [hudef]; ring
  have hsin : sin x = sin (c * u) := by
    have : x = c * u + ((k + 1) * m : ℕ) * (2 * Real.pi) := by
      push_cast; rw [← hxu, hx0c, hcdef]; ring
    rw [this, sin_add_nat_mul_two_pi]
  simp only [g]
  rw [← hcdef, hxu, hxc, cot_eq_cos_div_sin, sin_add_nat_mul_pi,
    cos_add_nat_mul_pi, hsin, mul_div_mul_left _ _ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)),
    sinc_of_ne_zero hu, sinc_of_ne_zero (mul_ne_zero hc.ne' hu)]
  have key : sin (c * u) / (c * u) * cos u / (sin u / u) =
      sin (c * u) * (cos u / sin u / c) := by
    rcases eq_or_ne (sin u) 0 with h | h
    · simp [h]
    · field_simp
  rw [key]; ring


lemma lim_reg {n k : ℕ} (hn1 : 1 ≤ n) (hnd : ¬ 2 * (k + 1) ∣ n) :
    Tendsto (fun x => sin x * g k x) (𝓝[≠] (Real.pi * n)) (𝓝 0) := by
  set c : ℝ := 2 * ((k : ℝ) + 1) with hcdef
  have hc : 0 < c := by positivity
  set x0 : ℝ := Real.pi * n with hx0
  have hx0ne : x0 ≠ 0 := by
    rw [hx0]
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos pi_pos this).ne'
  have hs : sin (x0 / c) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp h
    apply hnd
    have h2 : (j : ℝ) * c = n := by
      rw [hx0] at hj
      field_simp at hj
      nlinarith [pi_pos]
    have h3 : (j * (2 * ((k : ℤ) + 1)) : ℤ) = (n : ℤ) := by
      have : ((j * (2 * ((k : ℤ) + 1)) : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by
        push_cast; rw [← h2, hcdef]
      exact_mod_cast this
    have h4 : ((2 * (k + 1) : ℕ) : ℤ) ∣ (n : ℤ) := ⟨j, by push_cast; rw [← h3]; ring⟩
    exact Int.natCast_dvd_natCast.mp h4
  have hcont : ContinuousAt (fun x => sin x * g k x) x0 := by
    simp only [g, cot_eq_cos_div_sin]
    rw [← hcdef]
    apply continuous_sin.continuousAt.mul
    apply ContinuousAt.sub
    · apply ContinuousAt.div_const
      exact ContinuousAt.div (f := fun x => cos (x / c)) (g := fun x => sin (x / c))
        (by fun_prop) (by fun_prop) hs
    · exact continuousAt_const.div continuousAt_id hx0ne
  have := tendsto_nhdsWithin_of_tendsto_nhds (s := {x0}ᶜ) hcont.tendsto
  have hv : sin x0 = 0 := by rw [hx0, mul_comm, sin_nat_mul_pi]
  simp only [hv, zero_mul] at this
  exact this

lemma card_eq (n : ℕ) (hn1 : 1 ≤ n) :
    ∑ k ∈ range (2 * n), (if 2 * (k + 1) ∣ n then (1 : ℝ) else 0) =
      (((Nat.divisors n).filter Even).card : ℝ) := by
  rw [sum_boole]
  congr 1
  apply card_nbij (fun k => 2 * (k + 1))
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
    exact ⟨⟨hk.2, by omega⟩, ⟨k + 1, by ring⟩⟩
  · intro a _ b _ h
    simp only at h
    omega
  · intro d hd
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd
    obtain ⟨⟨hdn, _⟩, e, he⟩ := hd
    have hdle := Nat.le_of_dvd (by omega) hdn
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdn; omega
    refine ⟨e - 1, ?_, ?_⟩
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have : 2 * (e - 1 + 1) = d := by omega
      rw [this]; exact hdn
    · simp only; omega


lemma near_bound {n : ℕ} {x : ℝ} (hx : |x - Real.pi * n| < 1) :
    |x| ≤ 2 * (((2 * n : ℕ) : ℝ) + 1) := by
  have h1 : |x| ≤ |Real.pi * n| + 1 := by
    have := abs_sub_abs_le_abs_sub x (Real.pi * n); linarith
  rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.pi * n by positivity)] at h1
  have : Real.pi * n ≤ 4 * n := by
    have := pi_le_four
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  push_cast; linarith

lemma tendsto_f {n : ℕ} (hn1 : 1 ≤ n) :
    Tendsto (fun x => sin x * ∑' k : ℕ, g k x) (𝓝[≠] (Real.pi * n))
      (𝓝 (((Nat.divisors n).filter Even).card : ℝ)) := by
  set x0 : ℝ := Real.pi * n with hx0
  set N : ℕ := 2 * n with hN
  have hball : ∀ᶠ x in 𝓝 x0, |x - x0| < 1 := by
    filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
    rwa [Metric.mem_ball, dist_eq] at hx
  have hsplit : ∀ᶠ x in 𝓝 x0, sin x * ∑' k : ℕ, g k x =
      ∑ k ∈ range N, sin x * g k x + sin x * ∑' k : ℕ, g (k + N) x := by
    filter_upwards [hball] with x hx
    have hb := near_bound hx
    have hs : Summable (fun k => g (k + N) x) :=
      Summable.of_norm_bounded (summable_inv_sq.mul_left |x|) (fun k => by
        rw [norm_eq_abs]; exact g_tail_bound hb)
    have hs2 : Summable (fun k => g k x) := (summable_nat_add_iff (f := fun k => g k x) N).mp hs
    rw [← hs2.sum_add_tsum_nat_add N, mul_add, mul_sum]
  have hfin : Tendsto (fun x => ∑ k ∈ range N, sin x * g k x) (𝓝[≠] x0)
      (𝓝 (∑ k ∈ range N, (if 2 * (k + 1) ∣ n then (1 : ℝ) else 0))) := by
    apply tendsto_finsetSum
    intro k _
    by_cases h : 2 * (k + 1) ∣ n
    · obtain ⟨m, hm⟩ := h
      rw [if_pos ⟨m, hm⟩]
      exact lim_pole hn1 hm
    · rw [if_neg h]
      exact lim_reg hn1 h
  have htail : Tendsto (fun x => sin x * ∑' k : ℕ, g (k + N) x) (𝓝[≠] x0) (𝓝 0) := by
    set C := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
    apply squeeze_zero_norm' (a := fun x => |sin x| * (|x| * C))
    · filter_upwards [nhdsWithin_le_nhds hball] with x hx
      have hb := near_bound hx
      rw [norm_eq_abs, abs_mul]
      gcongr
      have := tsum_of_norm_bounded (summable_inv_sq.hasSum.mul_left |x|) (fun k => by
        rw [norm_eq_abs]; exact g_tail_bound (k := k) hb)
      rwa [norm_eq_abs] at this
    · have hc : Continuous (fun x => |sin x| * (|x| * C)) := by fun_prop
      have := hc.tendsto x0
      have hv : sin x0 = 0 := by rw [hx0, mul_comm, sin_nat_mul_pi]
      simp only [hv, abs_zero, zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have := hfin.add htail
  rw [card_eq n hn1, add_zero] at this
  exact this.congr' (EventuallyEq.symm (nhdsWithin_le_nhds hsplit))

lemma tendsto_scale {n : ℕ} : Tendsto (fun x : ℝ => Real.pi * x) (𝓝[≠] (n : ℝ))
    (𝓝[≠] (Real.pi * n)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto _)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro h
    apply hx
    exact mul_left_cancel₀ pi_ne_zero h

end OMA.P183063

theorem OMA.solution : type_of% @OMA.S_oeis_a183063.main := by
  intro n hn1
  exact (OMA.P183063.tendsto_f hn1).comp OMA.P183063.tendsto_scale
