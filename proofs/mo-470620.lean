import OMAStatements.S_mo_470620
import Mathlib

open OMA.S_mo_470620

open Finset Filter

/-- The counterexample: `a n = 1` on the blocks `[256^k, 4 * 256^k)`, and `0` elsewhere. -/
def blk470620 (n : ℕ) : ℝ := if ∃ k < n + 1, 256 ^ k ≤ n ∧ n < 4 * 256 ^ k then 1 else 0

lemma blk_nonneg_470620 (n : ℕ) : 0 ≤ blk470620 n := by
  unfold blk470620; split_ifs <;> norm_num

lemma blk_le_one_470620 (n : ℕ) : blk470620 n ≤ 1 := by
  unfold blk470620; split_ifs <;> norm_num

lemma lt_pow_470620 (k : ℕ) : k < 256 ^ k := Nat.lt_pow_self (by norm_num)

lemma blk_eq_one_470620 (k n : ℕ) (h1 : 256 ^ k ≤ n) (h2 : n < 4 * 256 ^ k) : blk470620 n = 1 := by
  unfold blk470620
  rw [if_pos ⟨k, by have := lt_pow_470620 k; omega, h1, h2⟩]

/-- Lower bound for the Cesaro means along `n = 4 * 256^k - 1`. -/
lemma cesaro_big_470620 (k : ℕ) : (3 : ℝ) / 4 ≤ cesaroMean blk470620 (4 * 256 ^ k - 1) := by
  unfold cesaroMean
  have hp : 1 ≤ 256 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hsub : Ico (256 ^ k) (4 * 256 ^ k) ⊆ Icc 1 (4 * 256 ^ k - 1) := by
    intro m hm; simp only [mem_Ico, mem_Icc] at hm ⊢; omega
  have h1 : ((3 * 256 ^ k : ℕ) : ℝ) ≤ ∑ i ∈ Icc 1 (4 * 256 ^ k - 1), blk470620 i := by
    calc ((3 * 256 ^ k : ℕ) : ℝ) = ∑ i ∈ Ico (256 ^ k) (4 * 256 ^ k), (1 : ℝ) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; congr 1; omega
      _ = ∑ i ∈ Ico (256 ^ k) (4 * 256 ^ k), blk470620 i := by
          apply sum_congr rfl; intro m hm; simp only [mem_Ico] at hm
          rw [blk_eq_one_470620 k m hm.1 hm.2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => blk_nonneg_470620 i)
  have hpos : (0 : ℝ) < ((4 * 256 ^ k - 1 : ℕ) : ℝ) := by
    have : 0 < 4 * 256 ^ k - 1 := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hpos]
  have hc : ((4 * 256 ^ k - 1 : ℕ) : ℝ) = 4 * (256 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc]; push_cast at h1
  linarith

lemma cesaro_le_one_470620 (n : ℕ) : cesaroMean blk470620 n ≤ 1 := by
  unfold cesaroMean
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [div_le_one (by exact_mod_cast h)]
    calc ∑ i ∈ Icc 1 n, blk470620 i ≤ ∑ i ∈ Icc 1 n, (1 : ℝ) := sum_le_sum (fun i _ => blk_le_one_470620 i)
      _ = n := by simp

lemma limsup_cesaro_470620 : (3 : ℝ) / 4 ≤ limsup (cesaroMean blk470620) atTop := by
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro n0
    refine ⟨4 * 256 ^ n0 - 1, ?_, cesaro_big_470620 n0⟩
    have := lt_pow_470620 n0; omega
  · exact ⟨1, eventually_map.mpr (Eventually.of_forall cesaro_le_one_470620)⟩

lemma phi_le_470620 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : v - v ^ 4 ≤ 12 / 25 := by
  nlinarith [sq_nonneg (v - 63 / 100), sq_nonneg (v ^ 2 - 2 / 5), mul_nonneg h0 (sq_nonneg (v - 63 / 100)),
    mul_nonneg h0 h0, sq_nonneg (v ^ 2 - 63 / 100 * v)]

lemma phi_le_lin_470620 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : v - v ^ 4 ≤ 4 * (1 - v) := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (sub_nonneg.mpr h1) h0,
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 h0), mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (mul_nonneg h0 h0) h0)]

lemma bern_470620 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : 256 * v ^ 256 * (1 - v) ≤ 1 - v ^ 256 := by
  have hg := geom_sum_mul v 256
  have hs : 256 * v ^ 256 ≤ ∑ i ∈ range 256, v ^ i := by
    calc 256 * v ^ 256 = ∑ i ∈ range 256, v ^ 256 := by simp
      _ ≤ ∑ i ∈ range 256, v ^ i := by
          apply sum_le_sum; intro i hi; simp only [mem_range] at hi
          exact pow_le_pow_of_le_one h0 h1 hi.le
  have e : 1 - v ^ 256 = (∑ i ∈ range 256, v ^ i) * (1 - v) := by linarith
  rw [e]
  exact mul_le_mul_of_nonneg_right hs (by linarith)

/-- The block sum: for `u k = x^(256^k)` the terms are `u k - u k ^ 4`, and their sum is at most `5/8`. -/
lemma tsum_core_470620 (u : ℕ → ℝ) (u0 : ∀ k, 0 ≤ u k) (u1 : ∀ k, u k ≤ 1)
    (usucc : ∀ k, u (k + 1) = u k ^ 256) (hex : ∃ k, u k < 31 / 32) :
    Summable (fun k : ℕ => u k - u k ^ 4) ∧ ∑' k : ℕ, (u k - u k ^ 4) ≤ 5 / 8 := by
  have T0 : ∀ k, 0 ≤ u k - u k ^ 4 := fun k => by
    have := pow_le_pow_of_le_one (u0 k) (u1 k) (show 1 ≤ 4 by norm_num); simp at this; linarith
  classical
  set j := Nat.find hex with hj
  have hjlt : u j < 31 / 32 := Nat.find_spec hex
  have hjmin : ∀ k < j, 31 / 32 ≤ u k := fun k hk => not_lt.mp (Nat.find_min hex hk)
  set e0 : ℝ := (31 / 32) ^ 256 with he0
  have he0b : e0 ≤ 1 / 1000 := by rw [he0]; norm_num
  have he00 : 0 ≤ e0 := by positivity
  have he01 : e0 < 1 := lt_of_le_of_lt he0b (by norm_num)
  have uj : ∀ i, u (j + i) = u j ^ (256 ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [← add_assoc, usucc, ih, ← pow_mul, pow_succ]
  -- tail terms
  have tail : ∀ i, u (i + (j + 1)) ≤ e0 ^ (i + 1) := by
    intro i
    have h1 : u (i + (j + 1)) = u j ^ (256 ^ (i + 1)) := by
      rw [← uj]; congr 1; ring
    rw [h1]
    have hpow : 256 * (i + 1) ≤ 256 ^ (i + 1) := by
      rw [pow_succ]; have := lt_pow_470620 i; nlinarith
    calc u j ^ (256 ^ (i + 1)) ≤ (31 / 32 : ℝ) ^ (256 ^ (i + 1)) :=
          pow_le_pow_left₀ (u0 j) hjlt.le _
      _ ≤ (31 / 32 : ℝ) ^ (256 * (i + 1)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
      _ = e0 ^ (i + 1) := by rw [he0, ← pow_mul]
  have Ttail : ∀ i, u (i + (j + 1)) - u (i + (j + 1)) ^ 4 ≤ e0 ^ (i + 1) := fun i => by
    have := tail i; have := pow_nonneg (u0 (i + (j + 1))) 4; linarith
  have sgeo : Summable (fun i : ℕ => e0 ^ (i + 1)) := by
    have := summable_geometric_of_lt_one he00 he01
    simpa [pow_succ] using this.mul_right e0
  have sumT : Summable (fun k => u k - u k ^ 4) := by
    rw [← summable_nat_add_iff (f := fun k => u k - u k ^ 4) (j + 1)]
    exact Summable.of_nonneg_of_le (fun i => T0 _) Ttail sgeo
  refine ⟨sumT, ?_⟩
  -- head terms
  have head : ∀ d, d < j → 1 - u (j - 1 - d) ≤ 1 / 32 * (1 / 248) ^ d := by
    intro d
    induction d with
    | zero => intro hd; have := hjmin (j - 1) (by omega); simp only [Nat.sub_zero, pow_zero]; linarith
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hk : j - 1 - d = (j - 1 - (d + 1)) + 1 := by omega
      rw [hk, usucc] at ih'
      have hge : 31 / 32 ≤ u (j - 1 - (d + 1)) ^ 256 := by
        rw [← usucc, ← hk]; exact hjmin _ (by omega)
      have hb := bern_470620 (u (j - 1 - (d + 1))) (u0 _) (u1 _)
      have h248 : 248 * (1 - u (j - 1 - (d + 1))) ≤ 1 - u (j - 1 - (d + 1)) ^ 256 := by
        have : 0 ≤ 1 - u (j - 1 - (d + 1)) := by linarith [u1 (j - 1 - (d + 1))]
        nlinarith
      rw [pow_succ]
      nlinarith
  have hhead : ∑ k ∈ range j, (u k - u k ^ 4) ≤ 1 / 8 * (248 / 247) := by
    calc ∑ k ∈ range j, (u k - u k ^ 4) ≤ ∑ k ∈ range j, 4 * (1 - u k) :=
          sum_le_sum (fun k _ => phi_le_lin_470620 _ (u0 k) (u1 k))
      _ = ∑ d ∈ range j, 4 * (1 - u (j - 1 - d)) := (sum_range_reflect _ j).symm
      _ ≤ ∑ d ∈ range j, 1 / 8 * (1 / 248 : ℝ) ^ d := by
          apply sum_le_sum; intro d hd; simp only [mem_range] at hd
          have := head d hd; linarith
      _ = 1 / 8 * ∑ d ∈ range j, (1 / 248 : ℝ) ^ d := by rw [mul_sum]
      _ ≤ 1 / 8 * (248 / 247) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hs := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 248 by norm_num) (by norm_num)
          calc ∑ d ∈ range j, (1 / 248 : ℝ) ^ d ≤ ∑' d, (1 / 248 : ℝ) ^ d :=
                hs.sum_le_tsum _ (fun i _ => by positivity)
            _ = 248 / 247 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htail : ∑' i, (u (i + (j + 1)) - u (i + (j + 1)) ^ 4) ≤ 1 / 999 := by
    calc ∑' i, (u (i + (j + 1)) - u (i + (j + 1)) ^ 4) ≤ ∑' i, e0 ^ (i + 1) :=
          Summable.tsum_le_tsum Ttail ((summable_nat_add_iff (f := fun k => u k - u k ^ 4) (j + 1)).mpr sumT) sgeo
      _ = e0 / (1 - e0) := by
          rw [show (fun i : ℕ => e0 ^ (i + 1)) = fun i => e0 * e0 ^ i by ext i; ring, tsum_mul_left,
            tsum_geometric_of_lt_one he00 he01]; ring
      _ ≤ 1 / 999 := by
          rw [div_le_iff₀ (by linarith)]; linarith
  have split1 := sumT.sum_add_tsum_nat_add j
  have split2 := ((summable_nat_add_iff (f := fun k => u k - u k ^ 4) j).mpr sumT).tsum_eq_zero_add
  have hmid := phi_le_470620 (u j) (u0 j) (u1 j)
  have e2 : (∑' i, (u (i + 1 + j) - u (i + 1 + j) ^ 4)) = ∑' i, (u (i + (j + 1)) - u (i + (j + 1)) ^ 4) := by
    congr 1; ext i; rw [show i + 1 + j = i + (j + 1) by ring]
  simp only [zero_add] at split2
  rw [e2] at split2
  rw [← split1, split2]
  have h31 : (1 : ℝ) / 8 * (248 / 247) = 31 / 247 := by norm_num
  linarith

lemma abel_nonneg_470620 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ abelMean blk470620 x := by
  unfold abelMean
  exact mul_nonneg (by linarith)
    (tsum_nonneg fun n => mul_nonneg (blk_nonneg_470620 _) (pow_nonneg hx0.le _))

lemma abel_le_470620 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : abelMean blk470620 x ≤ 5 / 8 := by
  obtain ⟨hs, hb⟩ := tsum_core_470620 (fun k => x ^ (256 ^ k)) (fun k => by positivity)
    (fun k => pow_le_one₀ hx0.le hx1.le) (fun k => by rw [pow_succ, pow_mul])
    (by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 31 / 32 by norm_num) hx1
      exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one hx0.le hx1.le (lt_pow_470620 n).le) hn⟩)
  set S := ∑' k : ℕ, (x ^ (256 ^ k) - (x ^ (256 ^ k)) ^ 4) with hS
  have h1x : 0 < 1 - x := by linarith
  have blockeq : ∀ k : ℕ, ∑ m ∈ Ico (256 ^ k) (4 * 256 ^ k), x ^ m =
      (x ^ (256 ^ k) - (x ^ (256 ^ k)) ^ 4) / (1 - x) := by
    intro k
    rw [geom_sum_Ico hx1.ne (by omega), show x ^ (4 * 256 ^ k) = (x ^ (256 ^ k)) ^ 4 by
      rw [← pow_mul, mul_comm], div_eq_div_iff (sub_ne_zero.mpr hx1.ne) h1x.ne']
    ring
  have key : ∀ M, ∑ n ∈ range M, blk470620 (n + 1) * x ^ (n + 1) ≤ S / (1 - x) := by
    intro M
    have e1 : ∑ n ∈ range M, blk470620 (n + 1) * x ^ (n + 1) =
        ∑ m ∈ Ico 1 (M + 1), blk470620 m * x ^ m := by
      rw [sum_Ico_eq_sum_range, show M + 1 - 1 = M by omega]
      apply sum_congr rfl; intro n _; rw [add_comm 1 n]
    rw [e1]
    calc ∑ m ∈ Ico 1 (M + 1), blk470620 m * x ^ m
        ≤ ∑ m ∈ Ico 1 (M + 1), ∑ k ∈ range M,
            (if 256 ^ k ≤ m ∧ m < 4 * 256 ^ k then x ^ m else 0) := by
          apply sum_le_sum; intro m hm; simp only [mem_Ico] at hm
          have hnn : ∀ k ∈ range M, 0 ≤ (if 256 ^ k ≤ m ∧ m < 4 * 256 ^ k then x ^ m else 0) :=
            fun k _ => by split_ifs <;> positivity
          unfold blk470620
          split_ifs with h
          · obtain ⟨k, _, h1, h2⟩ := h
            have hkM : k ∈ range M := by
              rw [mem_range]; have := lt_pow_470620 k; omega
            have := single_le_sum hnn hkM
            rw [if_pos ⟨h1, h2⟩] at this
            linarith
          · rw [zero_mul]; exact sum_nonneg hnn
      _ = ∑ k ∈ range M, ∑ m ∈ Ico 1 (M + 1),
            (if 256 ^ k ≤ m ∧ m < 4 * 256 ^ k then x ^ m else 0) := sum_comm
      _ ≤ ∑ k ∈ range M, ∑ m ∈ Ico (256 ^ k) (4 * 256 ^ k), x ^ m := by
          apply sum_le_sum; intro k _
          rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [mem_filter] at hm
            exact mem_Ico.mpr hm.2
          · intro m _ _; positivity
      _ = (∑ k ∈ range M, (x ^ (256 ^ k) - (x ^ (256 ^ k)) ^ 4)) / (1 - x) := by
          rw [sum_div]; exact sum_congr rfl (fun k _ => blockeq k)
      _ ≤ S / (1 - x) := by
          apply div_le_div_of_nonneg_right _ h1x.le
          exact hs.sum_le_tsum _ (fun k _ => by
            have := pow_le_pow_of_le_one (show (0:ℝ) ≤ x ^ (256 ^ k) by positivity)
              (pow_le_one₀ hx0.le hx1.le) (show 1 ≤ 4 by norm_num)
            simp at this; linarith)
  have ht : ∑' n : ℕ, blk470620 (n + 1) * x ^ (n + 1) ≤ S / (1 - x) :=
    Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (blk_nonneg_470620 _) (pow_nonneg hx0.le _)) key
  unfold abelMean
  calc (1 - x) * ∑' n : ℕ, blk470620 (n + 1) * x ^ (n + 1) ≤ (1 - x) * (S / (1 - x)) :=
        mul_le_mul_of_nonneg_left ht h1x.le
    _ = S := by field_simp
    _ ≤ 5 / 8 := hb

/-- Disproof.  For the bounded sequence `a = 1` on the blocks `[256^k, 4 * 256^k)` and `0`
elsewhere, the Cesaro means satisfy `σ_(4 * 256^k - 1) ≥ 3/4`, so `limsup σ_n ≥ 3/4`, while
the Abel means satisfy `(1 - x) f(x) = ∑_k (x^(256^k) - x^(4 * 256^k)) ≤ 5/8` for all
`0 < x < 1`, so `limsup_(x → 1-) (1 - x) f(x) ≤ 5/8`.  Hence `β ≤ b` fails.  (In fact the Abel
mean is always an average of Cesaro means, so `α ≤ a ≤ b ≤ β` always holds, and the asked
inequalities can only hold when `a = α` and `b = β`.) -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470620.main) := by
  intro h
  obtain ⟨_, _, h3⟩ := h blk470620 1
    (fun n _ => ⟨by linarith [blk_nonneg_470620 n], blk_le_one_470620 n⟩)
  have hev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hA : limsup (abelMean blk470620) (nhdsWithin 1 (Set.Iio 1)) ≤ 5 / 8 := by
    apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_eventually_le _ (x := 0)
        (hev.mono fun x hx => abel_nonneg_470620 x hx.1 hx.2)
    · exact hev.mono fun x hx => abel_le_470620 x hx.1 hx.2
  have := limsup_cesaro_470620
  linarith
