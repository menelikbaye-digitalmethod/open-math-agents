import OMAStatements.S_oeis_a006487
import Mathlib

namespace OMA.R_oeis_a006487_R1

open OMA.S_oeis_a006487 Filter Real
open scoped Topology

/-- The indices of unusually large normalized jumps have finite harmonic mass. -/
def H1 : Prop :=
  let u := fun n : ℕ => Real.logb 2 ((greedyDenom (n+1) : ℝ)/2) / 2^(n+1)
  Summable (fun n : ℕ => if (3/4 : ℝ)^n < u (n+1)-u n then 1/(n+1 : ℝ) else 0)

/-- An upper bound on the magnitudes of the exceptional jumps. -/
def H2 : Prop :=
  let u := fun n : ℕ => Real.logb 2 ((greedyDenom (n+1) : ℝ)/2) / 2^(n+1)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (3/4 : ℝ)^n < u (n+1)-u n → u (n+1)-u n ≤ C/(n+1 : ℝ)

lemma remainder_step (n : ℕ) : remainder (n+1) = remainder n - 1/(greedyDenom n : ℝ) := rfl

lemma remainder_good (n : ℕ) : 0<remainder n ∧ Irrational (remainder n) := by
  induction n with
  | zero => exact ⟨by change 0<Real.sqrt 2; positivity,irrational_sqrt_two⟩
  | succ n ih =>
    have inv : 0<1/remainder n := one_div_pos.mpr ih.1
    have irr : Irrational (1/remainder n) := by simpa [one_div] using ih.2.inv
    have lt : 1/remainder n < (greedyDenom n : ℝ) :=
      lt_of_le_of_ne (Nat.le_ceil _) (irr.ne_nat _)
    rw [remainder_step]
    refine ⟨sub_pos.mpr ((one_div_lt ih.1 (inv.trans lt)).mp lt), ?_⟩
    simpa using ih.2.sub_ratCast (1/(greedyDenom n : ℚ))

lemma greedy_growth (n : ℕ) : (greedyDenom n : ℝ)*(greedyDenom n-1 : ℝ) <
    (greedyDenom (n+1) : ℝ) := by
  let a : ℝ := greedyDenom n
  have hr := (remainder_good n).1
  have hs := (remainder_good (n+1)).1
  have ha : 0<a := (one_div_pos.mpr hr).trans_le (Nat.le_ceil _)
  have hu : a<1/remainder n+1 := Nat.ceil_lt_add_one (one_div_pos.mpr hr).le
  have h : (a-1)*remainder n<1 := (lt_div_iff₀ hr).mp (by linarith)
  have hmul : a*(a-1)*remainder (n+1)<1 := by
    rw [remainder_step]
    change a*(a-1)*(remainder n-1/a)<1
    have cancel : a*(a-1)*(1/a)=a-1 := by field_simp
    rw [mul_sub,cancel]
    nlinarith only [mul_lt_mul_of_pos_left h ha]
  exact ((lt_div_iff₀ hs).mpr hmul).trans_le (Nat.le_ceil _)

lemma tail_three (n : ℕ) : 3 ≤ greedyDenom (n+1) := by
  induction n with
  | zero =>
    have h0 : greedyDenom 0=1 := by
      unfold greedyDenom
      apply (Nat.ceil_eq_iff (by decide)).mpr
      simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one,remainder]
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    apply Nat.lt_ceil.mpr
    rw [remainder_step,h0]
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one,remainder]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have ht := Real.sqrt_nonneg 2
    apply (lt_div_iff₀ (by norm_num; nlinarith)).mpr
    norm_num
    nlinarith
  | succ n ih =>
    have h := greedy_growth (n+1)
    have hi : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast ih
    have hb : (3:ℝ)≤greedyDenom (n+1+1) := by nlinarith [sq_nonneg ((greedyDenom (n+1):ℝ)-3)]
    exact_mod_cast hb

lemma normalized_mono :
    Monotone (fun n : ℕ => Real.logb 2 ((greedyDenom (n+1):ℝ)/2) / 2^(n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  let a : ℝ := greedyDenom (n+1)
  let b : ℝ := greedyDenom (n+1+1)
  have ha : 3≤a := by dsimp [a]; exact_mod_cast tail_three n
  have grow : a*(a-1)<b := greedy_growth (n+1)
  have bound : (a/2)^2≤b/2 := by nlinarith [mul_nonneg (by linarith : 0≤a) (by linarith : 0≤a-2)]
  have logBound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<(a/2)^2) bound
  rw [Real.logb_pow] at logBound
  change Real.logb 2 (a/2) / 2^(n+1) ≤ Real.logb 2 (b/2) / 2^(n+1+1)
  rw [pow_succ (2:ℝ) (n+1)]
  field_simp
  nlinarith

lemma limit_from_jumps (u : ℕ → ℝ) (mono : Monotone u) (pos : 0<u 0)
    (rare : Summable (fun n : ℕ => if (3/4:ℝ)^n<u (n+1)-u n then 1/(n+1:ℝ) else 0))
    {C : ℝ} (hC : 0≤C)
    (cap : ∀ n : ℕ, (3/4:ℝ)^n<u (n+1)-u n → u (n+1)-u n≤C/(n+1:ℝ)) :
    ∃ L : ℝ, 0<L ∧ Tendsto u atTop (𝓝 L) := by
  let d := fun n => u (n+1)-u n
  have hn (n : ℕ) : 0≤d n := sub_nonneg.mpr (mono (Nat.le_succ n))
  have geo := summable_geometric_of_lt_one (by norm_num : 0≤(3/4:ℝ)) (by norm_num)
  have summ : Summable d := by
    apply Summable.of_nonneg_of_le hn _ (geo.add (rare.mul_left C))
    intro n
    change d n ≤ (3/4:ℝ)^n + C*(if (3/4:ℝ)^n<u (n+1)-u n then 1/(n+1:ℝ) else 0)
    split_ifs with h
    · have := cap n h
      dsimp [d]
      rw [mul_one_div]
      linarith [show 0≤(3/4:ℝ)^n by positivity]
    · simpa only [mul_zero,add_zero,d] using le_of_not_gt h
  refine ⟨u 0 + ∑' n, d n, add_pos_of_pos_of_nonneg pos (tsum_nonneg hn), ?_⟩
  have lim := tendsto_const_nhds (x := u 0) |>.add summ.hasSum.tendsto_sum_nat
  apply lim.congr
  intro n
  change u 0 + ∑ i ∈ Finset.range n, (u (i+1)-u i) = u n
  rw [Finset.sum_range_sub]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006487.main := by
  intro rare cap
  let u := fun n : ℕ => Real.logb 2 ((greedyDenom (n+1):ℝ)/2) / 2^(n+1)
  have start : 0<u 0 := by
    have h : (3:ℝ)≤greedyDenom (0+1) := by exact_mod_cast tail_three 0
    apply div_pos (Real.logb_pos (by norm_num) (by linarith)) (by positivity)
  obtain ⟨C,hC,bound⟩ := cap
  obtain ⟨L,hL,lim⟩ := limit_from_jumps u normalized_mono start rare hC bound
  have decay : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have scaled : Tendsto (fun n : ℕ => Real.logb 2 (greedyDenom (n+1):ℝ)/2^(n+1)) atTop (𝓝 L) := by
    have h := lim.add decay
    rw [add_zero] at h
    apply h.congr
    intro n
    have big : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast tail_three n
    dsimp [u]
    rw [Real.logb_div (by linarith) (by norm_num),Real.logb_self_eq_one (by norm_num),div_pow,one_pow]
    ring
  refine ⟨Real.logb 2 L,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  apply ((Real.continuousAt_logb (b:=2) hL.ne').tendsto.comp scaled).congr
  intro n
  have big : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast tail_three n
  change Real.logb 2 (Real.logb 2 (greedyDenom (n+1):ℝ)/2^(n+1)) = _
  rw [Real.logb_div (Real.logb_pos (by norm_num) (by linarith)).ne' (by positivity),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

end OMA.R_oeis_a006487_R1
