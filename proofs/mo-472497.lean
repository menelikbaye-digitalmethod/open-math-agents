import OMAStatements.S_mo_472497
import Mathlib
open OMA.S_mo_472497 Filter Topology
private lemma off (hi : ℝ → ℝ) (h : ∀ k, |k| ≤ 1/2 ∨ 2 ≤ |k| → hi k = 0) {n j : ℕ} (hn : n ≠ j) : hi ((2:ℝ)^n / 2^j) = 0 := by
  apply h
  rw [abs_of_pos (by positivity)]
  rcases lt_or_gt_of_ne hn with hl|hl
  · left
    apply (div_le_iff₀ (by positivity)).2
    have hh : (2:ℝ)^(n+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hl
    rw [pow_succ] at hh; linarith
  · right
    apply (le_div_iff₀ (by positivity)).2
    have hh : (2:ℝ)^(j+1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) hl
    rw [pow_succ] at hh; linarith
private def K (n : ℕ) : ℤ := 2^n
private lemma castK (n : ℕ) : (K n : ℝ) = 2^n := by simp [K]
private lemma bn (hi : ℝ → ℝ) (h : ∀ k, |k| ≤ 1/2 ∨ 2 ≤ |k| → hi k = 0) (h1 : hi 1 = 1) (a : ℤ → ℂ) (ha : ∀ k, k ∉ Set.range K → a k = 0) (j : ℕ) (x : UnitAddCircle) : ‖block (fun k => hi (k / 2^j)) a x‖ = ‖a (K j)‖ := by
  unfold block
  rw [tsum_eq_single (K j)]
  · simp only [castK, div_self (by positivity : (2:ℝ)^j ≠ 0), h1, Complex.ofReal_one, one_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  · intro k hk
    by_cases hm : k ∈ Set.range K
    · obtain ⟨n,rfl⟩ := hm
      simp only [castK, off hi h (show n ≠ j from fun e => hk (congrArg K e)), Complex.ofReal_zero, zero_mul]
    · simp [ha k hm]
theorem OMA.solution : type_of% @OMA.S_mo_472497.main := by
  classical
  intro α hα _ lo hi _ _ hl hh hp
  have low (n : ℕ) : lo (K n) = 0 := hl _ (by rw [castK, abs_of_pos (by positivity)]; exact one_le_pow₀ (by norm_num))
  have h1 := hp ((2:ℝ)^0)
  rw [← castK, low, zero_add, castK, tsum_eq_single 0 (fun n hn => off hi hh (Ne.symm hn))] at h1
  simp only [pow_zero, div_one] at h1
  let a : ℤ → ℂ := fun k => if k ∈ Set.range K then (((k:ℝ)^α)⁻¹ : ℝ) else 0
  have outside (k) (hk : k ∉ Set.range K) : a k = 0 := by simp only [a,if_neg hk]
  have atK (n) : a (K n) = ((((2:ℝ)^n)^α)⁻¹ : ℝ) := by simp only [a, if_pos (Set.mem_range_self n), castK]
  have ap (n : ℕ) : 0 < ((2:ℝ)^n)^α := by positivity
  have an (n) : ‖a (K n)‖ = (((2:ℝ)^n)^α)⁻¹ := by rw [atK, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ap n))]
  refine ⟨⟨a, 1, 0, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k; by_cases hk : k ∈ Set.range K
    · obtain ⟨n,rfl⟩ := hk
      simpa only [an,pow_zero,one_mul] using (inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)) hα.le))
    · simp [outside k hk]
  · intro x; have hz (k : ℤ) : (lo k : ℂ) * a k * fourier k x = 0 := by
                 by_cases hk : k ∈ Set.range K
                 · obtain ⟨n,rfl⟩ := hk; simp [low]
                 · simp [outside k hk]
    simp only [block, hz, tsum_zero, norm_zero,zero_le_one]
  · intro j x; rw [bn hi hh h1 a outside, an, mul_inv_cancel₀ (ap j).ne']
  · intro hc
    let t := fun j : ℕ => ((1/4:ℝ)^j)
    have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), Eventually.of_forall (fun j => show 0 < (1/4:ℝ)^j by positivity)⟩
    have he := Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num)
    obtain ⟨j,hj⟩ := (ht.eventually (hc ((1-Real.exp (-1))/2) (by linarith))).exists
    have hb := hj.2 j 0
    change ((2:ℝ)^j)^α * ‖block _ (heat (t j) a - a) 0‖ ≤ _ at hb
    rw [bn hi hh h1 _ (fun k hk => by simp only [Pi.sub_apply,heat,outside k hk,mul_zero,sub_zero])] at hb
    have htj : -(t j) * (K j : ℝ)^2 = -1 := by
      rw [castK, neg_mul, ← pow_mul, Nat.mul_comm, pow_mul]; dsimp [t]; rw [← mul_pow]; norm_num
    simp only [Pi.sub_apply, heat, htj] at hb
    rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr he), an] at hb
    have hcancel := mul_inv_cancel₀ (ap j).ne'
    nlinarith
