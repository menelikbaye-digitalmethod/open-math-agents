import OMAStatements.S_oeis_a092687

import Mathlib

namespace CascadenceGrowth

open Finset

/-- The coefficients of the OEIS recurrence, with zero entries outside its summation range. -/
def weight (n k : ℕ) : ℕ := (n-k).choose k * 2^(n-2*k)

theorem weight_zero {n k : ℕ} (h : n < 2*k) : weight n k = 0 := by
  unfold weight
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

@[simp] theorem weight_left (n : ℕ) : weight n 0 = 2^n := by simp [weight]

theorem weight_step (n k : ℕ) :
    weight (n+2) (k+1) = 2 * weight (n+1) (k+1) + weight n k := by
  by_cases h : 2*k ≤ n
  · by_cases he : n = 2*k
    · subst n
      rw [weight_zero (show 2*k+1 < 2*(k+1) by omega), mul_zero, zero_add]
      simp [weight, show 2*k+2-(k+1)=k+1 by omega,
        show 2*k+2-2*(k+1)=0 by omega, show 2*k-k=k by omega]
    · unfold weight
      rw [show n+2-(k+1)=n-k+1 by omega, show n+1-(k+1)=n-k by omega,
        Nat.choose_succ_succ', show n+2-2*(k+1)=n-2*k by omega,
        show n-2*k=(n+1-2*(k+1))+1 by omega, pow_succ]
      ring
  · rw [weight_zero (show n+2 < 2*(k+1) by omega),
      weight_zero (show n+1 < 2*(k+1) by omega), weight_zero (show n < 2*k by omega)]

noncomputable def transform (s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (weight n k : ℝ)*s^k

theorem transform_range (s : ℝ) (n m : ℕ) (hm : n/2+1 ≤ m) :
    transform s n = ∑ k ∈ range m, (weight n k : ℝ)*s^k := by
  unfold transform
  have h (l : ℕ) (hl : n/2+1 ≤ l) :
      (∑ k ∈ range (n/2+1), (weight n k : ℝ)*s^k) =
        ∑ k ∈ range l, (weight n k : ℝ)*s^k := by
    apply sum_subset (range_mono hl)
    intro k _ hk
    have hnot : ¬ k < n/2+1 := fun h => hk (mem_range.mpr h)
    have hkn : n < 2*k := by omega
    simp [weight_zero hkn]
  exact (h (n+1) (by omega)).symm.trans (h m hm)

@[simp] theorem transform_zero (s : ℝ) : transform s 0 = 1 := by
  simp [transform]

@[simp] theorem transform_one (s : ℝ) : transform s 1 = 2 := by
  rw [transform_range s 1 1 (by decide)]
  norm_num

theorem transform_step (s : ℝ) (n : ℕ) :
    transform s (n+2) = 2*transform s (n+1) + s*transform s n := by
  rw [transform_range s (n+2) (n+3) (by omega),
    transform_range s (n+1) (n+3) (by omega), transform_range s n (n+2) (by omega),
    sum_range_succ' (n := n+2), sum_range_succ' (n := n+2)]
  simp only [weight_left, Nat.cast_pow, Nat.cast_ofNat, pow_zero, mul_one, weight_step,
    Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib, pow_succ, mul_add, Finset.mul_sum]
  simp only [mul_assoc, mul_comm]
  ring

end CascadenceGrowth

namespace CascadenceGrowth

open Finset Filter
open scoped Topology

/-- The recurrence given in OEIS A092687. -/
def a : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k : Fin ((n+1)/2+1), weight (n+1) k * a k
termination_by n => n
decreasing_by
  have := k.isLt
  omega

theorem a_recurrence (n : ℕ) (hn : 0 < n) :
    a n = ∑ k ∈ range (n/2+1), weight n k * a k := by
  rcases n with _ | n
  · omega
  · rw [a]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => weight (n+1) k * a k) ((n+1)/2+1)

theorem a_zero : a 0 = 1 := by rw [a]

theorem a_one : a 1 = 2 := by decide +kernel

theorem transform_bounds (n : ℕ) :
    (2/3 : ℝ)*3^n ≤ transform 3 n ∧ transform 3 n ≤ 3^n := by
  refine Nat.twoStepInduction ?_ ?_ ?_ n
  · norm_num
  · norm_num
  · intro i hi hi'
    obtain ⟨hl,h₁⟩ := hi
    obtain ⟨hl',h₂⟩ := hi'
    rw [transform_step]
    simp only [pow_succ] at hl' h₂ ⊢
    exact ⟨by linarith, by linarith⟩

theorem bounds (n : ℕ) : (3:ℝ)^n/((n:ℝ)+1) ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [a_zero]
    · norm_num [a_one]
    · have hn : 0 < n+2 := by omega
      have hRec := congrArg (fun t : ℕ => (t : ℝ)) (a_recurrence (n+2) hn)
      push_cast at hRec
      have hTrans := transform_range (3 : ℝ) (n+2) ((n+2)/2+1) le_rfl
      have hCast : (((n+2)/2 : ℕ) : ℝ) * 2 ≤ (n : ℝ)+2 := by
        exact_mod_cast (show (n+2)/2*2 ≤ n+2 by omega)
      have hden : (((n+2)/2 : ℕ) : ℝ)+1 ≤ (2/3)*(((n+2 : ℕ) : ℝ)+1) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      constructor
      · have hle :
            (3:ℝ)^(n+2)/(((n+2 : ℕ) : ℝ)+1) ≤
              ((2/3)*3^(n+2))/((((n+2)/2 : ℕ) : ℝ)+1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          calc
            _ ≤ (3:ℝ)^(n+2)*((2/3)*(((n+2 : ℕ) : ℝ)+1)) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
            _ = _ := by ring
        refine hle.trans ((div_le_div_of_nonneg_right (transform_bounds (n+2)).1 (by positivity)).trans ?_)
        rw [hTrans, hRec, Finset.sum_div]
        apply sum_le_sum
        intro k hk
        have hkn : k ≤ (n+2)/2 := by have := mem_range.mp hk; omega
        have hks : k < n+2 := by omega
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans (ih k hks).1
        exact add_le_add_left (Nat.cast_le.mpr hkn) 1
      · rw [hRec]
        refine (sum_le_sum (fun k hk => ?_)).trans (hTrans ▸ (transform_bounds (n+2)).2)
        have hks : k < n+2 := by have := mem_range.mp hk; omega
        exact mul_le_mul_of_nonneg_left (ih k hks).2 (Nat.cast_nonneg _)

theorem nth_root_limit : Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ)/n)) atTop (𝓝 3) := by
  have hp (n : ℕ) (hn : 0 < n) : ((3:ℝ)^n)^((1:ℝ)/n) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (n:ℝ)*(1/n) = 1 by field_simp, Real.rpow_one]
  have htop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((1:ℝ)/n)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add (1:ℝ) 1 (-1) (by norm_num)).comp htop
    simpa [Function.comp_def] using h
  have hl : Tendsto (fun n : ℕ => 3/(((n:ℝ)+1)^((1:ℝ)/n))) atTop (𝓝 3) := by
    have h := (tendsto_const_nhds (x := (3:ℝ))).div hb one_ne_zero
    change Tendsto (fun n : ℕ => 3/(((n:ℝ)+1)^((1:ℝ)/n))) atTop (𝓝 ((3:ℝ)/1)) at h
    rwa [div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn, ← Real.div_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (bounds n).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn]
    exact Real.rpow_le_rpow (by positivity) (bounds n).2 (by positivity)


end CascadenceGrowth

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main := by
  intro a hzero hrec
  have he : a = CascadenceGrowth.a := by
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · rw [hn, hzero, CascadenceGrowth.a_zero]
      · have hn' : 0 < n := Nat.pos_of_ne_zero hn
        rw [hrec n hn', CascadenceGrowth.a_recurrence n hn']
        apply sum_congr rfl
        intro k hk
        have hkn : k < n := by have := mem_range.mp hk; omega
        rw [ih k hkn]
        rfl
  rw [he]
  exact CascadenceGrowth.nth_root_limit
