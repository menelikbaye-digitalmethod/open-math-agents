import OMAStatements.S_mo_316721
import Mathlib
open OMA.S_mo_316721 Set

theorem OMA.solution : type_of% @OMA.S_mo_316721.main := by
 intro n hn
 let k : ℝ := 64*n+1
 refine ⟨21*Real.exp k,k,by positivity,by dsimp [k]; positivity,?_⟩
 intro T w hT _ hc hneg hbd h15
 have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
 have z0 : (0:E n) ∈ Metric.ball 0 1 := by simp
 have ha0 := le_ciSup hbd (⟨0,z0⟩ : Metric.ball (0:E n) 1)
 have ha : 1 ≤ A w := le_trans (by apply Real.one_le_sqrt.mpr; nlinarith [sq_nonneg ‖fderiv ℝ (w 0) (0:E n)‖]) ha0
 have h16 : ∀ b > 0, ∀ t ∈ Icc 0 T, (Real.exp (64*n*b^2 * max (w t 0 / (2*b)+1) 0)-1)*S_mo_316721.slope w t 0 ≤ Real.exp (64*n*b^2)*(A w+4+16*b) := by
   intro b hb t ht
   have hs : (⨆ z : Metric.closedBall (0 : E n) 1, eta w b 0 z * S_mo_316721.slope w 0 z) ≤ Real.exp (64*n*b^2)*A w := by
    letI : Nonempty (Metric.closedBall (0:E n) 1) := ⟨⟨0,by simp⟩⟩
    apply ciSup_le
    intro z
    have hz := z.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hw := div_nonpos_of_nonpos_of_nonneg (hneg 0 ht0 z hz).le (by positivity : 0 ≤ 2*b)
    by_cases hi : ‖(z:E n)‖ < 1
    · apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.exp_pos _).le
      · unfold eta
        apply le_trans (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1))
        apply Real.exp_le_exp.mpr
        exact (mul_le_of_le_one_right (by positivity) (max_le (by linarith [sq_nonneg ‖(z:E n)‖]) (by norm_num)))
      · exact le_ciSup hbd (⟨z,by simpa using hi⟩ : Metric.ball (0:E n) 1)
    · have he : ‖(z:E n)‖ = 1 := le_antisymm hz (le_of_not_gt hi)
      have hm : w 0 z / (2*b)+1-‖(z:E n)‖^2 ≤ 0 := by rw [he]; linarith
      simp only [eta,max_eq_right hm,mul_zero,Real.exp_zero,sub_self,zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
   have h := h15 b hb t ht 0 (by simp)
   simp only [eta,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h hs
   linarith
 refine ⟨h16,?_⟩
 intro t ht
 let b := max 1 (B w T)
 have hb : 1 ≤ b := le_max_left ..
 have hp : 0 < b := by linarith
 have hbdd : BddAbove (range (fun s : Icc 0 T => -w s 0)) := (isCompact_range ((hc 0).neg.comp continuous_subtype_val)).bddAbove
 have hB : -w t 0 ≤ B w T := le_ciSup hbdd ⟨t,ht⟩
 have hw : -w t 0 ≤ b := hB.trans (le_max_right ..)
 have hm : 1/2 ≤ max (w t 0/(2*b)+1) 0 := by
   apply le_trans _ (le_max_left ..)
   have hh : -(1/2:ℝ) ≤ w t 0/(2*b) := (le_div_iff₀ (by positivity)).2 (by linarith)
   linarith
 have hb2 : 1 ≤ b^2 := by nlinarith [sq_nonneg (b-1)]
 have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
 have hcoef : 1 ≤ Real.exp (64*n*b^2 * max (w t 0/(2*b)+1) 0)-1 := by
   have h1 := mul_le_mul hn' hb2 (by norm_num) (by positivity)
   have hj := mul_le_mul h1 hm (by norm_num) (by positivity)
   nlinarith [Real.add_one_le_exp (64*n*b^2 * max (w t 0/(2*b)+1) 0)]
 have hlin : A w+4+16*b ≤ 21*A w*Real.exp (b^2) := by
   have hh := mul_le_mul_of_nonneg_right ha (Real.exp_pos (b^2)).le
   have hh' := mul_le_mul_of_nonneg_left (Real.one_le_exp (sq_nonneg b)) (show 0 ≤ A w by linarith)
   nlinarith [sq_nonneg (b-1),Real.add_one_le_exp (b^2)]
 have hbb : b^2 ≤ 1+(B w T)^2 := by
   dsimp [b]
   rcases le_total 1 (B w T) with h | h
   · rw [max_eq_right h]; linarith
   · rw [max_eq_left h]; nlinarith [sq_nonneg (B w T)]
 calc
  S_mo_316721.slope w t 0 ≤ _ := (le_mul_of_one_le_left (Real.sqrt_nonneg _) hcoef).trans (h16 b hp t ht)
  _ ≤ Real.exp (64*n*b^2)*(21*A w*Real.exp (b^2)) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
  _ = 21*A w*Real.exp (k*b^2) := by rw [show k*b^2 = 64*n*b^2+b^2 by dsimp [k]; ring,Real.exp_add]; ring
  _ ≤ 21*A w*Real.exp (k*(1+(B w T)^2)) := by gcongr <;> first | exact hbb | dsimp [k]; positivity | linarith
  _ = 21*Real.exp k*A w*Real.exp (k*(B w T)^2) := by
    rw [show k*(1+(B w T)^2) = k + k*(B w T)^2 by ring, Real.exp_add]
    ring
