import OMAStatements.S_mo_315784

-- Problem: mo-315784 (statement written in this run, statements/mo-315784.lean)
-- Credit: @julianibarz

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
open OMA.S_mo_315784

namespace OMA.OpialCounterexample

def proj (j : Fin 2) : A 2 := diagonal (fun i => if i = j then 1 else 0)

lemma proj_gram (j : Fin 2) : (proj j)ᴴ * proj j = proj j := by
  unfold proj
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext i
  change star (if i = j then (1 : ℂ) else 0) * (if i = j then 1 else 0) = _
  split_ifs <;> simp

lemma proj_sum : proj 0 + proj 1 = 1 := by
  unfold proj
  rw [diagonal_add, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

lemma proj_norm (j : Fin 2) : ‖proj j‖ = 1 := by
  rw [proj, l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    split_ifs <;> simp
  · simpa using norm_le_pi_norm (fun (i : Fin 2) => if i = j then (1 : ℂ) else 0) j

def spike (t : ℕ) (a : A 2) (k : ℕ) : A 2 := if k = t then a else 0

lemma spike_summable (t : ℕ) (a : A 2) : Summable (spike t a) := by
  refine summable_of_ne_finset_zero (s := {t}) fun k hk => ?_
  have hkt : k ≠ t := by simpa using hk
  simp [spike, hkt]

lemma spike_tsum (t : ℕ) (a : A 2) : (∑' k, spike t a k) = a := by
  rw [tsum_eq_single t (fun k hk => by simp [spike, hk])]
  simp [spike]

lemma spike_mem (t : ℕ) (a : A 2) : Mem 2 (spike t a) := by
  have h : (fun k => (spike t a k)ᴴ * spike t a k) = spike t (aᴴ * a) := by
    funext k
    by_cases hk : k = t <;> simp [spike, hk]
  unfold Mem
  rw [h]
  exact spike_summable t _

lemma ip_spike (z : ℕ → A 2) (t : ℕ) (a : A 2) :
    ip 2 z (spike t a) = (z t)ᴴ * a := by
  unfold ip
  rw [tsum_eq_single t (fun k hk => by simp [spike, hk])]
  simp [spike]

lemma entries_tendsto_zero (z : ℕ → A 2) (hz : Mem 2 z) :
    Tendsto z atTop (𝓝 0) := by
  have h : Tendsto (fun k => ‖(z k)ᴴ * z k‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (Summable.tendsto_atTop_zero hz).norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  convert h.sqrt using 1
  · funext k
    rw [l2_opNorm_conjTranspose_mul_self, ← pow_two, Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_zero]

lemma difference_gram (m : ℕ) :
    ip 2 (spike (m + 1) (proj 0) - spike 0 (proj 1))
      (spike (m + 1) (proj 0) - spike 0 (proj 1)) = 1 := by
  let d := spike (m + 1) (proj 0) - spike 0 (proj 1)
  have h : (fun k => (d k)ᴴ * d k) =
      fun k => spike (m + 1) (proj 0) k + spike 0 (proj 1) k := by
    funext k
    by_cases h₀ : k = 0
    · subst k
      simp [d, spike, proj_gram]
    · by_cases hm : k = m + 1 <;> simp [d, spike, h₀, hm, proj_gram]
  change (∑' k, (d k)ᴴ * d k) = 1
  rw [h, (spike_summable _ _).tsum_add (spike_summable _ _), spike_tsum, spike_tsum, proj_sum]

end OMA.OpialCounterexample

open OMA.OpialCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315784.main) := by
  intro h
  let x : ℕ → ℕ → A 2 := fun m => spike (m + 1) (proj 0)
  let y : ℕ → A 2 := spike 0 (proj 1)
  have hweak (z : ℕ → A 2) (hz : Mem 2 z) :
      Tendsto (fun m => ip 2 z (x m)) atTop (𝓝 0) := by
    simp only [x, ip_spike]
    have hz' := (entries_tendsto_zero z hz).comp (tendsto_add_atTop_nat 1)
    have hstar : Tendsto (fun m => (z (m + 1))ᴴ) atTop (𝓝 0) := by
      simpa only [star_zero, Matrix.star_eq_conjTranspose, Function.comp_def] using hz'.star
    simpa only [zero_mul] using hstar.mul (tendsto_const_nhds (x := proj 0))
  have hy : y ≠ 0 := by
    intro hy
    have hv := congrFun (congrFun (congrFun hy 0) 1) 1
    simp [y, spike, proj] at hv
  have hxnorm : (fun m => nrm 2 (x m)) = fun _ => 1 := by
    funext m
    simp only [nrm, x, ip_spike, spike, if_true, proj_gram]
    change √‖proj 0‖ = 1
    rw [proj_norm, Real.sqrt_one]
  have hdnorm : (fun m => nrm 2 (x m - y)) = fun _ => 1 := by
    funext m
    change √(cnorm 2 (ip 2 _ _)) = 1
    rw [show ip 2 (x m - y) (x m - y) = 1 from difference_gram m]
    change √‖(1 : A 2)‖ = 1
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  have hlt := h 2 x (fun m => spike_mem (m + 1) (proj 0)) hweak y (spike_mem 0 (proj 1)) hy
  exact (lt_irrefl (1 : ℝ)) (by simpa only [hxnorm, hdnorm, liminf_const] using hlt)
