import OMAStatements.S_mo_448571
import Mathlib
open OMA.S_mo_448571 MeasureTheory
open scoped BigOperators
private lemma expansion {n d} (X : Matrix (Fin n) (Fin d) ℝ) (e : V n) (b h : V d) :
 sumSq (fit X b + e - fit X h) / n = sumSq e / n + sumSq (fit X (h-b)) / n - ∑ j, score X e j * (h-b) j := by
 have hf (i) : fit X (h-b) i = fit X h i - fit X b i := by simp [fit, mul_sub, Finset.sum_sub_distrib]
 have hs : sumSq (fit X b + e - fit X h) = sumSq e + sumSq (fit X (h-b)) - 2 * ∑ i, e i * fit X (h-b) i := by
  simp only [sumSq, Pi.sub_apply, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; rw [hf]; ring
 have hc : (∑ j, score X e j * (h-b) j) = (2/n) * ∑ i, e i * fit X (h-b) i := by
  simp only [score, fit, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
 rw [hs,hc]; ring

theorem OMA.solution : type_of% @OMA.S_mo_448571.main := by
 classical
 intro Ω _ P _ n d hn hd X b e hat σ δ γ hσ hδ hδ' hγ _ hm ht A L lam hre hmin
 have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
 have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
 have hratio : 1 < 2*(d:ℝ)/δ := (lt_div_iff₀ hδ).2 (by linarith)
 have hL : 0 < L := Real.log_pos hratio
 let t := σ * Real.sqrt (2*L/n)
 have htpos : 0 < t := by dsimp only [t]; positivity
 have hlam : lam = 2*t := by dsimp only [lam,t]; ring
 let bad := fun j : Fin d => {w | t < |score X (e w) j|}
 have hp : P.real (⋃ j, bad j) ≤ δ := calc
  _ ≤ ∑ j, P.real (bad j) := measureReal_iUnion_fintype_le _
  _ ≤ ∑ _j : Fin d, 2 * Real.exp (-L) := Finset.sum_le_sum fun j _ => ht j L hL
  _ = δ := by simp [Real.exp_neg, L, Real.exp_log (lt_trans zero_lt_one hratio)]; field_simp
 have hmeas : MeasurableSet (⋃ j, bad j) := MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hm j).abs
 apply le_trans (b := P.real (⋃ j, bad j)ᶜ)
 · rw [probReal_compl_eq_one_sub hmeas]; linarith
 refine measureReal_mono ?_ (measure_ne_top _ _)
 intro w hw
 have hg (j) : |score X (e w) j| ≤ t := le_of_not_gt fun hj => hw (Set.mem_iUnion.mpr ⟨j,hj⟩)
 let v := hat w - b
 have hb := hmin w b
 unfold loss at hb
 rw [expansion, add_sub_cancel_left] at hb
 have hs : (∑ j, score X (e w) j * v j) ≤ t * mass Finset.univ v := by
  rw [mass, Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hg j) (abs_nonneg _)))
 have split (x : V d) : mass A x + mass Aᶜ x = mass Finset.univ x := Finset.sum_add_sum_compl _ _
 have off (j) (hj : j ∈ Aᶜ) : b j = 0 := by simpa [A] using hj
 have ho : mass Aᶜ (hat w) = mass Aᶜ v := by apply Finset.sum_congr rfl; intro j hj; simp [v, off j hj]
 have hz : mass Aᶜ b = 0 := Finset.sum_eq_zero fun j hj => by simp [off j hj]
 have ha : mass A b ≤ mass A (hat w) + mass A v := by
  unfold mass; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro j _
  simpa [v, abs_sub_comm (b j) (hat w j), add_comm] using abs_sub_le (b j) (hat w j) 0
 change sumSq (e w) / n + sumSq (fit X v) / n - (∑ j, score X (e w) j * v j) + _ ≤ _ at hb
 rw [← split, ← split b, ho, hz, add_zero, hlam] at hb
 rw [← split] at hs
 have hbasic : sumSq (fit X v) / n + t * mass Aᶜ v ≤ 3*t*mass A v := by nlinarith [mul_le_mul_of_nonneg_left ha htpos.le]
 have hq : 0 ≤ sumSq (fit X v) / n := by unfold sumSq; positivity
 have cone : mass Aᶜ v ≤ 3 * mass A v := by apply le_of_mul_le_mul_left (a := t) _ htpos; linarith
 have hCS := Real.sum_mul_le_sqrt_mul_sqrt A (fun _ => (1:ℝ)) (fun j => |v j|)
 simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one,sq_abs] at hCS
 have hsub : (∑ j ∈ A, v j ^ 2) ≤ sumSq v := Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (v j))
 have hmass : mass A v ≤ Real.sqrt A.card * Real.sqrt (sumSq v) := hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _))
 have hv : 0 ≤ sumSq v := by unfold sumSq; positivity
 have hh : Real.sqrt (sumSq v) ≤ 3*t*Real.sqrt A.card/γ := by
  by_cases he : Real.sqrt (sumSq v) = 0
  · rw [he]; positivity
  apply (le_div_iff₀ hγ).2
  apply le_of_mul_le_mul_right (a := Real.sqrt (sumSq v)) _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm he))
  have ho' : 0 ≤ mass Aᶜ v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [hre v cone, mul_le_mul_of_nonneg_left hmass (show 0 ≤ 3*t by positivity), mul_nonneg htpos.le ho', congrArg (γ * ·) (Real.sq_sqrt hv)]
 have hsqrt : Real.sqrt (A.card / n : ℝ) = Real.sqrt (A.card : ℝ) / Real.sqrt (n : ℝ) := by
  rw [Real.sqrt_div (by positivity)]
 have htarget : 3*t*Real.sqrt A.card/γ ≤ 6/γ * Real.sqrt (2*L) * σ * Real.sqrt (A.card/n : ℝ) := by
  dsimp only [t]
  rw [Real.sqrt_div (by positivity), hsqrt]
  have hnroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hroot : 0 < Real.sqrt (2*L) := Real.sqrt_pos.2 (by positivity)
  have hcard : 0 ≤ Real.sqrt (A.card : ℝ) := Real.sqrt_nonneg _
  have hsig : 0 ≤ σ := hσ.le
  have hprod : 0 ≤ Real.sqrt (2*L) * σ * Real.sqrt (A.card : ℝ) := by positivity
  field_simp
  nlinarith
 exact hh.trans htarget
