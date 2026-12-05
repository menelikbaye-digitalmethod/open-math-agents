import OMAStatements.S_mo_244116
import Mathlib
open Set
private noncomputable def f (x : ℝ) := x^2 + x ^ (5/2:ℝ)
private lemma df : deriv f = fun x => 2*x + x^(3/2:ℝ)*(5/2) := by
  funext x
  have h := (hasDerivAt_pow 2 x).add (Real.hasDerivAt_rpow_const (x:=x) (p:=(5/2:ℝ)) (by right; norm_num))
  exact h.deriv.trans (by norm_num; ring)
private lemma ddf (x : ℝ) : deriv (deriv f) x = 2 + x^(1/2:ℝ)*(15/4) := by
  rw [df]
  have h := ((hasDerivAt_id x).const_mul 2).add ((Real.hasDerivAt_rpow_const (x:=x) (p:=(3/2:ℝ)) (by right; norm_num)).mul_const (5/2))
  exact h.deriv.trans (by norm_num; ring)
private lemma val (s : ℝ) (hs : 0 ≤ s) : f (s^2) = s^4+s^5 := by
  have h : (s^2)^(5/2:ℝ) = s^5 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, ← Real.rpow_natCast s 5]
    norm_num
  unfold f
  rw [h]; ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244116.main) := by
  intro H
  obtain ⟨A,hA⟩ := H f (contDiff_id.pow 2 |>.add (Real.contDiff_rpow_const_of_le (by norm_num))) (by norm_num [f, Real.zero_rpow]) (by norm_num [df, Real.zero_rpow]) (by
    refine ⟨10,by norm_num,?_⟩
    intro x hx
    rw [ddf]
    have h := Real.rpow_le_one hx.1 hx.2 (by norm_num : (0:ℝ) ≤ 1/2)
    have g := Real.rpow_nonneg hx.1 (1/2)
    constructor <;> linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(100000*(|A|+1))) (by norm_num : (1/2:ℝ)<1)
  let t := (1/2:ℝ)^k
  have ht : 0 < t := by dsimp [t]; positivity
  have hh : (1/4:ℝ)^k = t^2 := by dsimp [t]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨a,b,c,h⟩ := hA k
  rw [Nat.mul_comm 3 k, pow_mul, hh] at h
  have root : ((t^2)^3)^(1/3:ℝ) = t^2 := by
    rw [← Real.rpow_natCast (t^2) 3, ← Real.rpow_mul (sq_nonneg t)]; norm_num
  rw [root] at h
  have Hs (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) := h (s^2) ⟨sq_nonneg _, by nlinarith⟩
  have L (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) := abs_le.mp (val s hs ▸ Hs s hs hst)
  have h0 := L 0 (by norm_num) ht.le
  have h1 := L (t/4) (by positivity) (by linarith)
  have h2 := L (t/2) (by positivity) (by linarith)
  have h3 := L t ht.le le_rfl
  have hb : A*t < 1/100000 := by
    have hh' := (lt_div_iff₀ (by positivity : 0 < 100000*(|A|+1))).mp hk
    change t * _ < _ at hh'
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) ht.le]
  have hp := mul_lt_mul_of_pos_right hb (show 0<t^5 by positivity)
  linarith only [h3.2,h2.1,h1.2,h0.1,hp,show 0<t^5 by positivity]
