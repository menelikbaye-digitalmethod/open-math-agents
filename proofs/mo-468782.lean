-- Credit: @zhibuzhibu
import OMAStatements.S_mo_468782

open MeasureTheory Set Finset
open scoped Interval

namespace OMA.Work

open OMA.S_mo_468782

lemma affine_left (f : ℝ → ℝ) (u v : ℝ) : affine f u v u = f u := by
  simp [affine]

lemma affine_right (f : ℝ → ℝ) {u v : ℝ} (huv : u < v) :
    affine f u v v = f v := by
  dsimp [affine, slopeOf]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt huv))]
  ring

lemma affine_hasDerivAt (f : ℝ → ℝ) (u v x : ℝ) :
    HasDerivAt (affine f u v) (slopeOf f u v) x := by
  convert! (((hasDerivAt_id x).sub_const u).const_mul (slopeOf f u v)).const_add (f u) using 1
  simp

lemma affine_continuous (f : ℝ → ℝ) (u v : ℝ) : Continuous (affine f u v) :=
  continuous_iff_continuousAt.mpr fun x => (affine_hasDerivAt f u v x).continuousAt

lemma rolle_three {F D D₂ : ℝ → ℝ} {p q r : ℝ}
    (hpq : p < q) (hqr : q < r)
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, HasDerivAt D (D₂ x) x)
    (hp : F p = 0) (hq : F q = 0) (hr : F r = 0) :
    ∃ c ∈ Ioo p r, D₂ c = 0 := by
  have hcF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hcD : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  obtain ⟨s, hs, hsz⟩ := exists_hasDerivAt_eq_zero hpq hcF.continuousOn
    (hp.trans hq.symm) (fun x _ => hF x)
  obtain ⟨t, ht, htz⟩ := exists_hasDerivAt_eq_zero hqr hcF.continuousOn
    (hq.trans hr.symm) (fun x _ => hF x)
  obtain ⟨c, hc, hcz⟩ := exists_hasDerivAt_eq_zero (lt_trans hs.2 ht.1)
    hcD.continuousOn (hsz.trans htz.symm) (fun x _ => hD x)
  exact ⟨c, ⟨lt_trans hs.1 hc.1, lt_trans hc.2 ht.2⟩, hcz⟩

lemma interpolation_bound {f : ℝ → ℝ} {M L R u v x : ℝ}
    (hf : ContDiff ℝ 2 f) (_hM : 0 ≤ M) (huv : u < v)
    (hu : u ∈ Icc L R) (hv : v ∈ Icc L R) (hx : x ∈ Icc L R)
    (hxv : x ≤ v)
    (hb : ∀ t ∈ Icc L R, |deriv (deriv f) t| ≤ M) :
    |f x - affine f u v x| ≤ M / 2 * |(x-u)*(x-v)| := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  by_cases hxu : x = u
  · subst x
    simp [affine_left]
  by_cases hxve : x = v
  · subst x
    simp [affine_right f huv]
  let k : ℝ := (f x - affine f u v x) / ((x-u)*(x-v))
  let F : ℝ → ℝ := fun t => f t - affine f u v t - k*((t-u)*(t-v))
  let D : ℝ → ℝ := fun t => deriv f t - slopeOf f u v - k*(2*t-u-v)
  let D₂ : ℝ → ℝ := fun t => deriv (deriv f) t - 2*k
  have hF : ∀ t, HasDerivAt F (D t) t := by
    intro t
    convert! ((hd t).hasDerivAt.sub (affine_hasDerivAt f u v t)).sub
      ((((hasDerivAt_id t).sub_const u).mul ((hasDerivAt_id t).sub_const v)).const_mul k)
      using 1
    dsimp only [D, id_eq]
    ring
  have hD : ∀ t, HasDerivAt D (D₂ t) t := by
    intro t
    convert! (((hdd t).hasDerivAt.sub_const (slopeOf f u v)).sub
      (((((hasDerivAt_id t).const_mul 2).sub_const u).sub_const v).const_mul k))
      using 1
    dsimp only [D₂]
    ring
  have hFu : F u = 0 := by simp [F, affine_left]
  have hFv : F v = 0 := by simp [F, affine_right f huv]
  have hFx : F x = 0 := by
    dsimp [F, k]
    rw [div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hxu) (sub_ne_zero.mpr hxve))]
    ring
  have hex : ∃ c ∈ Icc L R, D₂ c = 0 := by
    rcases lt_or_gt_of_ne hxu with hlt | hgt
    · obtain ⟨c, hc, he⟩ := rolle_three hlt huv hF hD hFx hFu hFv
      exact ⟨c, ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hv.2⟩, he⟩
    · obtain ⟨c, hc, he⟩ := rolle_three hgt (lt_of_le_of_ne hxv hxve) hF hD hFu hFx hFv
      exact ⟨c, ⟨le_trans hu.1 hc.1.le, le_trans hc.2.le hv.2⟩, he⟩
  obtain ⟨c, hc, he⟩ := hex
  have hk : |k| ≤ M/2 := by
    have heq : deriv (deriv f) c = 2*k := by dsimp [D₂] at he; linarith
    have hb' := hb c hc
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb'
    linarith
  have heq : f x - affine f u v x = k*((x-u)*(x-v)) := by
    dsimp [k]
    rw [div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hxu) (sub_ne_zero.mpr hxve))]
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

lemma slope_error_bound {f : ℝ → ℝ} {M L R l u v x : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : 0 ≤ M) (huv : u < v) (hlu : l ≤ u)
    (hl : l ∈ Icc L R) (hv : v ∈ Icc L R) (hx : x ∈ Icc l v)
    (hb : ∀ t ∈ Icc L R, |deriv (deriv f) t| ≤ M) :
    |deriv f x - slopeOf f u v| ≤ M*(v-l) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f huv hf.continuous.continuousOn
    hd.differentiableOn
  change deriv f c = slopeOf f u v at he
  rw [← he]
  have hxc : |deriv f x - deriv f c| ≤ M * |x-c| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc L R).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hf.differentiable_deriv_two t)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hb t ht)
        (show c ∈ Icc L R from ⟨by linarith [hc.1, hl.1], by linarith [hc.2, hv.2]⟩)
        (show x ∈ Icc L R from ⟨hl.1.trans hx.1, hx.2.trans hv.2⟩)
  refine hxc.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hM)
  · linarith [hc.2, hx.1]
  · linarith [hc.1, hx.2]

lemma integral_error_bound {E W : ℝ → ℝ} {l r C : ℝ}
    (hlr : l ≤ r) (hE : Continuous E) (hW : Continuous W)
    (hb : ∀ x ∈ Icc l r, |E x| ≤ C*W x) :
    |∫ x in l..r, E x| ≤ C * ∫ x in l..r, W x := by
  calc
    |∫ x in l..r, E x| ≤ ∫ x in l..r, |E x| :=
      intervalIntegral.abs_integral_le_integral_abs hlr
    _ ≤ ∫ x in l..r, C*W x :=
      intervalIntegral.integral_mono_on hlr (hE.abs.intervalIntegrable l r)
        ((continuous_const.mul hW).intervalIntegrable l r) hb
    _ = C * ∫ x in l..r, W x := intervalIntegral.integral_const_mul _ _

lemma cancellation_cell {f g G : ℝ → ℝ} {l r u v C : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hG : ∀ x, HasDerivAt G (g x) x) (hlr : l ≤ r)
    (hr : affine f u v r = f r)
    (hb : ∀ x ∈ Icc l r, |deriv f x - slopeOf f u v| ≤ C) :
    |∫ x in l..r, g x * (f x - affine f u v x)| ≤
      C * ∫ x in l..r, |G x - G l| := by
  let E : ℝ → ℝ := fun x => f x - affine f u v x
  let D : ℝ → ℝ := fun x => deriv f x - slopeOf f u v
  let P : ℝ → ℝ := fun x => G x - G l
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hcD : Continuous D := (hf.continuous_deriv (by norm_num)).sub continuous_const
  have hcP : Continuous P := hcG.sub continuous_const
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := l) (b := r)
    (u := E) (v := P) (u' := D) (v' := g)
    (fun x _ => (hd x).hasDerivAt.sub (affine_hasDerivAt f u v x))
    (fun x _ => (hG x).sub_const (G l))
    (hcD.intervalIntegrable l r) (hg.intervalIntegrable l r)
  have hid : (∫ x in l..r, g x * E x) = -(∫ x in l..r, D x * P x) := by
    simpa only [E, P, hr, sub_self, zero_mul, mul_zero, sub_zero, zero_sub, mul_comm]
      using hparts
  change |∫ x in l..r, g x * E x| ≤ C * ∫ x in l..r, |P x|
  rw [hid, abs_neg]
  apply integral_error_bound hlr (hcD.mul hcP) hcP.abs
  intro x hx
  change |D x * P x| ≤ C * |P x|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)

lemma grid_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (grid a) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ha

lemma grid_succ (a : ℝ) (j : ℕ) : grid a (j+1) = grid a j+a := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

lemma node_gap {a : ℝ} (ha : 0 < a) (j : ℕ) : firstNode a j < secondNode a j := by
  dsimp [firstNode, secondNode]
  rw [grid_succ]
  linarith

lemma node_right {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (j : ℕ) :
    affine f (firstNode a j) (secondNode a j) (grid a (j+1)) = f (grid a (j+1)) := by
  by_cases hj : j = 0
  · subst j
    simpa [firstNode, secondNode, grid] using affine_left f a (2*a)
  · have hj' : max 1 j = j := max_eq_right (by omega)
    simpa only [secondNode, hj'] using affine_right f (node_gap ha j)

lemma node_span {a : ℝ} (j : ℕ) :
    secondNode a j-grid a j = (if j=0 then (2:ℝ) else 1)*a := by
  by_cases hj : j = 0
  · subst j
    simp [secondNode, grid]
  · have hj' : max 1 j = j := max_eq_right (by omega)
    simp only [secondNode, hj', grid_succ, if_neg hj, one_mul]
    ring

end OMA.Work

open OMA.Work OMA.S_mo_468782 in
 theorem OMA.solution : type_of% @OMA.S_mo_468782.main := by
  classical
  intro f g a M N ha hN hM hf hg hb
  have hmono := grid_mono ha.le
  have hbase (i : ℕ) (hi : i ≤ N) : grid a i ∈ Icc 0 (grid a N) :=
    ⟨mul_nonneg (Nat.cast_nonneg i) ha.le, hmono hi⟩
  have hfirst (j : ℕ) (hj : j < N) : firstNode a j ∈ Icc 0 (grid a N) := by
    exact hbase (max 1 j) (by omega)
  have hsecond (j : ℕ) (hj : j < N) : secondNode a j ∈ Icc 0 (grid a N) := by
    exact hbase (max 1 j+1) (by omega)
  have hleft (j : ℕ) : grid a j ≤ firstNode a j := hmono (le_max_right 1 j)
  have hright (j : ℕ) : grid a (j+1) ≤ secondNode a j :=
    hmono (Nat.add_le_add_right (le_max_right 1 j) 1)
  have hsplit : (∫ x in (0:ℝ)..grid a N, g x*f x) - rule f g a N =
      ∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
        g x*(f x-affine f (firstNode a j) (secondNode a j) x) := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals
      (a := grid a) (n := N) (μ := volume) (f := fun x => g x*f x)
      (fun k _ => (hg.mul hf.continuous).intervalIntegrable _ _)
    have hz : grid a 0 = 0 := by simp [grid]
    rw [hz] at hs
    rw [← hs, rule, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← intervalIntegral.integral_sub
      (f := fun x => g x*f x)
      (g := fun x => g x*affine f (firstNode a j) (secondNode a j) x)
      ((hg.mul hf.continuous).intervalIntegrable _ _)
      ((hg.mul (affine_continuous f (firstNode a j) (secondNode a j))).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro f' hs
    unfold rule
    apply Finset.sum_congr rfl
    intro j hj
    have hjN := Finset.mem_range.mp hj
    have hu := hs (max 1 j) (by omega) (by omega)
    have hv := hs (max 1 j+1) (by omega) (by omega)
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [affine, slopeOf, firstNode, secondNode]
    rw [hu, hv]
  · have hcell (j : ℕ) (hj : j < N) :
        |∫ x in grid a j..grid a (j+1),
          g x*(f x-affine f (firstNode a j) (secondNode a j) x)| ≤
        M/2 * ∫ x in grid a j..grid a (j+1),
          |g x| * |(x-firstNode a j)*(x-secondNode a j)| := by
      apply integral_error_bound (hmono (Nat.le_succ j))
        (hg.mul (hf.continuous.sub (affine_continuous f _ _))) (by fun_prop)
      intro x hx
      have hxg : x ∈ Icc 0 (grid a N) :=
        ⟨(hbase j (by omega)).1.trans hx.1, hx.2.trans (hbase (j+1) (by omega)).2⟩
      have hp := interpolation_bound hf hM (node_gap ha j) (hfirst j hj)
        (hsecond j hj) hxg (hx.2.trans (hright j)) hb
      change |g x*(f x-affine f (firstNode a j) (secondNode a j) x)| ≤
        M/2*(|g x| * |(x-firstNode a j)*(x-secondNode a j)|)
      rw [abs_mul]
      calc
        |g x| * |f x-affine f (firstNode a j) (secondNode a j) x| ≤
            |g x| * (M/2 * |(x-firstNode a j)*(x-secondNode a j)|) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = M/2*(|g x| * |(x-firstNode a j)*(x-secondNode a j)|) := by ring
    rw [hsplit]
    calc
      |∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
          g x*(f x-affine f (firstNode a j) (secondNode a j) x)| ≤
          ∑ j ∈ range N, |∫ x in grid a j..grid a (j+1),
            g x*(f x-affine f (firstNode a j) (secondNode a j) x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range N, M/2 * ∫ x in grid a j..grid a (j+1),
            |g x| * |(x-firstNode a j)*(x-secondNode a j)| :=
        Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.mp hj))
      _ = M/2*errorWeight g a N := by rw [errorWeight, Finset.mul_sum]
  · intro G hG
    have hcell (j : ℕ) (hj : j < N) :
        |∫ x in grid a j..grid a (j+1),
          g x*(f x-affine f (firstNode a j) (secondNode a j) x)| ≤
        M*a*((if j=0 then (2:ℝ) else 1)*
          ∫ x in grid a j..grid a (j+1), |G x-G (grid a j)|) := by
      have hc := cancellation_cell hf hg hG (hmono (Nat.le_succ j)) (node_right ha j)
        (fun x hx => slope_error_bound hf hM (node_gap ha j) (hleft j)
          (hbase j (by omega)) (hsecond j hj) ⟨hx.1, hx.2.trans (hright j)⟩ hb)
      calc
        _ ≤ M*(secondNode a j-grid a j)*
            ∫ x in grid a j..grid a (j+1), |G x-G (grid a j)| := hc
        _ = _ := by rw [node_span]; ring
    rw [hsplit]
    calc
      |∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
          g x*(f x-affine f (firstNode a j) (secondNode a j) x)| ≤
          ∑ j ∈ range N, |∫ x in grid a j..grid a (j+1),
            g x*(f x-affine f (firstNode a j) (secondNode a j) x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range N, M*a*((if j=0 then (2:ℝ) else 1)*
            ∫ x in grid a j..grid a (j+1), |G x-G (grid a j)|) :=
        Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.mp hj))
      _ = M*a*cancellationWeight G a N := by rw [cancellationWeight, Finset.mul_sum]
