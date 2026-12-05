import OMAStatements.S_oeis_a366271
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Bounding one trapezoid by variation

The first bound applies to functions with a monotone control on an interval.
The second subtracts a linear function and uses small oscillation of the
derivative. These estimates allow endpoint singularities in A366271.
-/

namespace Conjectures.Trapezoid
open Set MeasureTheory intervalIntegral
open scoped Interval

/-- One trapezoid minus the integral over the same interval. -/
noncomputable def localError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b-a)*((f a+f b)/2) - ∫ x in a..b, f x

private theorem integral_linear (a b : ℝ) : (∫ x in a..b, x) = (b-a)*(a+b)/2 := by
  have h := integral_comp_sub_left (a := a) (b := b) (fun x : ℝ => x) (a+b)
  rw [show a+b-b=a by ring,show a+b-a=b by ring] at h
  have hj : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  have hj' : IntervalIntegrable (fun _ : ℝ => a+b) volume a b := intervalIntegrable_const
  rw [integral_sub hj' hj,
    intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

/-- A local upper bound on the change of f between any two ordered points. -/
def Controls (v f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x≤y → |f y-f x| ≤ v y-v x

theorem Controls.mono {v f : ℝ → ℝ} {s t : Set ℝ} (h : Controls v f s) (ht : t⊆s) :
    Controls v f t := fun x hx y hy hxy => h x (ht hx) y (ht hy) hxy

theorem local_variation {a b : ℝ} {v f : ℝ → ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (hv : Controls v f (Icc a b)) :
    |localError f a b| ≤ (b-a)*(v b-v a) := by
  let m := (f a+f b)/2
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have he : localError f a b = ∫ x in a..b, (m-f x) := by
    rw [localError,integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const,smul_eq_mul]
  rw [he]
  have hbound (x : ℝ) (hx : x ∈ Ι a b) : ‖m-f x‖ ≤ v b-v a := by
    rw [uIoc_of_le hab] at hx
    have h1 := hv a ⟨le_rfl,hab⟩ x ⟨hx.1.le,hx.2⟩ hx.1.le
    have h2 := hv x ⟨hx.1.le,hx.2⟩ b ⟨hab,le_rfl⟩ hx.2
    rcases abs_le.mp h1 with ⟨h1l,h1u⟩
    rcases abs_le.mp h2 with ⟨h2l,h2u⟩
    rw [Real.norm_eq_abs,abs_le]
    dsimp [m]
    constructor <;> linarith
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm] using
    (norm_integral_le_of_norm_le_const hbound)

private theorem subtract_linear {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (m : ℝ) :
    localError (fun x => f x-m*x) a b = localError f a b := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hlin : IntervalIntegrable (fun x : ℝ => m*x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hx : (∫ x in a..b, m*x)=m*((b-a)*(a+b)/2) := by
    rw [intervalIntegral.integral_const_mul m (fun x : ℝ => x),integral_linear]
  simp only [localError,integral_sub hi hlin,hx]
  ring

/-- If the derivative changes by at most ε on a cell, its error is at most ε times the squared width. -/
theorem local_derivative {f : ℝ → ℝ} {a b ε : ℝ} (hab : a≤b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (he : ∀ x ∈ Icc a b, |deriv f x-deriv f a|≤ε) :
    |localError f a b| ≤ ε*(b-a)^2 := by
  let m := deriv f a
  let g := fun x => f x-m*x
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := hfc.sub (continuous_const.mul continuous_id).continuousOn
  have control : Controls (fun x => ε*x) g (Icc a b) := by
    intro x hx y hy hxy
    have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have derivg (u : ℝ) (hu : u ∈ Icc x y) :
        HasDerivWithinAt g (deriv f u-m) (Icc x y) u := by
      exact ((hf u (sub hu)).hasDerivAt.sub (hasDerivAt_const_mul m)).hasDerivWithinAt
    have bound (u : ℝ) (hu : u ∈ Ico x y) : ‖deriv f u-m‖≤ε := by
      exact he u (sub (Ico_subset_Icc_self hu))
    have h := norm_image_sub_le_of_norm_deriv_le_segment' derivg bound y ⟨hxy,le_rfl⟩
    simpa only [Real.norm_eq_abs,mul_sub] using h
  have h := local_variation hab hgc control
  rw [show localError g a b = localError f a b from subtract_linear hab hfc m] at h
  calc
    _ ≤ (b-a)*(ε*b-ε*a) := h
    _ = _ := by ring

end Conjectures.Trapezoid

/-! # Summing local trapezoid errors over the unit mesh -/

namespace Conjectures.Trapezoid
open Set MeasureTheory intervalIntegral Finset Filter
open scoped Topology
noncomputable section

def grid (n i : ℕ) : ℝ := (i:ℝ)/n

theorem grid_zero (n : ℕ) : grid n 0=0 := by simp [grid]
theorem grid_end {n : ℕ} (hn : 0<n) : grid n n=1 := by simp [grid,hn.ne']
theorem grid_step {n : ℕ} (_hn : 0<n) (i : ℕ) : grid n (i+1)-grid n i=1/(n:ℝ) := by
  simp only [grid,Nat.cast_succ,add_div]
  ring
theorem grid_le {n i j : ℕ} (h : i≤j) : grid n i≤grid n j := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem cell_subset {n i : ℕ} (hn : 0<n) (hi : i<n) :
    Icc (grid n i) (grid n (i+1)) ⊆ Icc 0 1 := by
  apply Set.Icc_subset_Icc
  · dsimp [grid]; positivity
  · rw [← grid_end hn]
    exact grid_le hi

def rightSum (f : ℝ → ℝ) (n : ℕ) := ∑ i ∈ range n, f (grid n (i+1))

/-- The scaled trapezoid error is the right Riemann sum with its endpoint correction. -/
theorem sum_errors (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*(∑ i ∈ range n,localError f (grid n i) (grid n (i+1))) =
      rightSum f n - (n:ℝ)*(∫ x in (0:ℝ)..1, f x) - (f 1-f 0)/2 := by
  have htel := Finset.sum_range_sub (fun i => f (grid n i)) n
  rw [grid_zero,grid_end hn] at htel
  have hint (i : ℕ) (hi : i<n) : IntervalIntegrable f volume (grid n i) (grid n (i+1)) :=
    (hf.mono (cell_subset hn hi)).intervalIntegrable_of_Icc (grid_le (Nat.le_succ _))
  have hsum := sum_integral_adjacent_intervals hint
  rw [grid_zero,grid_end hn] at hsum
  simp only [localError,grid_step hn,sum_sub_distrib,← mul_sum,hsum]
  have ha (i : ℕ) : (f (grid n i)+f (grid n (i+1)))/2 =
      f (grid n (i+1)) - (f (grid n (i+1))-f (grid n i))/2 := by ring
  simp only [ha,sum_sub_distrib,← sum_div,htel,rightSum]
  field_simp [show (n:ℝ)≠0 by positivity]
  ring

def variation (L R : ℝ → ℝ) (δ x : ℝ) := L (min x δ)+R (max x (1-δ))

private theorem Controls.monotone {v f : ℝ → ℝ} {s : Set ℝ} (hc : Controls v f s) :
    MonotoneOn v s := by
  intro x hx y hy hxy
  exact sub_nonneg.mp ((abs_nonneg _).trans (hc x hx y hy hxy))

theorem variation_mono {f L R : ℝ → ℝ} {c δ : ℝ} (hδ : 0≤δ) (hc : δ≤c)
    (hl : Controls L f (Icc 0 c)) (hr : Controls R f (Icc (1-c) 1)) :
    MonotoneOn (variation L R δ) (Icc 0 1) := by
  intro x hx y hy hxy
  apply add_le_add
  · exact hl.monotone ⟨le_min hx.1 hδ,(min_le_right ..).trans hc⟩
      ⟨le_min hy.1 hδ,(min_le_right ..).trans hc⟩ (min_le_min_right _ hxy)
  · exact hr.monotone ⟨(by grind : 1-c≤max x (1-δ)),max_le hx.2 (by linarith)⟩
      ⟨(by grind : 1-c≤max y (1-δ)),max_le hy.2 (by linarith)⟩ (max_le_max_right _ hxy)

/-- An estimate uniform in all the mesh cells. The controlled tails telescope
and the differentiable interior contributes at most ε after scaling. -/
theorem mesh_bound {f V : ℝ → ℝ} {ε : ℝ} {n : ℕ} (hn : 0<n)
    (h : ∀ i<n, |localError f (grid n i) (grid n (i+1))| ≤
      ε*(1/(n:ℝ))^2 + (1/(n:ℝ))*(V (grid n (i+1))-V (grid n i))) :
    |(n:ℝ)*(∑ i ∈ range n,localError f (grid n i) (grid n (i+1)))| ≤
      ε + (V 1-V 0) := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  have ht := Finset.sum_range_sub (fun i => V (grid n i)) n
  rw [grid_zero,grid_end hn] at ht
  calc
    _ ≤ (n:ℝ)*∑ i ∈ range n, |localError f (grid n i) (grid n (i+1))| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ (n:ℝ)*∑ i ∈ range n, (ε*(1/(n:ℝ))^2 +
        (1/(n:ℝ))*(V (grid n (i+1))-V (grid n i))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum (Finset.range n) _ (1/(n:ℝ)),ht,sum_const,card_range,nsmul_eq_mul]
      field_simp [show (n:ℝ)≠0 by positivity]


end
end Conjectures.Trapezoid

/-! # The first correction to a right-endpoint Riemann sum -/

namespace Conjectures.Trapezoid
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

private theorem control_tails {f L R : ℝ → ℝ} {c δ a b : ℝ} (hδc : δ≤c)
    (hhalf : δ≤1/2) (h0 : 0≤a) (h1 : b≤1)
    (hl : Controls L f (Icc 0 c)) (hr : Controls R f (Icc (1-c) 1))
    (htail : b≤δ ∨ 1-δ≤a) : Controls (variation L R δ) f (Icc a b) := by
  intro x hx y hy hxy
  rcases htail with h | h
  · have hx' : x≤δ := hx.2.trans h
    have hy' : y≤δ := hy.2.trans h
    have t := hl x ⟨h0.trans hx.1,hx'.trans hδc⟩ y ⟨h0.trans hy.1,hy'.trans hδc⟩ hxy
    simpa only [variation,min_eq_left hx',min_eq_left hy',
      max_eq_right (show x≤1-δ by linarith),max_eq_right (show y≤1-δ by linarith),
      add_sub_add_right_eq_sub] using t
  · have hx' : 1-δ≤x := h.trans hx.1
    have hy' : 1-δ≤y := h.trans hy.1
    have t := hr x ⟨by linarith,hx.2.trans h1⟩ y ⟨by linarith,hy.2.trans h1⟩ hxy
    simpa only [variation,min_eq_right (show δ≤x by linarith),min_eq_right (show δ≤y by linarith),
      max_eq_left hx',max_eq_left hy',add_sub_add_left_eq_sub] using t

private theorem cell_estimate {f L R : ℝ → ℝ} {c δ ε η : ℝ}
    (hδ : 0<δ) (hδc : δ≤c) (hhalf : δ≤1/2) (hε : 0≤ε)
    (hf : ContinuousOn f (Icc 0 1)) (hd : ∀ x ∈ Ioo 0 1,DifferentiableAt ℝ f x)
    (hl : Controls L f (Icc 0 c)) (hr : Controls R f (Icc (1-c) 1))
    (hu : ∀ x ∈ Icc (δ/2) (1-δ/2), ∀ y ∈ Icc (δ/2) (1-δ/2),
      dist x y < η → dist (deriv f x) (deriv f y) < ε)
    {n : ℕ} (hn : 0<n) (hnδ : 1/(n:ℝ)<δ/2) (hnη : 1/(n:ℝ)<η) {i : ℕ} (hi : i<n) :
    |localError f (grid n i) (grid n (i+1))| ≤ ε*(1/(n:ℝ))^2 +
      (1/(n:ℝ))*(variation L R δ (grid n (i+1))-variation L R δ (grid n i)) := by
  let a := grid n i
  let b := grid n (i+1)
  change |localError f a b| ≤ ε*(1/(n:ℝ))^2+(1/(n:ℝ))*(variation L R δ b-variation L R δ a)
  have hab : a≤b := grid_le (Nat.le_succ _)
  have hstep : b-a=1/(n:ℝ) := grid_step hn i
  have hsub : Icc a b ⊆ Icc 0 1 := cell_subset hn hi
  have ha := hsub (left_mem_Icc.mpr hab)
  have hb := hsub (right_mem_Icc.mpr hab)
  by_cases ht : b≤δ ∨ 1-δ≤a
  · have h := local_variation hab (hf.mono hsub)
      (control_tails hδc hhalf ha.1 hb.2 hl hr ht)
    rw [hstep] at h
    linarith only [h,mul_nonneg hε (sq_nonneg (1/(n:ℝ)))]
  · push Not at ht
    have hi' : Icc a b ⊆ Icc (δ/2) (1-δ/2) := by
      apply Set.Icc_subset_Icc <;> linarith [ht.1,ht.2]
    have interior (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Ioo (0:ℝ) 1 := by
      have t := hi' hx
      constructor <;> linarith [t.1,t.2]
    have h := local_derivative hab (fun x hx => hd x (interior x hx)) (ε := ε) (by
      intro x hx
      apply le_of_lt
      change dist (deriv f x) (deriv f a) < ε
      apply hu x (hi' hx) a (hi' (left_mem_Icc.mpr hab))
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2])
    rw [hstep] at h
    have hv := variation_mono hδ.le hδc hl hr ha hb hab
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hv)))

/-- The correction holds with an arbitrary continuous variation control on each
endpoint tail and a continuous derivative on the open unit interval. -/
theorem corrected_sum {f L R : ℝ → ℝ} {c : ℝ} (hc : 0<c)
    (hf : ContinuousOn f (Icc 0 1)) (hd : ∀ x ∈ Ioo 0 1,DifferentiableAt ℝ f x)
    (hcd : ContinuousOn (deriv f) (Ioo 0 1))
    (hl : Controls L f (Icc 0 c)) (hr : Controls R f (Icc (1-c) 1))
    (hL : ContinuousAt L 0) (hR : ContinuousAt R 1) :
    Tendsto (fun n : ℕ => rightSum f n-(n:ℝ)*(∫ x in (0:ℝ)..1,f x))
      atTop (𝓝 ((f 1-f 0)/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0<ε/3 := by positivity
  let H := fun t : ℝ => L t-L 0+(R 1-R (1-t))
  have hR' : ContinuousAt R (1-(0:ℝ)) := by simpa using hR
  have hH : ContinuousAt H 0 := (hL.sub continuousAt_const).add
    (continuousAt_const.sub (hR'.comp (continuousAt_const.sub continuousAt_id)))
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.continuousAt_iff.mp hH (ε/3) hε'
  let δ := min (min c (1/2)) (ρ/2)
  have hδ : 0<δ := lt_min (lt_min hc (by norm_num)) (half_pos hρ)
  have hδc : δ≤c := (min_le_left ..).trans (min_le_left ..)
  have hhalf : δ≤1/2 := (min_le_left ..).trans (min_le_right ..)
  have hδρ : δ<ρ := (min_le_right ..).trans_lt (half_lt_self hρ)
  have hvar := hρ' (x := δ) (by simpa [Real.dist_eq,abs_of_pos hδ] using hδρ)
  have hvar' : L δ-L 0+(R 1-R (1-δ))<ε/3 := by
    simp only [Real.dist_eq,H,sub_zero,sub_self,add_zero] at hvar
    exact (le_abs_self _).trans_lt hvar
  have hsub : Icc (δ/2) (1-δ/2) ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hcd.mono hsub)) (ε/3) hε'
  have hlim := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds (half_pos hδ)),
    hlim.eventually (gt_mem_nhds hη)] with n hn hnδ hnη
  rw [Real.dist_eq,← sum_errors f hf hn]
  apply lt_of_le_of_lt (mesh_bound hn (fun i hi =>
    cell_estimate hδ hδc hhalf hε'.le hf hd hl hr hu hn hnδ hnη hi))
  simp only [variation,min_eq_right (show δ≤1 by linarith),max_eq_left (show 1-δ≤1 by linarith),
    min_eq_left hδ.le,max_eq_right (show 0≤1-δ by linarith)]
  linarith

end
end Conjectures.Trapezoid

/-! # Endpoint variation of the OEIS A366271 summand

On the unit interval the two summands are at least x and 1−x respectively.
Thus the logarithm does not increase distances between their sums. Near
either endpoint both summands are monotone, providing a continuous bound
for the total variation even where the derivative is singular.
-/

namespace A366271
open Set Filter Conjectures.Trapezoid
open scoped Topology
noncomputable section

def a (x : ℝ) := Real.exp (x*Real.log x)
def b (x : ℝ) := (1-x)^x
def f (x : ℝ) := Real.log (a x+b x)

theorem a_eq {x : ℝ} (hx : 0≤x) : a x = x^x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [a]
  · rw [Real.rpow_def_of_pos hx,a,mul_comm]

theorem one_le_sum {x : ℝ} (hx : x ∈ Icc 0 1) : 1≤a x+b x := by
  have h₁ := Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 hx.1 hx.2
  have h₂ := Real.rpow_le_rpow_of_exponent_ge' (show 0≤1-x by linarith [hx.2])
    (show 1-x≤1 by linarith [hx.1]) hx.1 hx.2
  rw [Real.rpow_one] at h₁ h₂
  rw [a_eq hx.1,b]
  linarith

private theorem ac : Continuous a := Real.continuous_exp.comp Real.continuous_mul_log
private theorem bc (x : ℝ) : ContinuousAt b x := by
  apply (continuousAt_const.sub continuousAt_id).rpow continuousAt_id
  by_cases h : 1-x=0
  · exact Or.inr (by dsimp; linarith)
  · exact Or.inl h

private theorem fc : ContinuousOn f (Icc 0 1) := by
  intro x hx
  exact ((ac.continuousAt.add (bc x)).log (show a x+b x≠0 by linarith [one_le_sum hx])).continuousWithinAt

private theorem interior_smooth {x : ℝ} (hx : x ∈ Ioo 0 1) : ContDiffAt ℝ 1 f x := by
  have ha : ContDiffAt ℝ 1 a x :=
    (contDiffAt_id.mul (contDiffAt_id.log hx.1.ne')).exp
  have hb : ContDiffAt ℝ 1 b x :=
    (contDiffAt_const.sub contDiffAt_id).rpow contDiffAt_id (by dsimp; linarith [hx.2])
  exact (ha.add hb).log (show a x+b x≠0 by linarith [one_le_sum (Ioo_subset_Icc_self hx)])

private theorem b_anti : AntitoneOn b (Icc 0 1) := by
  intro x hx y hy hxy
  calc
    (1-y)^y ≤ (1-x)^y := Real.rpow_le_rpow (by linarith [hy.2]) (by linarith) hy.1
    _ ≤ (1-x)^x := Real.rpow_le_rpow_of_exponent_ge' (by linarith [hx.2])
      (by linarith [hx.1]) hx.1 hxy

private theorem log_sub_le {u v : ℝ} (hu : 1≤u) (huv : u≤v) :
    Real.log v-Real.log u≤v-u := by
  have hu' : 0<u := by linarith
  rw [← Real.log_div (hu'.trans_le huv).ne' hu'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hu'.trans_le huv) hu')).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hu']
  nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hu)]

private theorem log_contract {u v : ℝ} (hu : 1≤u) (hv : 1≤v) :
    |Real.log v-Real.log u|≤|v-u| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact log_sub_le hu huv
  · rw [abs_sub_comm,abs_sub_comm v u]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact log_sub_le hv hvu

private theorem oscillation {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |f y-f x| ≤ |a y-a x|+|b y-b x| := by
  apply (log_contract (one_le_sum hx) (one_le_sum hy)).trans
  rw [show a y+b y-(a x+b x)=(a y-a x)+(b y-b x) by ring]
  exact abs_add_le ..

theorem log_sum_limit :
    Tendsto (fun n : ℕ => rightSum f n-(n:ℝ)*(∫ x in (0:ℝ)..1,f x))
      atTop (𝓝 ((f 1-f 0)/2)) := by
  let p := Real.exp (-1)
  have hp : 0<p := Real.exp_pos _
  have hp' : p<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let c := min p (1-p)
  have hc : 0<c := lt_min hp (sub_pos.mpr hp')
  have hcp : c≤p := min_le_left ..
  have hpc : c≤1-p := min_le_right ..
  apply corrected_sum (L := fun x => -a x-b x) (R := fun x => a x-b x) hc fc
  · exact fun x hx => (interior_smooth hx).differentiableAt one_ne_zero
  · have hcd : ContDiffOn ℝ 1 f (Ioo 0 1) :=
      fun x hx => (interior_smooth hx).contDiffWithinAt
    exact (hcd.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn
  · intro x hx y hy hxy
    have sub : Icc 0 c ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hcp.trans hp'.le)
    have sub' : Icc 0 c ⊆ Icc 0 p := Icc_subset_Icc le_rfl hcp
    have hA : a y≤a x :=
      Real.exp_le_exp.mpr (Real.mul_log_strictAntiOn.antitoneOn (sub' hx) (sub' hy) hxy)
    have hB := b_anti (sub hx) (sub hy) hxy
    have h := oscillation (sub hx) (sub hy)
    rw [abs_of_nonpos (sub_nonpos.mpr hA),abs_of_nonpos (sub_nonpos.mpr hB)] at h
    linarith
  · intro x hx y hy hxy
    have sub : Icc (1-c) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) le_rfl
    have hA : a x≤a y := Real.exp_le_exp.mpr
      (Real.mul_log_strictMonoOn.monotoneOn (show p≤x by linarith [hx.1])
        (show p≤y by linarith [hy.1]) hxy)
    have hB := b_anti (sub hx) (sub hy) hxy
    have h := oscillation (sub hx) (sub hy)
    rw [abs_of_nonneg (sub_nonneg.mpr hA),abs_of_nonpos (sub_nonpos.mpr hB)] at h
    linarith
  · exact ac.continuousAt.neg.sub (bc _)
  · exact ac.continuousAt.sub (bc _)

end
end A366271

/-! # Kotesovec's normalized product limit, OEIS A366271

The normalization A is identified by the original geometric-mean product.
The half-endpoint correction to the logarithm yields the factor 1/√2.
-/

namespace A366271
open Set Filter Finset Conjectures.Trapezoid
open scoped Topology
noncomputable section

def term (x : ℝ) := x^x+(1-x)^x
def constant : ℝ := Real.exp (∫ x in (0:ℝ)..1, f x)

private theorem exp_f {x : ℝ} (hx : x∈Set.Icc 0 1) : Real.exp (f x)=term x := by
  have hp : 0<a x+b x := by linarith [one_le_sum hx]
  rw [f,Real.exp_log hp,a_eq hx.1]
  rfl

private theorem logMean_limit :
    Tendsto (fun n : ℕ => rightSum f n/(n:ℝ)) atTop (𝓝 (∫ x in (0:ℝ)..1,f x)) := by
  let I := ∫ x in (0:ℝ)..1,f x
  have ht := log_sum_limit.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht' : Tendsto (fun n : ℕ => (rightSum f n-(n:ℝ)*I)*(1/(n:ℝ))+I) atTop (𝓝 I) := by
    simpa only [mul_zero,zero_add] using ht.add (tendsto_const_nhds (x := I))
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp [show (n:ℝ)≠0 by positivity]
  ring

private theorem endpoints : Real.exp ((f 1-f 0)/2)=1/Real.sqrt 2 := by
  have h0 : f 0=Real.log 2 := by norm_num [f,a,b]
  have h1 : f 1=0 := by norm_num [f,a,b]
  rw [h0,h1,zero_sub,neg_div,Real.exp_neg,one_div,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 2
  ring

/-- Both the original defining product and the correction to its nth power. -/
theorem products : ∃ A : ℝ, 0<A ∧
    Tendsto (fun n : ℕ => ∏ i ∈ range n, (term (grid n (i+1)))^(1/(n:ℝ)))
      atTop (𝓝 A) ∧
    Tendsto (fun n : ℕ => (1/A^n)*∏ i ∈ range n, term (grid n (i+1)))
      atTop (𝓝 (1/Real.sqrt 2)) := by
  refine ⟨constant,Real.exp_pos _,?_,?_⟩
  · apply (Real.continuous_exp.continuousAt.tendsto.comp logMean_limit).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change Real.exp (rightSum f n/(n:ℝ)) = _
    rw [rightSum,Finset.sum_div,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hx := cell_subset hn hi' (Set.right_mem_Icc.mpr (grid_le (Nat.le_succ i)))
    rw [← exp_f hx, ← Real.exp_mul]
    congr 1
    ring
  · rw [← endpoints]
    apply (Real.continuous_exp.continuousAt.tendsto.comp log_sum_limit).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change Real.exp (rightSum f n-(n:ℝ)*(∫ x in (0:ℝ)..1,f x)) = _
    rw [Real.exp_sub,Real.exp_nat_mul,rightSum,Real.exp_sum]
    change _ / constant^n = _
    rw [div_eq_inv_mul,one_div]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact exp_f (cell_subset hn (mem_range.mp hi) (Set.right_mem_Icc.mpr (grid_le (Nat.le_succ i))))

end
end A366271

theorem OMA.solution : type_of% @OMA.S_oeis_a366271.main :=
  A366271.products
