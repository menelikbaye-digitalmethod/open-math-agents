import OMAStatements.S_mo_455525
/- Choose the first coordinate as the Cauchy integration variable.
The local integrals agree on overlaps by the annular Cauchy theorem.
Finite coordinate truncations transfer that identity to the Hilbert space. -/
open OMA.S_mo_455525 Set Filter Metric MeasureTheory Complex
open scoped Topology Interval Real
noncomputable section
namespace ShellExtension
private abbrev ev (j : ℕ) := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
private abbrev put (j : ℕ) := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 j
private def tailL := ContinuousLinearMap.id ℂ H - (put 0).comp (ev 0)
private def replace0 (x : H) (w : ℂ) := tailL x + put 0 w
private lemma ev_eq (j : ℕ) (x : H) : ev j x = x j := rfl
private lemma ev_put (i j : ℕ) (w : ℂ) : ev i (put j w) = if i=j then w else 0 := by
  change Pi.single (M := fun _ : ℕ => ℂ) j w i = _
  by_cases h : i=j <;> simp [h]
private lemma tail_zero (x : H) : tailL x 0 = 0 := by
  change x 0 - ev 0 (put 0 (x 0)) = 0
  rw [ev_put]; simp
private lemma replace_self (x : H) : replace0 x (x 0) = x := sub_add_cancel _ _

private lemma split_sq (x : H) (j : ℕ) :
    ‖x - put j (x j)‖^2 = ‖x‖^2-‖x j‖^2 := by
  have h := lp.norm_compl_sum_single (p := 2) (by norm_num) x {j}
  simpa [lp.singleContinuousLinearMap_apply] using h

private lemma repl_sq (x : H) (w : ℂ) : ‖replace0 x w‖^2 = ‖tailL x‖^2+‖w‖^2 := by
  have h0 : replace0 x w 0 = w := by
    change tailL x 0 + ev 0 (put 0 w) = w
    rw [ev_put, tail_zero]; simp
  have h := split_sq (replace0 x w) 0
  rw [h0, replace0, add_sub_cancel_right] at h
  unfold replace0; linarith

private abbrev shell (r R : ℝ) : Set H := {x | r < ‖x‖ ∧ ‖x‖ < R}
private abbrev ballH (R : ℝ) : Set H := {x | ‖x‖ < R}
private def good (r R s : ℝ) : Set H := {x | ‖x 0‖ < s ∧
    r^2 < ‖tailL x‖^2 + s^2 ∧ ‖tailL x‖^2 + s^2 < R^2}
private lemma open_good (r R s : ℝ) : IsOpen (good r R s) := by
  exact (isOpen_lt (ev 0).continuous.norm continuous_const).inter
    ((isOpen_lt continuous_const ((tailL.continuous.norm.pow 2).add continuous_const)).inter
    (isOpen_lt ((tailL.continuous.norm.pow 2).add continuous_const) continuous_const))
private lemma open_shell (r R : ℝ) : IsOpen (shell r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma cover {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : H} (hx : ‖x‖ < R) :
    ∃ s, x ∈ good r R s := by
  have h := repl_sq x (x 0)
  rw [replace_self] at h
  have hmax : max (‖x 0‖^2) (r^2-‖tailL x‖^2) < R^2-‖tailL x‖^2 := by
    apply max_lt
    · nlinarith [sq_lt_sq' (by linarith [norm_nonneg x] : -R < ‖x‖) hx]
    · nlinarith [sq_lt_sq' (by linarith : -R < r) hrR]
  obtain ⟨a,ha,hb⟩ := exists_between hmax
  have h1 := lt_of_le_of_lt (le_max_left _ _) ha
  have h2 := lt_of_le_of_lt (le_max_right _ _) ha
  have ha0 : 0 ≤ a := by nlinarith [sq_nonneg ‖x 0‖]
  refine ⟨Real.sqrt a, ?_, ?_, ?_⟩ <;> nlinarith [Real.sq_sqrt ha0,Real.sqrt_nonneg a,norm_nonneg (x 0)]

private lemma shell_of_annulus {r R s t : ℝ} {x : H} (hs : x ∈ good r R s) (ht : x ∈ good r R t)
    (hR : 0 < R) {w : ℂ} (hl : s ≤ ‖w‖) (hu : ‖w‖ ≤ t) : replace0 x w ∈ shell r R := by
  have a := hs.2.1
  have b := ht.2.2
  have s0 := (norm_nonneg _).trans hs.1.le
  have v := repl_sq x w
  exact ⟨by nlinarith [sq_le_sq' (by linarith : -‖w‖ ≤ s) hl, norm_nonneg (replace0 x w)],
    by nlinarith [sq_le_sq' (by linarith [norm_nonneg w] : -t ≤ ‖w‖) hu, norm_nonneg (replace0 x w)]⟩

private instance fd (n : ℕ) : FiniteDimensional ℂ (firstCoords n) := by
  let L : firstCoords n →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi (fun i => (ev i).toLinearMap.comp (firstCoords n).subtype)
  apply FiniteDimensional.of_injective L
  intro x y eq
  apply Subtype.ext
  ext j
  by_cases hj : j < n
  · exact congrFun eq ⟨j,hj⟩
  · rw [x.property j (by omega), y.property j (by omega)]

private def circleVal (f : H → ℂ) (s : ℝ) (x : H) : ℂ :=
  (2*Real.pi*I : ℂ)⁻¹ * ∮ w in C(0,s), (w-x 0)⁻¹ • f (replace0 x w)
private def kern (f : H → ℂ) (s : ℝ) (x : H) (t : ℝ) : ℂ :=
  deriv (circleMap 0 s) t * ((circleMap 0 s t-x 0)⁻¹ * f (replace0 x (circleMap 0 s t)))
private lemma val_eq (f : H → ℂ) (s : ℝ) (x : H) : circleVal f s x =
    (2*Real.pi*I:ℂ)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, kern f s x t := rfl

private lemma circle_norm {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ‖circleMap 0 s t‖ = s := by
  simpa using circleMap_mem_sphere (0:ℂ) hs t

private lemma kern_cont {r R s : ℝ} (hR : 0 < R) {f : H → ℂ}
    (hf : ContinuousOn f (shell r R)) :
    Continuous (fun p : (good r R s) × ℝ => kern f s p.1.val p.2) := by
  have hx : Continuous (fun p : (good r R s) × ℝ => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun p : (good r R s) × ℝ => circleMap 0 s p.2) := by fun_prop
  have point : Continuous (fun p : (good r R s) × ℝ => replace0 p.1.val (circleMap 0 s p.2)) :=
    (tailL.continuous.comp hx).add ((put 0).continuous.comp hw)
  have hp (p : (good r R s) × ℝ) : ‖circleMap 0 s p.2‖ = s :=
    circle_norm ((norm_nonneg _).trans p.1.property.1.le) _
  have hm (p : (good r R s) × ℝ) := shell_of_annulus p.1.property p.1.property hR (hp p).ge (hp p).le
  have cont := hf.comp_continuous point hm
  have hn (p : (good r R s) × ℝ) : circleMap 0 s p.2 - p.1.val 0 ≠ 0 := by
    intro he
    have eq := congrArg norm (sub_eq_zero.mp he)
    linarith [hp p,p.1.property.1]
  unfold kern
  apply Continuous.mul
  · simp_rw [deriv_circleMap]; fun_prop
  · exact ((hw.sub ((ev 0).continuous.comp hx)).inv₀ hn).mul cont

private lemma val_cont {r R s : ℝ} (hR : 0 < R) {f : H → ℂ} (hf : ContinuousOn f (shell r R)) :
    ContinuousOn (circleVal f s) (good r R s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : good r R s => (2*Real.pi*I:ℂ)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, kern f s x.val t)
  apply continuous_const.mul
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (kern_cont hR hf) _ _


private lemma inc_mem {m n : ℕ} (h : m ≤ n) {x : H} (hx : x ∈ firstCoords m) :
    x ∈ firstCoords n := fun j hj => hx j (h.trans hj)
private lemma put_mem {j n : ℕ} (hj : j < n) (w : ℂ) : put j w ∈ firstCoords n := by
  intro l hl
  change ev l (put j w) = 0
  rw [ev_put, if_neg (by omega)]
private def putSlice {j n : ℕ} (hj : j < n) : ℂ →L[ℂ] firstCoords n :=
  (put j).codRestrict _ (put_mem hj)
private def tailSlice (n : ℕ) : firstCoords n →L[ℂ] firstCoords (n+1) :=
  (tailL.comp (firstCoords n).subtypeL).codRestrict _ (fun x =>
    (firstCoords (n+1)).sub_mem (inc_mem (Nat.le_succ n) x.property)
      (put_mem (Nat.zero_lt_succ n) _))
private def replaceSlice {n : ℕ} (x : firstCoords n) (w : ℂ) : firstCoords (n+1) :=
  tailSlice n x + putSlice (Nat.zero_lt_succ n) w

set_option maxHeartbeats 1500000 in
private lemma line_diff {r R : ℝ} {f : H → ℂ} (hf : HolOn f (shell r R)) {n : ℕ}
    (x : firstCoords n) {w : ℂ} (hw : replace0 x w ∈ shell r R) :
    DifferentiableAt ℂ (fun v => f (replace0 x v)) w := by
  have ho : IsOpen {z : firstCoords (n+1) | (z : H) ∈ shell r R} :=
    (open_shell _ _).preimage continuous_subtype_val
  have inner : replaceSlice x w ∈ {z : firstCoords (n+1) | (z : H) ∈ shell r R} := hw
  have h := (hf.2 (n+1)).differentiableAt (ho.mem_nhds inner)
  have dl : DifferentiableAt ℂ (replaceSlice x) w :=
    (differentiableAt_const (c := tailSlice n x)).add (putSlice (Nat.zero_lt_succ n)).differentiableAt
  change DifferentiableAt ℂ ((fun y : firstCoords (n+1) => f (y : H)) ∘ replaceSlice x) w
  exact h.comp w dl

private lemma val_eq_finite {r R s t : ℝ} (hR : 0 < R) {f : H → ℂ}
    (hf : HolOn f (shell r R)) {n : ℕ} (x : firstCoords n)
    (hs : x.val ∈ good r R s) (ht : x.val ∈ good r R t) :
    circleVal f s x = circleVal f t x := by
  suffices aux : ∀ (a b : ℝ), a ≤ b → x.val ∈ good r R a → x.val ∈ good r R b →
      circleVal f b x = circleVal f a x by
    rcases le_total s t with h | h
    · exact (aux s t h hs ht).symm
    · exact aux _ _ h ht hs
  intro a b hab ha hb
  apply congrArg ((2*Real.pi*I:ℂ)⁻¹ * ·)
  have dif (w : ℂ) (hw : a ≤ ‖w‖) (hw' : ‖w‖ ≤ b) :
      DifferentiableAt ℂ (fun v : ℂ => (v-(x.val 0))⁻¹ • f (replace0 x v)) w := by
    have hn : w - x.val 0 ≠ 0 := by
      intro h
      have := congrArg norm (sub_eq_zero.mp h)
      linarith [ha.1]
    have dl : DifferentiableAt ℂ (fun v : ℂ => v-x.val 0) w := differentiableAt_id.sub_const _
    exact (dl.inv hn).smul
      (line_diff hf x (shell_of_annulus ha hb hR hw hw'))
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    ((norm_nonneg _).trans_lt ha.1) hab countable_empty
  · intro w hw
    exact (dif w (by simpa using hw.2) (by simpa using hw.1)).continuousAt.continuousWithinAt
  · intro w hw
    exact dif w (by simpa using (show a < ‖w‖ by simpa using hw.1.2).le)
      (by simpa using (show ‖w‖ < b by simpa using hw.1.1).le)

private def trunc (x : H) (n : ℕ) : H := ∑ i ∈ Finset.range n, put i (x i)
private lemma trunc_mem (x : H) (n : ℕ) : trunc x n ∈ firstCoords n :=
  (firstCoords n).sum_mem (fun _ hi => put_mem (Finset.mem_range.mp hi) _)
private lemma trunc_lim (x : H) : Tendsto (trunc x) atTop (𝓝 x) :=
  (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat

private lemma val_agree {r R s t : ℝ} (hR : 0 < R) {f : H → ℂ} (hf : HolOn f (shell r R))
    {x : H} (hs : x ∈ good r R s) (ht : x ∈ good r R t) : circleVal f s x = circleVal f t x := by
  have ls := trunc_lim x
  have ca {u : ℝ} (hu : x ∈ good r R u) :=
    (val_cont hR hf.1).continuousAt ((open_good _ _ _).mem_nhds hu)
  apply tendsto_nhds_unique ((ca hs).tendsto.comp ls)
  apply ((ca ht).tendsto.comp ls).congr'
  filter_upwards [ls.eventually ((open_good _ _ _).mem_nhds hs),
    ls.eventually ((open_good _ _ _).mem_nhds ht)] with n hns hnt
  exact val_eq_finite hR hf ⟨_,trunc_mem x n⟩ hnt hns

private def F (r R : ℝ) (f : H → ℂ) (x : H) : ℂ :=
  by classical exact if h : ∃ s, x ∈ good r R s then circleVal f h.choose x else 0
private lemma F_eq {r R s : ℝ} (hR : 0 < R) {f : H → ℂ} (hf : HolOn f (shell r R))
    {x : H} (hs : x ∈ good r R s) : F r R f x = circleVal f s x := by
  classical
  have hex : ∃ s, x ∈ good r R s := ⟨_,hs⟩
  rw [F,dif_pos hex]
  exact val_agree hR hf hex.choose_spec hs
private lemma F_cont {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : H → ℂ}
    (hf : HolOn f (shell r R)) : ContinuousOn (F r R f) (ballH R) := by
  intro x hx
  obtain ⟨s,hs⟩ := cover hr hrR hx
  have ho := (open_good _ _ _).mem_nhds hs
  apply ContinuousAt.continuousWithinAt
  apply ((val_cont (hr.trans hrR) hf.1).continuousAt ho).congr_of_eventuallyEq
  filter_upwards [ho] with y hy
  exact F_eq (hr.trans hrR) hf hy


/- A continuous family of holomorphic functions on a common finite-dimensional
domain can be integrated on a fixed compact interval. The Schwarz estimate
bounds the derivatives on a smaller ball. A continuous extension is used
only to apply the parameter-measurability theorem for Fréchet derivatives. -/
private lemma holIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) (g : ℝ → E → ℂ)
    (hc : Continuous (fun p : ℝ × U => g p.1 p.2.val))
    (hd : ∀ t x, x ∈ U → DifferentiableAt ℂ (g t) x)
    {a b : ℝ} (hab : a ≤ b) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, g t y) x := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  borelize E
  borelize (E →L[ℂ] ℂ)
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let d := s/4
  have d0 : 0 < d := by dsimp [d]; positivity
  let K := closedBall x (2*d)
  have sub : K ⊆ U := fun y hy => hu (show dist y x < s from
    (mem_closedBall.mp hy).trans_lt (by dsimp [d]; linarith))
  let D : Set (ℝ × E) := univ ×ˢ K
  have cc : Continuous (fun p : D => g p.val.1 p.val.2) :=
    hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p : D => sub p.property.2)))
  obtain ⟨G,hext⟩ := (ContinuousMap.mk _ cc).exists_restrict_eq
    (show IsClosed D from isClosed_univ.prod isClosed_closedBall)
  have he (t : ℝ) (y : E) (hy : y ∈ K) : G (t,y) = g t y :=
    DFunLike.congr_fun hext ⟨(t,y),⟨trivial,hy⟩⟩
  let k := fun t y => G (t,y)
  have hc' : Continuous k.uncurry := G.continuous
  have df (t : ℝ) (y : E) (hy : y ∈ ball x (2*d)) : DifferentiableAt ℂ (k t) y := by
    apply (hd t y (sub (ball_subset_closedBall hy))).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds_of_mem hy] with z hz using he t z hz
  obtain ⟨M,hM⟩ := (isCompact_Icc (α := ℝ) (a := a) (b := b) |>.prod
    (isCompact_closedBall x (2*d))).exists_bound_of_continuousOn G.continuous.continuousOn
  have inside {y z : E} (hy : y ∈ ball x d) (hz : z ∈ ball y d) : z ∈ ball x (2*d) := by
    change dist z x < _
    linarith [dist_triangle z y x, mem_ball.mp hy, mem_ball.mp hz]
  have hbound (t : ℝ) (ht : t ∈ Ioc a b) (y : E) (hy : y ∈ ball x d) :
      ‖fderiv ℂ (k t) y‖ ≤ (M+M)/d := by
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (fun z hz => (df t z (inside hy hz)).differentiableWithinAt) _ d0
    intro z hz
    have hm (w : E) (hw : w ∈ ball x (2*d)) : ‖k t w‖ ≤ M :=
      hM (t,w) ⟨⟨ht.1.le,ht.2⟩,ball_subset_closedBall hw⟩
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hm z (inside hy hz))
      (hm y (inside hy (mem_ball_self d0))))
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have measurableD : Measurable (fun t : ℝ => fderiv ℂ (k t) x) :=
    (measurable_fderiv_with_param ℂ hc').comp (measurable_id.prodMk measurable_const)
  have result := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun y t => k t y) (F' := fun y t => fderiv ℂ (k t) y) (bound := fun _ => (M+M)/d)
    (ball_mem_nhds x d0)
    (Eventually.of_forall fun y => (G.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (show Integrable (fun t => k t x) μ from
      (G.continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableD.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy => hbound t ht y hy)
    (integrable_const _)
    (Eventually.of_forall fun t y hy => (df t y (inside hy (mem_ball_self d0))).hasFDerivAt)
  apply result.differentiableAt.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x (show 0 < 2*d by positivity)] with y hy
  rw [intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (.of_forall fun t => (he t y hy).symm)

private lemma val_diff {r R s : ℝ} (hR : 0 < R) {f : H → ℂ} (hf : HolOn f (shell r R))
    {n : ℕ} {x : firstCoords n} (hx : (x:H) ∈ good r R s) :
    DifferentiableAt ℂ (fun z : firstCoords n => circleVal f s z.val) x := by
  let U := {y : firstCoords n | y.val ∈ good r R s}
  have ho : IsOpen U := (open_good _ _ _).preimage continuous_subtype_val
  have toGood : Continuous (fun z : U => (⟨z.val.val,z.property⟩ : good r R s)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have kc : Continuous (fun p : ℝ × U => kern f s p.2.val.val p.1) :=
    (kern_cont hR hf.1).comp ((toGood.comp continuous_snd).prodMk continuous_fst)
  have kd (t : ℝ) (z : firstCoords n) (hz : z ∈ U) :
      DifferentiableAt ℂ (fun y : firstCoords n => kern f s y.val t) z := by
    let w := circleMap 0 s t
    have hn : ‖w‖ = s := circle_norm ((norm_nonneg _).trans hz.1.le) _
    have hn' : w - z.val 0 ≠ 0 := by
      intro eq
      have := congrArg norm (sub_eq_zero.mp eq)
      linarith [hz.1]
    have hm := shell_of_annulus hz hz hR hn.ge hn.le
    have hz' : replaceSlice z w ∈ {y : firstCoords (n+1) | y.val ∈ shell r R} := hm
    have oh := (open_shell r R).preimage (continuous_subtype_val (p := fun y : H => y ∈ firstCoords (n+1)))
    have hd := (hf.2 (n+1)).differentiableAt (oh.mem_nhds hz')
    have hrep : DifferentiableAt ℂ (fun y : firstCoords n => f (replace0 y.val w)) z := by
      change DifferentiableAt ℂ ((fun p : firstCoords (n+1) => f p.val) ∘ fun y => replaceSlice y w) z
      exact hd.comp z ((tailSlice n).differentiableAt.add_const (putSlice (Nat.zero_lt_succ n) w))
    have he : DifferentiableAt ℂ (fun y : firstCoords n => w-y.val 0) z :=
      (differentiableAt_const _).sub ((ev 0).comp (firstCoords n).subtypeL).differentiableAt
    exact (differentiableAt_const _).mul ((he.inv hn').mul hrep)
  simp_rw [val_eq]
  exact (differentiableAt_const _).mul (holIntegral ho _ kc kd Real.two_pi_pos.le hx)

private lemma F_hol {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : H → ℂ}
    (hf : HolOn f (shell r R)) : HolOn (F r R f) (ballH R) := by
  refine ⟨F_cont hr hrR hf, ?_⟩
  intro n x hx
  obtain ⟨s,hs⟩ := cover hr hrR hx
  apply DifferentiableAt.differentiableWithinAt
  apply (val_diff (hr.trans hrR) hf hs).congr_of_eventuallyEq
  filter_upwards [((open_good _ _ _).preimage (firstCoords n).subtypeL.continuous).mem_nhds hs] with y hy
  exact F_eq (hr.trans hrR) hf hy


private lemma agree_tail {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : H → ℂ}
    (hf : HolOn f (shell r R)) {n : ℕ} (x : firstCoords n)
    (hx : ‖(x:H)‖ < R) (hu : r < ‖tailL x‖) : F r R f x = f x := by
  obtain ⟨s,hs⟩ := cover hr hrR hx
  rw [F_eq (hr.trans hrR) hf hs]
  have H (w : ℂ) (hw : w ∈ closedBall (0:ℂ) s) : replace0 x w ∈ shell r R := by
    have hw' : ‖w‖ ≤ s := by simpa using hw
    have hsq := repl_sq x w
    refine ⟨?_,?_⟩
    · nlinarith [sq_nonneg ‖w‖, norm_nonneg (replace0 x w),sq_lt_sq' (by linarith [norm_nonneg (tailL x)]) hu]
    · nlinarith [hs.2.2, sq_le_sq' (by linarith [norm_nonneg w] : -s ≤ ‖w‖) hw']
  have hd : DifferentiableOn ℂ (fun w => f (replace0 x w)) (closedBall 0 s) :=
    fun w hw => (line_diff hf x (H w hw)).differentiableWithinAt
  have cauchy := hd.circleIntegral_sub_inv_smul (w := x.val 0) (by simpa using hs.1)
  rw [replace_self] at cauchy
  unfold circleVal
  rw [cauchy,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by simp [Real.pi_ne_zero]),one_mul]

private lemma add_axis_sq (y : H) (j : ℕ) (hy : y j = 0) (a : ℂ) :
    ‖y + put j a‖^2 = ‖y‖^2 + ‖a‖^2 := by
  have h := split_sq (y+put j a) j
  have h' : (y+put j a) j = a := by
    change y j + ev j (put j a) = a
    rw [ev_put,hy]; simp
  rw [h',add_sub_cancel_right] at h
  linarith

private lemma agree_finite {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : H → ℂ}
    (hf : HolOn f (shell r R)) {n : ℕ} (x : firstCoords n) (hx : x.val ∈ shell r R) :
    F r R f x = f x := by
  let j := n+1
  let base : firstCoords (n+2) := ⟨tailL x, inc_mem (Nat.le_succ _) (tailSlice n x).property⟩
  let curve := fun t : ℂ => base + putSlice (show 0 < n+2 by omega) (x.val 0*cos t) +
    putSlice (show j < n+2 by dsimp [j]; omega) (x.val 0*sin t)
  have cd : Differentiable ℂ curve := by
    dsimp only [curve]
    fun_prop
  have cv (t : ℂ) : (curve t:H) =
      replace0 x (x.val 0*cos t) + put j (x.val 0*sin t) := rfl
  have cz : (curve 0:H) = x := by rw [cv]; simp [replace_self]
  have jpos : j ≠ 0 := by dsimp [j]; omega
  have hjj (a : ℂ) : replace0 x a j = 0 := by
    change x.val j - ev j (put 0 (x.val 0)) + ev j (put 0 a) = 0
    simp only [ev_put,if_neg jpos,x.property j (Nat.le_succ _),sub_zero,add_zero]
  have norms (a : ℝ) : ‖(curve (a : ℂ):H)‖ = ‖(x:H)‖ := by
    have h := repl_sq x.val (x.val 0)
    rw [replace_self] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cv, add_axis_sq _ _ (hjj _), repl_sq]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [norm_mul,Complex.norm_real, Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq a, congrArg (fun y : ℝ => ‖x.val 0‖^2*y) (Real.sin_sq_add_cos_sq a)]
  let U := {t : ℂ | (curve t:H) ∈ shell r R}
  have cval := (firstCoords (n+2)).subtypeL.continuous.comp cd.continuous
  have ou : IsOpen U := (open_shell _ _).preimage cval
  have real_mem (a : ℝ) : (a : ℂ) ∈ U := by change r < ‖(curve (a : ℂ):H)‖ ∧ _; simpa [norms] using hx
  let V := connectedComponentIn U 0
  have ov : IsOpen V := ou.connectedComponentIn
  have incV : V ⊆ U := connectedComponentIn_subset _ _
  have rV : range (Complex.ofReal) ⊆ V :=
    (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn ⟨0,by simp⟩
      (by rintro _ ⟨a,rfl⟩; exact real_mem a)
  have ana {D : Set H} {g : H → ℂ} (hd : HolOn g D) (od : IsOpen D) (iv : shell r R ⊆ D) :
      AnalyticOnNhd ℂ (fun t => g (curve t)) V := by
    apply DifferentiableOn.analyticOnNhd _ ov
    intro t ht
    have mem : curve t ∈ {y : firstCoords (n+2) | (y:H) ∈ D} := iv (incV ht)
    have h' := (hd.2 (n+2)).differentiableAt ((od.preimage (firstCoords _).subtypeL.continuous).mem_nhds mem)
    exact (h'.comp t (cd t)).differentiableWithinAt
  let t0 : ℂ := (Real.pi/2 : ℝ)
  have tV : t0 ∈ V := rV ⟨_,rfl⟩
  have zero_at : (curve t0 : H) 0 = 0 := by
    rw [cv]
    change tailL x 0 + ev 0 (put 0 (x.val 0*cos t0)) + ev 0 (put j (x.val 0*sin t0)) = 0
    rw [ev_put,ev_put,if_neg jpos.symm]
    simp [tail_zero,t0]
  have tail_id : tailL (curve t0) = (curve t0:H) := by
    change _ - put 0 ((curve t0:H) 0) = _
    rw [zero_at,map_zero,sub_zero]
    rfl
  have tgood : r < ‖tailL (curve t0)‖ := by rw [tail_id]; exact (incV tV).1
  have event : (fun t => F r R f (curve t)) =ᶠ[𝓝 t0] (fun t => f (curve t)) := by
    have oo := isOpen_lt (f := fun _ => r) (g := fun t => ‖tailL (curve t)‖) continuous_const
      ((tailL.continuous.comp cval).norm)
    filter_upwards [ov.mem_nhds tV, oo.mem_nhds tgood] with t ht ht'
    exact agree_tail hr hrR hf _ (incV ht).2 ht'
  have ha := ana (F_hol hr hrR hf) (isOpen_lt continuous_norm continuous_const) (fun _ hx => hx.2)
  have hb := ana hf (open_shell r R) (Subset.rfl)
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_connectedComponentIn tV event
  simpa only [cz] using eq (rV ⟨0,Complex.ofReal_zero⟩)

end ShellExtension

theorem OMA.solution : type_of% @OMA.S_mo_455525.main := by
  intro r R hr hr1 h1R f hf
  have hrR := hr1.trans h1R
  refine ⟨ShellExtension.F r R f, ShellExtension.F_hol hr hrR hf, ?_⟩
  intro x hx
  have hlim := ShellExtension.trunc_lim x
  have oo := (ShellExtension.open_shell r R).mem_nhds hx
  have ca := hf.1.continuousAt oo
  have ob : ShellExtension.ballH R ∈ 𝓝 x := (isOpen_lt continuous_norm continuous_const).mem_nhds hx.2
  have cb := (ShellExtension.F_cont hr hrR hf).continuousAt ob
  apply tendsto_nhds_unique (cb.tendsto.comp hlim)
  apply (ca.tendsto.comp hlim).congr'
  filter_upwards [hlim.eventually oo] with n hn
  exact (ShellExtension.agree_finite hr hrR hf ⟨_, ShellExtension.trunc_mem x n⟩ hn).symm

