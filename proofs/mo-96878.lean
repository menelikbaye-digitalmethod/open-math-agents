import OMAStatements.S_mo_96878

namespace VacationQueueProof

noncomputable section

open MeasureTheory OMA.S_mo_96878
open scoped BigOperators

private theorem firstService_after_arrival (h r : ℝ) (vacations : List ℝ) :
    r ≤ firstService h vacations r := by
  induction vacations generalizing r with
  | nil => rfl
  | cons v remaining ih =>
      unfold firstService
      split
      · exact le_max_left r v
      · linarith [ih (r-(v+h))]

/-- Once the finite prefix reaches the first arrival, any later vacation
lengths are irrelevant. This permits exact bounded-time evaluation with any
arrival law, conditioning on its residual time. -/
private theorem firstService_no_future_dependence (h r : ℝ) (vacations after : List ℝ)
    (positive : 0 < r) (covered : r ≤ (vacations.map (fun v => v+h)).sum) :
    firstService h (vacations ++ after) r = firstService h vacations r := by
  induction vacations generalizing r with
  | nil => simp at covered; linarith
  | cons v remaining ih =>
      simp only [List.map_cons, List.sum_cons] at covered
      simp only [List.cons_append, firstService]
      by_cases inPhase : r ≤ v+h
      · simp [inPhase]
      · simp only [if_neg inPhase]
        rw [ih (r-(v+h)) (by linarith [lt_of_not_ge inPhase]) (by linarith)]

private theorem firstService_wait_bound (h r B : ℝ) (vacations : List ℝ)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (bounded : ∀ v ∈ vacations, v ≤ B) :
    firstService h vacations r - r ≤ B := by
  induction vacations generalizing r with
  | nil => simpa [firstService] using hB
  | cons v remaining ih =>
      rw [firstService]
      split
      · exact (sub_le_iff_le_add).mpr
          (max_le (by linarith) (by linarith [bounded v (List.mem_cons_self)]))
      · rename_i hElse
        have step := ih (r-(v+h)) (by linarith [lt_of_not_ge hElse])
          (fun t ht => bounded t (List.mem_cons_of_mem _ ht))
        linarith

private theorem poissonPgf (a z : ℝ) :
    (∑' n : ℕ, Real.exp (-a) * (a^n / (n.factorial : ℝ)) * z^n) =
      Real.exp (-a*(1-z)) := by
  have it (x : ℝ) : (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
    have asAlg := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x
    simpa only [Real.exp_eq_exp_ℝ] using asAlg.symm
  calc
    _ = ∑' n : ℕ, Real.exp (-a) * ((a*z)^n / (n.factorial : ℝ)) := by
      apply tsum_congr
      intro n
      rw [mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, it, ← Real.exp_add]
      congr 1
      ring

private theorem phaseWait_integral (rate v : ℝ) (hrate : 0 < rate) :
    (∫ r in (0:ℝ)..v, (v-r) * (rate * Real.exp (-rate*r))) = phaseWait rate v := by
  let F := fun r : ℝ => (r-v+1/rate)*Real.exp (-rate*r)
  have d (r : ℝ) : HasDerivAt F ((v-r)*(rate*Real.exp (-rate*r))) r := by
    have dl : HasDerivAt (fun y : ℝ => y-v+1/rate) 1 r :=
      ((hasDerivAt_id r).sub_const v).add_const (1/rate)
    have de : HasDerivAt (fun y : ℝ => Real.exp (-rate*y)) (Real.exp (-rate*r) * (-rate)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-rate)).exp
    have dm : HasDerivAt F (1 * Real.exp (-rate*r) +
        (r-v+1/rate) * (Real.exp (-rate*r) * (-rate))) r :=
      dl.mul de
    have eq : 1 * Real.exp (-rate*r) + (r-v+1/rate) * (Real.exp (-rate*r) * (-rate)) =
        (v-r) * (rate*Real.exp (-rate*r)) := by
      field_simp [hrate.ne']
      ring
    rwa [eq] at dm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)]
  · unfold F phaseWait noArrival
    simp only [sub_self, zero_add, mul_zero, Real.exp_zero, mul_one]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem phaseIdle_integral (rate h v : ℝ) (hrate : 0 < rate) :
    v + (∫ t in v..(v+h), Real.exp (-rate*t)) = phaseIdle rate h v := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-rate*t)/rate)
  have d (r : ℝ) : HasDerivAt F (Real.exp (-rate*r)) r := by
    have de : HasDerivAt (fun y : ℝ => Real.exp (-rate*y)) (Real.exp (-rate*r) * (-rate)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-rate)).exp
    have dh : HasDerivAt F (-(Real.exp (-rate*r) * (-rate) / rate)) r :=
      (de.div_const rate).neg
    have eq : -(Real.exp (-rate*r) * (-rate) / rate) = Real.exp (-rate*r) := by
      field_simp [hrate.ne']
    rwa [eq] at dh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)]
  · unfold F phaseIdle noArrival miss
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem repeated (a b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) : repeatReward a b = a / (1-b) := by
  rw [repeatReward, tsum_mul_right, tsum_geometric_of_lt_one hb hb']
  ring

private theorem cycle_formula (a₀ b₀ a b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    departureCycle a₀ b₀ a b = a₀ + b₀*a/(1-b) := by
  rw [departureCycle, repeated a b hb hb']
  ring

private theorem pgf_at_one (rate h v : ℝ) : phasePgf rate h v 1 = 1-miss rate h v := by
  simp [phasePgf]

private theorem weightedPgf_at_one {V : Type*} [Fintype V] (rate h : ℝ) (w duration : V → ℝ) (normal : ∑ s, w s = 1) :
      meanFor w (fun s => phasePgf rate h (duration s) 1) = 1 - meanFor w (fun s => miss rate h (duration s)) := by
  simp [meanFor, pgf_at_one, mul_sub, Finset.sum_sub_distrib, normal]

private theorem normalizedPgf {F R : Type*} [Fintype F] [Fintype R]
    (p₀ : F → ℝ) (p : R → ℝ) (v₀ : F → ℝ) (v : R → ℝ)
    (u₀ : ∑ f, p₀ f = 1) (u : ∑ r, p r = 1) (rate h : ℝ)
    (b0 : 0 ≤ meanFor p (fun r => miss rate h (v r)))
    (b1 : meanFor p (fun r => miss rate h (v r)) < 1) :
    departureCycle (meanFor p₀ (fun f => phasePgf rate h (v₀ f) 1))
      (meanFor p₀ (fun f => miss rate h (v₀ f)))
      (meanFor p (fun r => phasePgf rate h (v r) 1))
      (meanFor p (fun r => miss rate h (v r))) = 1 := by
  rw [cycle_formula _ _ _ _ b0 b1, weightedPgf_at_one rate h p₀ v₀ u₀,
    weightedPgf_at_one rate h p v u]
  have ne : 1 - meanFor p (fun r => miss rate h (v r)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt b1)
  field_simp
  ring

/-- A renewal-reward calculation for the workload gives the drift and arrival
relations appearing as premises here. The cycle duration is the idle duration
divided by one minus the load. -/
private theorem waiting_from_workload (rate serviceSecond load idle cycle squaredVacation workload wait : ℝ)
    (hload : load < 1) (hidle : 0 < idle)
    (cycleLength : cycle = idle/(1-load))
    (workloadBalance :
      (1-load)*workload = rate*serviceSecond/2 + load*squaredVacation/(2*cycle))
    (arrivalWait : wait = workload + squaredVacation/(2*cycle)) :
    wait = rate*serviceSecond/(2*(1-load)) + squaredVacation/(2*idle) := by
  have slack : 0 < 1-load := by linarith
  have hcycle : 0 < cycle := by rw [cycleLength]; positivity
  have dep : workload =
      (rate*serviceSecond/2 + load*squaredVacation/(2*cycle))/(1-load) := by
    apply (eq_div_iff slack.ne').2
    simpa [mul_comm] using workloadBalance
  rw [arrivalWait, dep, cycleLength]
  field_simp [slack.ne', hidle.ne']
  ring

private theorem penalty_from_cycles
    (rate firstMean firstSecond regularMean regularSecond firstQuiet regularQuiet y : ℝ)
    (hb0 : 0 ≤ y*regularQuiet) (hb1 : y*regularQuiet < 1)
    (hrate : 0 < rate) :
    departureCycle firstSecond (y*firstQuiet) regularSecond (y*regularQuiet) /
      (2 * departureCycle (firstMean + firstQuiet*(1-y)/rate) (y*firstQuiet)
        (regularMean + regularQuiet*(1-y)/rate) (y*regularQuiet)) =
    penalty rate firstMean firstSecond regularMean regularSecond firstQuiet regularQuiet y := by
  have slack : 0 < 1-y*regularQuiet := sub_pos.mpr hb1
  have reformIdle :
      (firstMean + firstQuiet*(1-y)/rate) + (y*firstQuiet)*(regularMean + regularQuiet*(1-y)/rate) /
        (1-y*regularQuiet) =
      (firstMean * (1-y*regularQuiet) + firstQuiet * (y*regularMean + (1-y)/rate)) /
        (1-y*regularQuiet) := by
    field_simp [hrate.ne', slack.ne']
    ring
  have reformSecond :
      firstSecond + (y*firstQuiet)*regularSecond/(1-y*regularQuiet) =
      (firstSecond*(1-y*regularQuiet) + y*firstQuiet*regularSecond)/(1-y*regularQuiet) := by
    field_simp [slack.ne']
  rw [cycle_formula _ _ _ _ hb0 hb1, cycle_formula _ _ _ _ hb0 hb1, reformIdle, reformSecond]
  unfold penalty
  rw [← mul_div_assoc, div_div_div_cancel_right₀ slack.ne']

/-- An affine numerator and denominator give a global tuning rule. The
sign controlling the order is independent of the selected observation time. -/
private theorem affine_ratio_compare (n₀ n₁ d₀ d₁ x y : ℝ)
    (hx : 0 < d₀+d₁*x) (hy : 0 < d₀+d₁*y) :
    (n₀+n₁*x)/(d₀+d₁*x) < (n₀+n₁*y)/(d₀+d₁*y) ↔
      0 < (y-x)*(n₁*d₀-n₀*d₁) := by
  rw [div_lt_div_iff₀ hx hy, ← sub_pos]
  have expand :
      (n₀+n₁*y)*(d₀+d₁*x) - (n₀+n₁*x)*(d₀+d₁*y) = (y-x)*(n₁*d₀-n₀*d₁) := by ring
  rw [expand]

/-- With an exceptional first vacation of length ten and all later vacations
of length one, longer monitoring strictly increases the steady-state delay
penalty for Poisson arrivals of unit rate. The ordinary M/G/1 term is constant. -/
private theorem longer_monitor_worse (h₁ h₂ : ℝ) (h1 : 0 ≤ h₁) (h12 : h₁ < h₂) :
    penalty 1 10 100 1 1 (Real.exp (-10)) (Real.exp (-1)) (Real.exp (-h₁)) <
      penalty 1 10 100 1 1 (Real.exp (-10)) (Real.exp (-1)) (Real.exp (-h₂)) := by
  let l₀ := Real.exp (-10)
  let l := Real.exp (-1)
  let x := Real.exp (-h₁)
  let y := Real.exp (-h₂)
  have yl : y < x := Real.exp_lt_exp.mpr (by linarith)
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y ≤ 1 := yl.le.trans x1
  have l0 : 0 < l := Real.exp_pos _
  have l1 : l < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have l₀pos : 0 < l₀ := Real.exp_pos _
  have l₀cap : l₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have lower : (1:ℝ)/3 < l := by
    change (1:ℝ)/3 < Real.exp (-(1:ℝ))
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three
  have openDen (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      0 < 2*(10+l₀) + (-20*l)*t := by
    have lt := mul_le_mul_of_nonneg_right ht1 l0.le
    have equal : 2*(10+l₀) + (-20*l)*t = 20*(1-t*l)+2*l₀ := by ring
    rw [equal]
    have tl : t*l < 1 := by linarith
    positivity
  have sign : (l₀-100*l)*(2*(10+l₀)) - 100*(-20*l) < 0 := by
    have core : 2*(10+l₀-100*l) < 0 := by linarith
    have neg := mul_neg_of_pos_of_neg l₀pos core
    have re :
        (l₀-100*l)*(2*(10+l₀)) - 100*(-20*l) = l₀*(2*(10+l₀-100*l)) := by ring
    rw [re]
    exact neg
  have strict := (affine_ratio_compare 100 (l₀-100*l) (2*(10+l₀)) (-20*l) x y
    (openDen x x0.le x1) (openDen y y0.le y1)).2
    (mul_pos_of_neg_of_neg (sub_neg.mpr yl) sign)
  have eq (t : ℝ) :
      penalty 1 10 100 1 1 l₀ l t =
        (100+(l₀-100*l)*t)/(2*(10+l₀)+(-20*l)*t) := by
    unfold penalty
    congr 1 <;> ring
  change penalty 1 10 100 1 1 l₀ l x < penalty 1 10 100 1 1 l₀ l y
  simpa only [eq] using strict

end

end VacationQueueProof

open VacationQueueProof in
theorem OMA.solution : type_of% @OMA.S_mo_96878.main :=
  ⟨firstService_after_arrival, firstService_no_future_dependence, firstService_wait_bound,
    poissonPgf, phaseWait_integral, phaseIdle_integral, cycle_formula, @normalizedPgf,
    waiting_from_workload, penalty_from_cycles, affine_ratio_compare, longer_monitor_worse⟩
