import OMAStatements.S_mo_458433

open OMA.S_mo_458433

namespace AlternatingProof

private theorem tick_too_short (a b : ℝ) (n : ℕ) (isA : Bool) (c : ℕ) (h : n < c) :
    tickMass a b n isA c = 0 := by
  induction n generalizing isA c with
  | zero => simp [tickMass, h.ne']
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      rw [tickMass, ih _ _ (by omega), ih _ _ (by omega)]
      ring

private theorem tick_no_success (a b : ℝ) (n : ℕ) (isA : Bool) :
    tickMass a b n isA 0 = (1 - chance a b isA) ^ n := by
  induction n with
  | zero => simp [tickMass]
  | succ n ih => rw [tickMass, ih, pow_succ']

private theorem run_more_failures (a b : ℝ) (f c : ℕ) (isA : Bool) :
    runMass a b (c + 1) isA (f + 1) =
      (1 - chance a b isA) * runMass a b (c + 1) isA f +
        chance a b isA * runMass a b c (!isA) (f + 1) := by
  simp only [runMass]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  have hsum : (∑ j ∈ Finset.range (f + 1), (1 - chance a b isA) ^ (j + 1) *
      runMass a b c (!isA) (f + 1 - (j + 1))) =
        (1 - chance a b isA) * ∑ j ∈ Finset.range (f + 1),
          (1 - chance a b isA) ^ j * runMass a b c (!isA) (f - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show f + 1 - (j + 1) = f - j by omega, pow_succ', mul_assoc]
  rw [hsum]
  ring

private theorem tick_runs (a b : ℝ) (f c : ℕ) (isA : Bool) :
    tickMass a b (f + c) isA c = runMass a b c isA f := by
  induction f generalizing c isA with
  | zero =>
    induction c generalizing isA with
    | zero => simp [tickMass, runMass]
    | succ c ih =>
      have hdone : tickMass a b c (!isA) c = runMass a b c (!isA) 0 := by
        simpa only [Nat.zero_add] using ih (!isA)
      rw [Nat.zero_add, tickMass, runMass, tick_too_short a b c isA (c + 1) (by omega)]
      simp [hdone]
  | succ f ih =>
    induction c generalizing isA with
    | zero => simpa [runMass] using tick_no_success a b (f + 1) isA
    | succ c ihc =>
      rw [show f + 1 + (c + 1) = (f + (c + 1)) + 1 by omega, tickMass, ih (c + 1) isA]
      rw [show tickMass a b (f + (c + 1)) (!isA) c = runMass a b c (!isA) (f + 1) by
        rw [show f + (c + 1) = (f + 1) + c by omega, ihc]]
      exact (run_more_failures a b f c isA).symm

private theorem uniform_survival (R rate T : ℝ) (hR : R ≠ 0) :
    (∑' n : ℕ, poissonMass R T n * (1 - rate / R) ^ n) = Real.exp (-(rate * T)) := by
  let z := (R * T) * (1 - rate / R)
  have hz : -(R * T) + z = -(rate * T) := by
    dsimp [z]
    field_simp [hR]
    ring
  calc
    _ = ∑' n : ℕ, Real.exp (-(R * T)) * (z ^ n / (n.factorial : ℝ)) := by
      apply tsum_congr
      intro n
      simp only [poissonMass, z, mul_pow]
      ring
    _ = _ := by
      have hexp : NormedSpace.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℝ) :=
        congrFun NormedSpace.exp_eq_tsum_div z
      rw [tsum_mul_left, ← hexp, ← Real.exp_eq_exp_ℝ, ← Real.exp_add, hz]

private theorem tick_bounds (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (n : ℕ) (isA : Bool) (c : ℕ) :
    0 ≤ tickMass a b n isA c ∧ tickMass a b n isA c ≤ 1 := by
  have hp (p : Bool) : 0 ≤ chance a b p ∧ chance a b p ≤ 1 := by
    cases p <;> simpa [chance]
  induction n generalizing isA c with
  | zero =>
    unfold tickMass
    split <;> constructor <;> norm_num
  | succ n ih =>
    have h₀ := (hp isA).1
    have h₁ := (hp isA).2
    have hq := sub_nonneg.mpr h₁
    cases c with
    | zero =>
      rw [tickMass]
      exact ⟨mul_nonneg hq (ih isA 0).1, by
        calc
          _ ≤ (1 - chance a b isA) * 1 := mul_le_mul_of_nonneg_left (ih isA 0).2 hq
          _ ≤ _ := by linarith⟩
    | succ c =>
      rw [tickMass]
      refine ⟨add_nonneg (mul_nonneg hq (ih isA (c+1)).1) (mul_nonneg h₀ (ih (!isA) c).1), ?_⟩
      calc
        _ ≤ (1 - chance a b isA) * 1 + chance a b isA * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih isA (c+1)).2 hq)
            (mul_le_mul_of_nonneg_left (ih (!isA) c).2 h₀)
        _ = _ := by ring

private theorem poisson_summable (R T : ℝ) : Summable (poissonMass R T) := by
  have h := (NormedSpace.expSeries_div_summable (R * T)).mul_left (Real.exp (-(R * T)))
  change Summable (fun n : ℕ => Real.exp (-(R * T)) * (R * T) ^ n / (n.factorial : ℝ))
  simpa only [mul_div_assoc] using h

private theorem joint_summable (rateA rateB T : ℝ) (a b : ℕ)
    (ha : 0 < rateA) (hb : 0 < rateB) (ht : 0 ≤ T) :
    Summable (jointTerm rateA rateB T a b) := by
  let R := rateA + rateB
  have hR : 0 < R := add_pos ha hb
  have hP (n : ℕ) : 0 ≤ poissonMass R T n := by unfold poissonMass; positivity
  by_cases hv : a = b ∨ a = b + 1
  · have hA : 0 ≤ rateA / R ∧ rateA / R ≤ 1 :=
      ⟨div_nonneg ha.le hR.le, (div_le_one hR).2 (by dsimp [R]; linarith)⟩
    have hB : 0 ≤ rateB / R ∧ rateB / R ≤ 1 :=
      ⟨div_nonneg hb.le hR.le, (div_le_one hR).2 (by dsimp [R]; linarith)⟩
    refine Summable.of_nonneg_of_le ?_ ?_ (poisson_summable R T)
    · intro n
      simp only [jointTerm, if_pos hv]
      exact mul_nonneg (hP n) (tick_bounds _ _ hA hB n true (a+b)).1
    · intro n
      simp only [jointTerm, if_pos hv]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (tick_bounds _ _ hA hB n true (a+b)).2 (hP n)
  · have hz : jointTerm rateA rateB T a b = fun _ => 0 := by
      funext n
      simp [jointTerm, hv]
    rw [hz]
    exact summable_zero

private theorem tick_normalized (a b : ℝ) (n : ℕ) (isA : Bool) :
    (∑ c ∈ Finset.range (n + 1), tickMass a b n isA c) = 1 := by
  induction n generalizing isA with
  | zero => simp [tickMass]
  | succ n ih =>
    have hstep :
        (∑ c ∈ Finset.range (n + 1 + 1), tickMass a b (n + 1) isA c) =
          (1 - chance a b isA) * (∑ c ∈ Finset.range (n + 1 + 1), tickMass a b n isA c) +
            chance a b isA * (∑ c ∈ Finset.range (n + 1), tickMass a b n (!isA) c) := by
      rw [Finset.sum_range_succ' (fun c => tickMass a b (n + 1) isA c) (n + 1),
        Finset.sum_range_succ' (fun c => tickMass a b n isA c) (n + 1)]
      simp only [tickMass, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have htruncate :
        (∑ c ∈ Finset.range (n + 1 + 1), tickMass a b n isA c) =
          ∑ c ∈ Finset.range (n + 1), tickMass a b n isA c := by
      rw [Finset.sum_range_succ, tick_too_short a b n isA (n + 1) (by omega), add_zero]
    rw [hstep, htruncate, ih, ih]
    ring

theorem solution : type_of% @OMA.S_mo_458433.main := by
  refine ⟨uniform_survival, tick_normalized, ?_⟩
  intro rateA rateB T a b ha hb ht
  refine ⟨joint_summable rateA rateB T a b ha hb ht, ?_⟩
  by_cases hv : a = b ∨ a = b + 1
  · rw [if_pos hv]
    apply tsum_congr
    intro n
    simp only [jointTerm, if_pos hv]
    by_cases hc : a + b ≤ n
    · rw [if_pos hc]
      congr 1
      simpa only [Nat.sub_add_cancel hc] using
        tick_runs (rateA / (rateA + rateB)) (rateB / (rateA + rateB)) (n - (a + b)) (a + b) true
    · rw [if_neg hc, tick_too_short _ _ n true (a + b) (lt_of_not_ge hc), mul_zero]
  · simp [jointTerm, hv]

end AlternatingProof

theorem OMA.solution : type_of% @OMA.S_mo_458433.main := AlternatingProof.solution

