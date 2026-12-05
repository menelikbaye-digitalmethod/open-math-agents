import OMAStatements.S_mo_479673

/-!
# MathOverflow 479673: Doob's upcrossing bound is attained

For every `a < b` there is a discrete-time martingale with `a < X_0 < b` for which
`(b - a) E[U_3(a, b)] = E[(a - X_3)⁺]` and `E[U_3(a, b)] > 0`.

Take two fair coins and put `d = (b - a) / 3`. The path starts at `a + d`. If the first coin shows
heads it moves to `a`, otherwise to `a + 2 d`, where it stays. From `a` the second coin sends it to
`b` (heads) or to `2 a - b` (tails), where it stays. This is a martingale for the filtration of the
two coins. Only the path heads-heads has an upcrossing of `[a, b]`, exactly one, completed at time 2,
so `E[U_3(a, b)] = 1/4`. Only the path heads-tails ends below `a`, at distance `b - a`, so
`E[(a - X_3)⁺] = (b - a) / 4`.
-/

namespace OMA
open MeasureTheory

noncomputable def Xp (a b : ℝ) : ℕ → Bool × Bool → ℝ
  | 0 => fun _ => a + (b - a) / 3
  | 1 => fun ω => if ω.1 then a else a + 2 * (b - a) / 3
  | _ + 2 => fun ω => if ω.1 then (if ω.2 then b else 2 * a - b) else a + 2 * (b - a) / 3

noncomputable def muU : Measure (Bool × Bool) := (PMF.uniformOfFintype (Bool × Bool)).toMeasure

theorem isProb_muU : IsProbabilityMeasure muU := by
  unfold muU
  infer_instance

def filt : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq := fun n => match n with
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst ⊤
    | _ + 2 => inferInstance
  mono' := by
    intro i j hij
    match i, j, hij with
    | 0, _, _ => exact bot_le
    | 1, 0, h => omega
    | 1, 1, _ => exact le_rfl
    | 1, _ + 2, _ => exact measurable_fst.comap_le
    | _ + 2, 0, h => omega
    | _ + 2, 1, h => omega
    | _ + 2, _ + 2, _ => exact le_rfl
  le' := by
    intro i
    match i with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl

theorem integral_muU (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂muU = (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  unfold muU
  rw [PMF.integral_eq_sum]
  simp [Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
  ring

theorem adapted_Xp (a b : ℝ) : StronglyAdapted filt (Xp a b) := by
  intro n
  match n with
  | 0 => exact stronglyMeasurable_const
  | 1 =>
    have h : Xp a b 1 = (fun t : Bool => if t then a else a + 2 * (b - a) / 3) ∘ Prod.fst := rfl
    rw [h]
    exact ((measurable_of_finite _).comp (comap_measurable Prod.fst)).stronglyMeasurable
  | n + 2 =>
    have h : Measurable (Xp a b (n + 2)) := measurable_of_finite _
    exact h.stronglyMeasurable

theorem martingale_Xp (a b : ℝ) : Martingale (Xp a b) filt muU := by
  have := isProb_muU
  refine martingale_of_setIntegral_eq_succ (adapted_Xp a b) (fun i => Integrable.of_finite) ?_
  intro i s hs
  match i with
  | 0 =>
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
    · simp
    · rw [Measure.restrict_univ, integral_muU, integral_muU]
      simp only [Xp]
      norm_num
      ring
  | 1 =>
    obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have hm : MeasurableSet (Prod.fst ⁻¹' t : Set (Bool × Bool)) := (Set.toFinite _).measurableSet
    rw [← integral_indicator hm, ← integral_indicator hm, integral_muU, integral_muU]
    by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;>
      simp [Set.indicator, Xp, h1, h2] <;> ring
  | _ + 2 => rfl


/-- The first time in `[n, m]` at which the path is in `s`. -/
theorem hit_eq {Ω : Type} {u : ℕ → Ω → ℝ} {s : Set ℝ} {n m k : ℕ} {ω : Ω}
    (hnk : n ≤ k) (hkm : k ≤ m) (hk : u k ω ∈ s) (hbefore : ∀ j, n ≤ j → j < k → u j ω ∉ s) :
    hittingBtwn u s n m ω = k := by
  refine le_antisymm (hittingBtwn_le_of_mem hnk hkm hk) ?_
  by_contra hcon
  have hlt := not_le.1 hcon
  have hex : ∃ j ∈ Set.Icc n m, u j ω ∈ s := ⟨k, ⟨hnk, hkm⟩, hk⟩
  exact hbefore _ (le_hittingBtwn (hnk.trans hkm) ω) hlt (hittingBtwn_mem_set hex)

/-- If the path avoids `s` on `[n, m]`, the hitting time is `m`. -/
theorem hit_end {Ω : Type} {u : ℕ → Ω → ℝ} {s : Set ℝ} {n m : ℕ} {ω : Ω}
    (hnone : ∀ j, n ≤ j → j ≤ m → u j ω ∉ s) : hittingBtwn u s n m ω = m := by
  classical
  simp only [hittingBtwn]
  rw [if_neg]
  rintro ⟨j, ⟨h1, h2⟩, h3⟩
  exact hnone j h1 h2 h3

/-- Counting the upcrossings before time 3 from the first three crossing times. -/
theorem ups_three {Ω : Type} {a b : ℝ} (hab : a < b) (f : ℕ → Ω → ℝ) (ω : Ω) :
    upcrossingsBefore a b f 3 ω =
      (if upperCrossingTime a b f 3 1 ω < 3 then 1 else 0) +
      (if upperCrossingTime a b f 3 2 ω < 3 then 1 else 0) +
      (if upperCrossingTime a b f 3 3 ω < 3 then 1 else 0) := by
  classical
  rw [upcrossingsBefore_eq_sum hab]
  have h : Finset.Ico 1 (3 + 1) = {1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  ring

/-- The first crossing time is the first time at or above `b` after the first time at or below `a`. -/
theorem uct_one {Ω : Type} (a b : ℝ) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    upperCrossingTime a b f N 1 ω =
      hittingBtwn f (Set.Ici b) (hittingBtwn f (Set.Iic a) 0 N ω) N ω := by
  rw [upperCrossingTime_succ, upperCrossingTime_zero]
  rfl

/-- On the path down-then-up there is exactly one upcrossing. -/
theorem ups_tt {a b : ℝ} (hab : a < b) : upcrossingsBefore a b (Xp a b) 3 (true, true) = 1 := by
  have h1 : upperCrossingTime a b (Xp a b) 3 1 (true, true) = 2 := by
    rw [uct_one]
    have hl : hittingBtwn (Xp a b) (Set.Iic a) 0 3 (true, true) = 1 := by
      refine hit_eq (by norm_num) (by norm_num) (by simp [Xp]) ?_
      intro j _ hj
      interval_cases j
      simp only [Xp, Set.mem_Iic, not_le]
      linarith
    rw [hl]
    refine hit_eq (by norm_num) (by norm_num) (by simp [Xp]) ?_
    intro j hj1 hj2
    interval_cases j
    simp only [Xp, Set.mem_Ici, not_le]
    simpa using hab
  have h2 : upperCrossingTime a b (Xp a b) 3 2 (true, true) = 3 := by
    rw [upperCrossingTime_succ, h1]
    have hl : lowerCrossingTimeAux a (Xp a b) 2 3 (true, true) = 3 := by
      refine hit_end ?_
      intro j hj1 hj2
      interval_cases j <;> simp only [Xp, Set.mem_Iic, not_le] <;> simpa using hab
    rw [hl]
    exact hittingBtwn_of_le le_rfl
  have h3 : upperCrossingTime a b (Xp a b) 3 3 (true, true) = 3 :=
    upperCrossingTime_stabilize (by norm_num) h2
  rw [ups_three hab, h1, h2, h3]
  norm_num

/-- On the path down-then-down there is no upcrossing. -/
theorem ups_tf {a b : ℝ} (hab : a < b) : upcrossingsBefore a b (Xp a b) 3 (true, false) = 0 := by
  have h1 : upperCrossingTime a b (Xp a b) 3 1 (true, false) = 3 := by
    rw [uct_one]
    have hl : hittingBtwn (Xp a b) (Set.Iic a) 0 3 (true, false) = 1 := by
      refine hit_eq (by norm_num) (by norm_num) (by simp [Xp]) ?_
      intro j _ hj
      interval_cases j
      simp only [Xp, Set.mem_Iic, not_le]
      linarith
    rw [hl]
    refine hit_end ?_
    intro j hj1 hj2
    interval_cases j <;> simp [Xp] <;> linarith
  have h2 : upperCrossingTime a b (Xp a b) 3 2 (true, false) = 3 :=
    upperCrossingTime_stabilize (by norm_num) h1
  have h3 : upperCrossingTime a b (Xp a b) 3 3 (true, false) = 3 :=
    upperCrossingTime_stabilize (by norm_num) h1
  rw [ups_three hab, h1, h2, h3]
  norm_num

/-- On the paths that go up first there is no upcrossing. -/
theorem ups_f {a b : ℝ} (hab : a < b) (t : Bool) :
    upcrossingsBefore a b (Xp a b) 3 (false, t) = 0 := by
  have h1 : upperCrossingTime a b (Xp a b) 3 1 (false, t) = 3 := by
    rw [uct_one]
    have hl : hittingBtwn (Xp a b) (Set.Iic a) 0 3 (false, t) = 3 := by
      refine hit_end ?_
      intro j hj1 hj2
      interval_cases j <;> simp [Xp] <;> linarith
    rw [hl]
    exact hittingBtwn_of_le le_rfl
  have h2 : upperCrossingTime a b (Xp a b) 3 2 (false, t) = 3 :=
    upperCrossingTime_stabilize (by norm_num) h1
  have h3 : upperCrossingTime a b (Xp a b) 3 3 (false, t) = 3 :=
    upperCrossingTime_stabilize (by norm_num) h1
  rw [ups_three hab, h1, h2, h3]
  norm_num

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_479673.main := by
  intro a b hab
  refine ⟨Bool × Bool, inferInstance, OMA.muU, OMA.isProb_muU, OMA.filt, OMA.Xp a b, 3,
    OMA.martingale_Xp a b, ?_, ?_, ?_⟩
  · intro ω
    simp only [OMA.Xp]
    constructor <;> linarith
  · simp only [OMA.integral_muU, OMA.ups_tt hab, OMA.ups_tf hab, OMA.ups_f hab]
    norm_num
  · have e1 : max (a - b) 0 = 0 := max_eq_right (by linarith)
    simp only [OMA.integral_muU, OMA.ups_tt hab, OMA.ups_tf hab, OMA.ups_f hab, OMA.Xp,
      if_true, Bool.false_eq_true, if_false, e1]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ a - (2 * a - b)),
      max_eq_right (by linarith : a - (a + 2 * (b - a) / 3) ≤ 0)]
    norm_num
    ring
