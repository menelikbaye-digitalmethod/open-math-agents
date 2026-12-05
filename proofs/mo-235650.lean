import OMAStatements.S_mo_235650

namespace FiniteIsingUpdates

noncomputable section

theorem blend_le {p l r z : ℝ} (a0 : 0 ≤ p) (a1 : p ≤ 1) (lbound : l ≤ z)
    (rbound : r ≤ z) : blend p l r ≤ z := by
  unfold blend
  linarith [mul_le_mul_of_nonneg_left lbound (sub_nonneg.mpr a1),
    mul_le_mul_of_nonneg_left rbound a0]

theorem step_mono (q : Policy) (hq : admissible q) {f g : State → ℝ} (h : ∀ s, f s ≤ g s)
    (s : State) : step q f s ≤ step q g s := by
  have branch (i : Bool) : actionValue q f s i ≤ actionValue q g s i := by
    unfold actionValue blend
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (hq s i).2))
      (mul_le_mul_of_nonneg_left (h _) (hq s i).1)
  unfold step
  linarith [branch false, branch true]

theorem greedy_admissible : admissible greedy := by
  intro s i
  cases h : (if i then s.1 else s.2) <;> norm_num [greedy,h]

theorem plus_admissible : admissible plus := by intro s i; simp [plus]

theorem greedy_one (J h : ℝ) (h0 : 0 ≤ h) (hJ : h ≤ J) (q : Policy)
    (hq : admissible q) (s : State) : step q (score J h) s ≤ step greedy (score J h) s := by
  have branch (i : Bool) :
      actionValue q (score J h) s i ≤ actionValue greedy (score J h) s i := by
    apply blend_le (hq s i).1 (hq s i).2 <;>
      rcases s with ⟨a,b⟩ <;> cases a <;> cases b <;> cases i <;>
      norm_num [actionValue, blend, score, spin, update, greedy] <;> linarith
  unfold step
  linarith [branch false, branch true]

theorem two_step_greedy (J h : ℝ) (q : Policy) :
    finalValue J h q greedy = J - 2*h + h*(q initial false + q initial true) := by
  simp [finalValue,step,actionValue,blend,score,update,spin,greedy,initial]
  ring

theorem two_step_upper (J h : ℝ) (h0 : 0 ≤ h) (hJ : h ≤ J)
    (q₁ q₂ : Policy) (first : admissible q₁) (second : admissible q₂) :
    finalValue J h q₁ q₂ ≤ J - 2*h + h*(q₁ initial false+q₁ initial true) := by
  rw [← two_step_greedy J h q₁]
  exact step_mono q₁ first (greedy_one J h h0 hJ q₂ second) initial

theorem guided_attains (J h : ℝ) (h0 : 0 ≤ h) (hJ : h ≤ J) :
    (∀ q₁ q₂, admissible q₁ → admissible q₂ → finalValue J h q₁ q₂ ≤ J) ∧
      finalValue J h plus greedy = J := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ first second
    refine (two_step_upper J h h0 hJ q₁ q₂ first second).trans ?_
    have p : q₁ initial false+q₁ initial true ≤ 2 := by
      linarith [(first initial false).2, (first initial true).2]
    linarith [mul_le_mul_of_nonneg_left p h0]
  · rw [two_step_greedy]
    simp only [plus]
    ring

theorem heat_bath_admissible (J h : ℝ) (β : Policy) : admissible (firstHeatBath J h β) := by
  intro s i
  unfold firstHeatBath
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    linarith [Real.exp_pos (β s i * score J h (update s i false))]

theorem heat_bath_initial_le_half (J h : ℝ) (hJ : h ≤ J) (β : Policy)
    (nonnegative : ∀ s i, 0 ≤ β s i) (i : Bool) :
    firstHeatBath J h β initial i ≤ 1/2 := by
  unfold firstHeatBath
  apply (div_le_iff₀ (by positivity)).2
  have score_le : score J h (update initial i true) ≤ score J h (update initial i false) := by
    cases i <;> simp [score,update,spin,initial] <;> linarith
  have exp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left score_le (nonnegative initial i))
  linarith

theorem original_heat_bath_upper (J h : ℝ) (h0 : 0 ≤ h) (hJ : h ≤ J) (β : Policy)
    (nonnegative : ∀ s i, 0 ≤ β s i) (q₂ : Policy) (second : admissible q₂) :
    finalValue J h (firstHeatBath J h β) q₂ ≤ J - h := by
  have first := heat_bath_admissible J h β
  refine (two_step_upper J h h0 hJ _ q₂ first second).trans ?_
  have p : firstHeatBath J h β initial false + firstHeatBath J h β initial true ≤ 1 := by
    linarith [heat_bath_initial_le_half J h hJ β nonnegative false,
      heat_bath_initial_le_half J h hJ β nonnegative true]
  linarith [mul_le_mul_of_nonneg_left p h0]

theorem static_plus_value (J h : ℝ) : finalValue J h plus plus = h := by
  simp [finalValue,step,actionValue,blend,score,update,spin,plus,initial]
  ring

theorem static_beats_original (J h : ℝ) (hh : J < 2*h) (hJ : h ≤ J) (β : Policy)
    (nonnegative : ∀ s i, 0 ≤ β s i) (q₂ : Policy) (second : admissible q₂) :
    finalValue J h (firstHeatBath J h β) q₂ < finalValue J h plus plus := by
  have h0 : 0 ≤ h := by linarith
  rw [static_plus_value]
  exact (original_heat_bath_upper J h h0 hJ β nonnegative q₂ second).trans_lt (by linarith)

theorem constant_value (J h p : ℝ) :
    finalValue J h (constantPolicy p) (constantPolicy p) =
      J*(2*p^2-3*p+1) + h*(3*p-2) := by
  simp [finalValue,step,actionValue,blend,score,update,spin,constantPolicy,initial]
  ring

theorem guide_probability :
    firstHeatBath 0 1 (constantPolicy (Real.log 7 / 2)) = constantPolicy (7/8) := by
  funext s i
  have he : Real.exp (Real.log 7) = 7 := Real.exp_log (by norm_num)
  have hn : Real.exp (-Real.log 7) = 1/7 := by rw [Real.exp_neg, he, one_div]
  have positive : Real.log 7 / 2 * 2 = Real.log 7 := by ring
  have negative : Real.log 7 / 2 * (-2) = -Real.log 7 := by ring
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases i <;>
    norm_num [firstHeatBath,constantPolicy,score,update,spin,positive,negative,he,hn]

theorem finite_surrogate :
    let guide := firstHeatBath 0 1 (constantPolicy (Real.log 7/2))
    finalValue 1 (3/4) guide guide = 3/8 ∧
      ∀ β : Policy, (∀ s i, 0 ≤ β s i) → ∀ q₂ : Policy, admissible q₂ →
        finalValue 1 (3/4) (firstHeatBath 1 (3/4) β) q₂ ≤ 1/4 := by
  dsimp only
  constructor
  · rw [guide_probability, constant_value]
    norm_num
  · intro β hb q₂ hq
    have h := original_heat_bath_upper 1 (3/4) (by norm_num) (by norm_num) β hb q₂ hq
    linarith


end

end FiniteIsingUpdates

open FiniteIsingUpdates in
theorem OMA.solution : type_of% @OMA.S_mo_235650.main :=
  ⟨guided_attains, original_heat_bath_upper, static_beats_original, finite_surrogate⟩
