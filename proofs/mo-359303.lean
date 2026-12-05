import OMAStatements.S_mo_359303
import Mathlib

/-!
Disproof for mo-359303. Take `φ x = max x 0`, `F x = 1 / (1 + x^2)` with derivative `D`.

* Sign `≥` fails for `u = F`, `v = 0`: the pairing is `-∫ D^2 < 0`.
* Sign `≤` fails for `u = F ≥ 0` and `v x = 3 F x - 3 F (x / 9) ≤ 0`: then `φ ∘ u = u`,
  `φ ∘ v = 0`, and the pairing is `∫ (2 D^2 - (1/3) D(x) D(x/9)) ≥ ∫ D^2 > 0`, using
  `(1/3) a b ≤ a^2 / 2 + b^2 / 18` and `∫ D(x/9)^2 = 9 ∫ D^2`.
-/

namespace OMA.P359303

open MeasureTheory OMA.S_mo_359303

noncomputable def F (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

noncomputable def D (x : ℝ) : ℝ := -(2 * x) / (1 + x ^ 2) ^ 2

theorem hasDeriv_F (x : ℝ) : HasDerivAt F (D x) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h2 := h.inv (by positivity)
  unfold D
  exact h2

theorem cont_F : Continuous F := by
  unfold F
  exact (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).inv₀ (fun x => by positivity)

theorem cont_D : Continuous D := by
  unfold D
  exact (by fun_prop : Continuous fun x : ℝ => -(2 * x)).div
    (by fun_prop : Continuous fun x : ℝ => (1 + x ^ 2) ^ 2) (fun x => by positivity)

theorem F_pos (x : ℝ) : 0 < F x := by unfold F; positivity

theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  unfold F
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem int_F2 : Integrable (fun x => F x ^ 2) := by
  refine integrable_inv_one_add_sq.mono' (cont_F.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 := F_pos x
  have h1 := F_le_one x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  show F x ^ 2 ≤ F x
  nlinarith

theorem D_sq_le (x : ℝ) : D x ^ 2 ≤ 4 * (1 + x ^ 2)⁻¹ := by
  have h0 := F_pos x
  have h1 := F_le_one x
  have hs : (1 + x ^ 2) * F x = 1 := by
    unfold F
    exact mul_inv_cancel₀ (by positivity)
  have hD : D x = -(2 * x) * F x ^ 2 := by
    unfold D F
    rw [div_eq_mul_inv, inv_pow]
  have hx : x ^ 2 * F x = 1 - F x := by linarith
  have e : D x ^ 2 = 4 * (x ^ 2 * F x) * F x ^ 3 := by rw [hD]; ring
  rw [e, hx]
  show 4 * (1 - F x) * F x ^ 3 ≤ 4 * F x
  have h3 : F x ^ 3 ≤ F x := by
    have : F x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h4 : 0 ≤ F x ^ 3 := by positivity
  nlinarith

theorem int_D2 : Integrable (fun x => D x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' (cont_D.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact D_sq_le x

theorem mem_F : MemLp F 2 volume :=
  (memLp_two_iff_integrable_sq cont_F.aestronglyMeasurable).2 int_F2

theorem mem_D : MemLp D 2 volume :=
  (memLp_two_iff_integrable_sq cont_D.aestronglyMeasurable).2 int_D2

theorem cont_Fs : Continuous (fun x : ℝ => F (x / 9)) := cont_F.comp (by fun_prop)

theorem cont_Ds : Continuous (fun x : ℝ => D (x / 9)) := cont_D.comp (by fun_prop)

theorem mem_Fs : MemLp (fun x : ℝ => F (x / 9)) 2 volume :=
  (memLp_two_iff_integrable_sq cont_Fs.aestronglyMeasurable).2
    (int_F2.comp_div (by norm_num : (9 : ℝ) ≠ 0))

theorem mem_Ds : MemLp (fun x : ℝ => D (x / 9)) 2 volume :=
  (memLp_two_iff_integrable_sq cont_Ds.aestronglyMeasurable).2
    (int_D2.comp_div (by norm_num : (9 : ℝ) ≠ 0))

theorem inH1_of {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume) : InH1 f g :=
  ⟨hf2, hg2, fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _)).symm⟩

theorem inH1_zero : InH1 (fun _ => 0) (fun _ => 0) :=
  ⟨MemLp.zero, MemLp.zero, fun a b => by simp⟩

theorem inH1_F : InH1 F D := inH1_of hasDeriv_F cont_D mem_F mem_D

/-- The second function `v` and its derivative. -/
noncomputable def V (x : ℝ) : ℝ := 3 * F x - 3 * F (x / 9)

noncomputable def V' (x : ℝ) : ℝ := 3 * D x - 1 / 3 * D (x / 9)

theorem hasDeriv_V (x : ℝ) : HasDerivAt V (V' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => F (y / 9)) (D (x / 9) * (1 / 9)) x := by
    have := (hasDeriv_F (x / 9)).comp x ((hasDerivAt_id x).div_const 9)
    simpa [Function.comp_def] using this
  have h2 := ((hasDeriv_F x).const_mul 3).sub (h1.const_mul 3)
  have e : V' x = 3 * D x - 3 * (D (x / 9) * (1 / 9)) := by unfold V'; ring
  rw [e]
  exact h2

theorem mem_V : MemLp V 2 volume := (mem_F.const_mul 3).sub (mem_Fs.const_mul 3)

theorem mem_V' : MemLp V' 2 volume := (mem_D.const_mul 3).sub (mem_Ds.const_mul (1 / 3))

theorem cont_V' : Continuous V' := by
  unfold V'
  exact (cont_D.const_mul 3 |>.sub (cont_Ds.const_mul (1 / 3)) : _)

theorem inH1_V : InH1 V V' := inH1_of hasDeriv_V cont_V' mem_V mem_V'

theorem V_nonpos (x : ℝ) : V x ≤ 0 := by
  have h : F x ≤ F (x / 9) := by
    unfold F
    apply inv_anti₀ (by positivity)
    nlinarith [sq_nonneg x]
  unfold V
  linarith

/-- The function `φ`. -/
noncomputable def phi (x : ℝ) : ℝ := max x 0

theorem phi_F : phi ∘ F = F := by
  funext x
  exact max_eq_left (F_pos x).le

theorem phi_V : phi ∘ V = fun _ => 0 := by
  funext x
  exact max_eq_right (V_nonpos x)

theorem phi_zero : phi ∘ (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x
  simp [phi]

theorem I_pos : 0 < ∫ x, D x ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (D x)) int_D2]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun x => D x ^ 2) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    simp only [Function.mem_support]
    unfold D
    have h1 : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
    have h2 : -(2 * x) ≠ 0 := by simpa using hx0
    exact pow_ne_zero 2 (div_ne_zero h2 h1)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

theorem int_Ds2 : ∫ x, D (x / 9) ^ 2 = 9 * ∫ x, D x ^ 2 := by
  have := Measure.integral_comp_div (fun y => D y ^ 2) (9 : ℝ)
  simpa using this

theorem pairing_first : pairing D (fun _ => 0) D (fun _ => 0) < 0 := by
  unfold pairing
  have : (fun x => (D x - 0) * (D x - 0)) = fun x => D x ^ 2 := by
    funext x; ring
  rw [this]
  linarith [I_pos]

theorem pairing_second : 0 < pairing D (fun _ => 0) D V' := by
  unfold pairing
  have hG : Integrable (fun x => (D x - 0) * (D x - V' x)) := by
    have h := MemLp.integrable_mul mem_D (mem_D.sub mem_V')
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have hH : Integrable (fun x => -(3 / 2) * D x ^ 2 + 1 / 18 * D (x / 9) ^ 2) :=
    (int_D2.const_mul _).add
      ((int_D2.comp_div (by norm_num : (9 : ℝ) ≠ 0)).const_mul _)
  have hle : ∫ x, (D x - 0) * (D x - V' x)
      ≤ ∫ x, (-(3 / 2) * D x ^ 2 + 1 / 18 * D (x / 9) ^ 2) := by
    refine integral_mono hG hH fun x => ?_
    show (D x - 0) * (D x - V' x) ≤ -(3 / 2) * D x ^ 2 + 1 / 18 * D (x / 9) ^ 2
    unfold V'
    nlinarith [sq_nonneg (D x - D (x / 9) / 3)]
  have hval : ∫ x, (-(3 / 2) * D x ^ 2 + 1 / 18 * D (x / 9) ^ 2) = -∫ x, D x ^ 2 := by
    rw [integral_add (int_D2.const_mul _)
      ((int_D2.comp_div (by norm_num : (9 : ℝ) ≠ 0)).const_mul _),
      integral_const_mul, integral_const_mul, int_Ds2]
    ring
  linarith [I_pos]

end OMA.P359303

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359303.main) := by
  intro h
  have hphi : Monotone OMA.P359303.phi := fun a b hab => max_le_max hab le_rfl
  have hlip : ∃ K, LipschitzWith K OMA.P359303.phi :=
    ⟨1, LipschitzWith.of_dist_le_mul fun a b => by
      simp only [OMA.P359303.phi, NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_max_sub_max_le_abs a b 0⟩
  have h0 : OMA.P359303.phi 0 = 0 := by simp [OMA.P359303.phi]
  rcases h OMA.P359303.phi hphi hlip h0 with h1 | h2
  · have := h1 OMA.P359303.F OMA.P359303.D (fun _ => 0) (fun _ => 0) OMA.P359303.D (fun _ => 0)
      OMA.P359303.inH1_F OMA.P359303.inH1_zero
      (by rw [OMA.P359303.phi_F]; exact OMA.P359303.inH1_F)
      (by rw [OMA.P359303.phi_zero]; exact OMA.P359303.inH1_zero)
    linarith [OMA.P359303.pairing_first]
  · have := h2 OMA.P359303.F OMA.P359303.D OMA.P359303.V OMA.P359303.V' OMA.P359303.D
      (fun _ => 0) OMA.P359303.inH1_F OMA.P359303.inH1_V
      (by rw [OMA.P359303.phi_F]; exact OMA.P359303.inH1_F)
      (by rw [OMA.P359303.phi_V]; exact OMA.P359303.inH1_zero)
    linarith [OMA.P359303.pairing_second]
