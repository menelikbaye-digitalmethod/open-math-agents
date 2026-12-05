import OMAStatements.S_mo_303653
import Mathlib

namespace OMA.P_mo_303653

/-- A bounded continuous function with four prescribed values at equally spaced nodes. -/
lemma interp (a w d0 d1 d2 d3 M : ℝ) (hw : w ≠ 0)
    (h0 : |d0| ≤ M) (h1 : |d1| ≤ M) (h2 : |d2| ≤ M) (h3 : |d3| ≤ M) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ M) ∧ f a = d0 ∧ f (a + w) = d1 ∧
      f (a + 2 * w) = d2 ∧ f (a + 3 * w) = d3 := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) h0
  have clamp : ∀ d : ℝ, |d| ≤ M → max (-M) (min M d) = d := fun d h => by
    rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  have e0 : (a - a) / w = 0 := by simp
  have e1 : (a + w - a) / w = 1 := by rw [add_sub_cancel_left, div_self hw]
  have e2 : (a + 2 * w - a) / w = 2 := by
    rw [add_sub_cancel_left, mul_div_assoc, div_self hw, mul_one]
  have e3 : (a + 3 * w - a) / w = 3 := by
    rw [add_sub_cancel_left, mul_div_assoc, div_self hw, mul_one]
  refine ⟨fun x => max (-M) (min M
      (d0 * ((1 - (x - a) / w) * (2 - (x - a) / w) * (3 - (x - a) / w) / 6)
        + d1 * (((x - a) / w) * (2 - (x - a) / w) * (3 - (x - a) / w) / 2)
        + d2 * (((x - a) / w) * ((x - a) / w - 1) * (3 - (x - a) / w) / 2)
        + d3 * (((x - a) / w) * ((x - a) / w - 1) * ((x - a) / w - 2) / 6))),
    by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · simp only [e0]; refine Eq.trans ?_ (clamp d0 h0); congr 2; ring
  · simp only [e1]; refine Eq.trans ?_ (clamp d1 h1); congr 2; ring
  · simp only [e2]; refine Eq.trans ?_ (clamp d2 h2); congr 2; ring
  · simp only [e3]; refine Eq.trans ?_ (clamp d3 h3); congr 2; ring

/-- The construction when two nearby points of the curve have different real parts. -/
lemma core (γ : Circle → ℂ) (hc : Continuous γ) (hi : Function.Injective γ) (ε : ℝ) (hε : 0 < ε)
    (p0 : ℂ) (s t : ℝ) (hne : (γ (Circle.exp s)).re ≠ (γ (Circle.exp t)).re)
    (hnear : ∀ θ ∈ Set.uIcc s t, |(γ (Circle.exp θ)).re - p0.re| < ε / 4 ∧
      |(γ (Circle.exp θ)).im - p0.im| < ε / 4) :
    ∃ γ' : Circle → ℂ, Continuous γ' ∧ Function.Injective γ' ∧ (∀ z, dist (γ' z) (γ z) < ε) ∧
      ∃ c u : ℂ, u ≠ 0 ∧ c + u ∈ Set.range γ' ∧ c + Complex.I * u ∈ Set.range γ' ∧
        c - u ∈ Set.range γ' ∧ c - Complex.I * u ∈ Set.range γ' := by
  have hgc : Continuous fun θ : ℝ => (γ (Circle.exp θ)).re :=
    Complex.continuous_re.comp (hc.comp Circle.exp.continuous)
  obtain ⟨a, ha⟩ : ∃ a, a = (γ (Circle.exp s)).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (γ (Circle.exp t)).re := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = (b - a) / 3 := ⟨_, rfl⟩
  have hw : w ≠ 0 := by
    rw [hwdef]; intro h
    apply hne; rw [← ha, ← hb]; linarith
  have hab : |b - a| < ε / 2 := by
    have h1 := (hnear s Set.left_mem_uIcc).1
    have h2 := (hnear t Set.right_mem_uIcc).1
    rw [← ha] at h1; rw [← hb] at h2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hwb : |w| < ε / 6 := by
    rw [hwdef, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have ivt : ∀ x ∈ Set.uIcc a b, ∃ θ ∈ Set.uIcc s t, (γ (Circle.exp θ)).re = x := by
    intro x hx
    rw [ha, hb] at hx
    exact intermediate_value_uIcc hgc.continuousOn hx
  have mem : ∀ k : ℝ, 0 ≤ k → k ≤ 3 → a + k * w ∈ Set.uIcc a b := by
    intro k hk0 hk3
    rw [Set.mem_uIcc, hwdef]
    rcases le_total a b with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  obtain ⟨θ0, hθ0, hx0⟩ := ivt (a + 0 * w) (mem 0 (by norm_num) (by norm_num))
  obtain ⟨θ1, hθ1, hx1⟩ := ivt (a + 1 * w) (mem 1 (by norm_num) (by norm_num))
  obtain ⟨θ2, hθ2, hx2⟩ := ivt (a + 2 * w) (mem 2 (by norm_num) (by norm_num))
  obtain ⟨θ3, hθ3, hx3⟩ := ivt (a + 3 * w) (mem 3 (by norm_num) (by norm_num))
  have hy0 := (hnear θ0 hθ0).2
  have hy1 := (hnear θ1 hθ1).2
  have hy2 := (hnear θ2 hθ2).2
  have hy3 := (hnear θ3 hθ3).2
  rw [abs_lt] at hy0 hy1 hy2 hy3 hwb
  obtain ⟨f, hfc, hfb, hf0, hf1, hf2, hf3⟩ := interp a w
    (p0.im - w / 2 - (γ (Circle.exp θ0)).im) (p0.im + 3 * w / 2 - (γ (Circle.exp θ1)).im)
    (p0.im - 3 * w / 2 - (γ (Circle.exp θ2)).im) (p0.im + w / 2 - (γ (Circle.exp θ3)).im)
    (ε / 2) hw
    (by rw [abs_le]; constructor <;> linarith [hy0.1, hy0.2, hwb.1, hwb.2])
    (by rw [abs_le]; constructor <;> linarith [hy1.1, hy1.2, hwb.1, hwb.2])
    (by rw [abs_le]; constructor <;> linarith [hy2.1, hy2.2, hwb.1, hwb.2])
    (by rw [abs_le]; constructor <;> linarith [hy3.1, hy3.2, hwb.1, hwb.2])
  have hre : ∀ z, (γ z + Complex.I * ((f (γ z).re : ℝ) : ℂ)).re = (γ z).re := by
    intro z; simp
  have him : ∀ z, (γ z + Complex.I * ((f (γ z).re : ℝ) : ℂ)).im = (γ z).im + f (γ z).re := by
    intro z; simp
  refine ⟨fun z => γ z + Complex.I * ((f (γ z).re : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · exact hc.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (hfc.comp (Complex.continuous_re.comp hc))))
  · intro z z' h
    have h' : γ z + Complex.I * ((f (γ z).re : ℝ) : ℂ) = γ z' + Complex.I * ((f (γ z').re : ℝ) : ℂ) := h
    have hr : (γ z).re = (γ z').re := by
      have := congrArg Complex.re h'
      rwa [hre, hre] at this
    rw [hr] at h'
    exact hi (add_right_cancel h')
  · intro z
    have : dist (γ z + Complex.I * ((f (γ z).re : ℝ) : ℂ)) (γ z) = |f (γ z).re| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    show dist (γ (z) + Complex.I * ((f (γ z).re : ℝ) : ℂ)) (γ z) < ε
    rw [this]
    linarith [hfb (γ z).re]
  · refine ⟨⟨a + 3 * w / 2, p0.im⟩, ⟨3 * w / 2, w / 2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      simp at this
      exact hw this
    · refine ⟨Circle.exp θ3, Complex.ext ?_ ?_⟩
      · show (γ (Circle.exp θ3) + Complex.I * ((f (γ (Circle.exp θ3)).re : ℝ) : ℂ)).re = _
        rw [hre, hx3]; simp; ring
      · show (γ (Circle.exp θ3) + Complex.I * ((f (γ (Circle.exp θ3)).re : ℝ) : ℂ)).im = _
        rw [him, hx3, hf3]; simp
    · refine ⟨Circle.exp θ1, Complex.ext ?_ ?_⟩
      · show (γ (Circle.exp θ1) + Complex.I * ((f (γ (Circle.exp θ1)).re : ℝ) : ℂ)).re = _
        rw [hre, hx1]; simp; ring
      · show (γ (Circle.exp θ1) + Complex.I * ((f (γ (Circle.exp θ1)).re : ℝ) : ℂ)).im = _
        rw [him, hx1, one_mul, hf1]; simp
    · refine ⟨Circle.exp θ0, Complex.ext ?_ ?_⟩
      · show (γ (Circle.exp θ0) + Complex.I * ((f (γ (Circle.exp θ0)).re : ℝ) : ℂ)).re = _
        rw [hre, hx0]; simp
      · show (γ (Circle.exp θ0) + Complex.I * ((f (γ (Circle.exp θ0)).re : ℝ) : ℂ)).im = _
        rw [him, hx0, zero_mul, add_zero, hf0]; simp
    · refine ⟨Circle.exp θ2, Complex.ext ?_ ?_⟩
      · show (γ (Circle.exp θ2) + Complex.I * ((f (γ (Circle.exp θ2)).re : ℝ) : ℂ)).re = _
        rw [hre, hx2]; simp; ring
      · show (γ (Circle.exp θ2) + Complex.I * ((f (γ (Circle.exp θ2)).re : ℝ) : ℂ)).im = _
        rw [him, hx2, hf2]; simp

end OMA.P_mo_303653

open OMA.P_mo_303653 in
theorem OMA.solution : type_of% @OMA.S_mo_303653.main := by
  intro γ hc hi ε hε
  -- the reflection (x, y) -> (y, x) of the plane
  have swc : Continuous fun z : ℂ => Complex.I * (starRingEnd ℂ) z :=
    continuous_const.mul Complex.continuous_conj
  have sws : ∀ z : ℂ, Complex.I * (starRingEnd ℂ) (Complex.I * (starRingEnd ℂ) z) = z := by
    intro z; apply Complex.ext <;> simp
  have swd : ∀ z z' : ℂ, dist (Complex.I * (starRingEnd ℂ) z) (Complex.I * (starRingEnd ℂ) z')
      = dist z z' := by
    intro z z'
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← map_sub,
      Complex.norm_conj]
  -- nearby points
  have hgc : Continuous fun θ : ℝ => γ (Circle.exp θ) := hc.comp Circle.exp.continuous
  obtain ⟨η, hη, hη'⟩ := Metric.continuous_iff.mp hgc 0 (ε / 4) (by linarith)
  obtain ⟨t, htdef⟩ : ∃ t, t = min (η / 2) 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := by rw [htdef]; exact min_le_right _ _
  have htη : t < η := by rw [htdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hnear : ∀ θ ∈ Set.uIcc (0:ℝ) t, dist (γ (Circle.exp θ)) (γ (Circle.exp 0)) < ε / 4 := by
    intro θ hθ
    rw [Set.uIcc_of_le ht0.le] at hθ
    apply hη'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
    exact lt_of_le_of_lt hθ.2 htη
  have hne : γ (Circle.exp 0) ≠ γ (Circle.exp t) := by
    intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hi h)
    have hpi := Real.pi_gt_three
    rcases le_or_gt m (-1) with h1 | h1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast h1
      nlinarith
    · have : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
      nlinarith
  have hcomp : ∀ θ ∈ Set.uIcc (0:ℝ) t,
      |(γ (Circle.exp θ)).re - (γ (Circle.exp 0)).re| < ε / 4 ∧
      |(γ (Circle.exp θ)).im - (γ (Circle.exp 0)).im| < ε / 4 := by
    intro θ hθ
    have h := hnear θ hθ
    rw [dist_eq_norm] at h
    constructor
    · rw [← Complex.sub_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) h
    · rw [← Complex.sub_im]; exact lt_of_le_of_lt (Complex.abs_im_le_norm _) h
  by_cases hre : (γ (Circle.exp 0)).re = (γ (Circle.exp t)).re
  · -- the imaginary parts differ: reflect, apply the construction, reflect back
    have him : (γ (Circle.exp 0)).im ≠ (γ (Circle.exp t)).im := fun h => hne (Complex.ext hre h)
    obtain ⟨γ₁, h1c, h1i, h1d, c, u, hu, hA, hB, hC, hD⟩ :=
      core (fun z => Complex.I * (starRingEnd ℂ) (γ z)) (swc.comp hc)
        (fun z z' h => hi (by
          have := congrArg (fun x : ℂ => Complex.I * (starRingEnd ℂ) x) h
          simpa only [sws] using this)) ε hε
        (Complex.I * (starRingEnd ℂ) (γ (Circle.exp 0))) 0 t (by simpa using him)
        (fun θ hθ => by
          have := hcomp θ hθ
          simpa using this.symm)
    refine ⟨fun z => Complex.I * (starRingEnd ℂ) (γ₁ z), swc.comp h1c, ?_, ?_, ?_⟩
    · intro z z' h
      apply h1i
      have := congrArg (fun x : ℂ => Complex.I * (starRingEnd ℂ) x) h
      simpa only [sws] using this
    · intro z
      have := h1d z
      rw [← swd] at this
      simpa only [sws] using this
    · have key : ∀ p : ℂ, p ∈ Set.range γ₁ →
          Complex.I * (starRingEnd ℂ) p ∈ Set.range fun z => Complex.I * (starRingEnd ℂ) (γ₁ z) := by
        rintro p ⟨z, rfl⟩; exact ⟨z, rfl⟩
      refine ⟨Complex.I * (starRingEnd ℂ) c, Complex.I * (starRingEnd ℂ) u, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hu
      · have := key _ hA
        rwa [map_add, mul_add] at this
      · have := key _ hD
        convert this using 1
        apply Complex.ext
        · simp; ring
        · simp
      · have := key _ hC
        rwa [map_sub, mul_sub] at this
      · have := key _ hB
        convert this using 1
        apply Complex.ext <;> simp <;> ring
  · exact core γ hc hi ε hε (γ (Circle.exp 0)) 0 t hre hcomp
