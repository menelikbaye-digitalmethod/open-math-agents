import OMAStatements.S_mo_499573

-- Problem: mo-499573 (statement written in this run, statements/mo-499573.lean)
-- Credit: @julianibarz

open scoped ContDiff
open OMA.S_mo_499573

namespace RealSpectrumCycle

noncomputable def radiusSq (q : Space 3) : ℝ := q 0 ^ 2 + q 1 ^ 2

noncomputable def field (q : Space 3) : Space 3 :=
  ![2 * (1 - radiusSq q) * q 0 - radiusSq q * q 1,
    radiusSq q * q 0 + 2 * (1 - radiusSq q) * q 1, -q 2]

theorem smoothRadius : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  fun_prop

theorem smoothField : ContDiff ℝ ∞ field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field, radiusSq] <;> fun_prop

theorem radiusDeriv {g : ℝ → Space 3} {t u v : ℝ}
    (h₀ : HasDerivAt (fun s => g s 0) u t)
    (h₁ : HasDerivAt (fun s => g s 1) v t) :
    HasDerivAt (fun s => radiusSq (g s)) (2 * g t 0 * u + 2 * g t 1 * v) t := by
  have h := (h₀.pow 2).add (h₁.pow 2)
  change HasDerivAt (fun s => radiusSq (g s)) _ t at h
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h

theorem lineDeriv (q : Space 3) (j i : Fin 3) :
    HasDerivAt (fun t : ℝ => (q + Pi.single j t : Space 3) i) (if i = j then (1 : ℝ) else 0) 0 := by
  by_cases h : i = j
  · subst i
    simpa [Pi.add_apply] using (hasDerivAt_id (0 : ℝ)).const_add (q j)
  · simpa [Pi.add_apply, Pi.single_eq_of_ne h, h] using hasDerivAt_const (0 : ℝ) (q i)

noncomputable def matrix (q : Space 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let x := q 0
  let y := q 1
  let r := radiusSq q
  !![2 * (1 - r) - 4 * x ^ 2 - 2 * x * y, -4 * x * y - r - 2 * y ^ 2, 0;
     r + 2 * x ^ 2 - 4 * x * y, 2 * (1 - r) + 2 * x * y - 4 * y ^ 2, 0;
     0, 0, -1]

theorem jacobian_eq (q : Space 3) : jacobian field q = matrix q := by
  ext i j
  let g := fun t : ℝ => q + Pi.single j t
  have hg : g 0 = q := by simp [g]
  have h₀ := lineDeriv q j 0
  have h₁ := lineDeriv q j 1
  have h₂ := lineDeriv q j 2
  change HasDerivAt (fun s => g s 0) _ _ at h₀
  change HasDerivAt (fun s => g s 1) _ _ at h₁
  change HasDerivAt (fun s => g s 2) _ _ at h₂
  have hr := radiusDeriv h₀ h₁
  have ha := ((hr.const_sub 1).const_mul 2)
  have hf₀ := ((ha.mul h₀).sub (hr.mul h₁)).deriv
  have hf₁ := ((hr.mul h₀).add (ha.mul h₁)).deriv
  have hf₂ := h₂.neg.deriv
  simp only [hg] at hf₀ hf₁
  fin_cases i
  · change deriv (fun s => 2 * (1 - radiusSq (g s)) * g s 0 -
        radiusSq (g s) * g s 1) 0 = _
    refine hf₀.trans ?_
    fin_cases j <;> simp [matrix] <;> ring
  · change deriv (fun s => radiusSq (g s) * g s 0 +
        2 * (1 - radiusSq (g s)) * g s 1) 0 = _
    refine hf₁.trans ?_
    fin_cases j <;> simp [matrix] <;> ring
  · change deriv (fun s => -g s 2) 0 = _
    refine hf₂.trans ?_
    fin_cases j <;> simp [matrix]

theorem spectrum (q : Space 3) : (jacobian field q).charpoly.Splits := by
  rw [jacobian_eq]
  have h : (matrix q).charpoly =
      (Polynomial.X - Polynomial.C (2 - 3 * radiusSq q)) *
      (Polynomial.X - Polynomial.C (2 - 5 * radiusSq q)) *
      (Polynomial.X - Polynomial.C (-1)) := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp [Matrix.sub_apply, matrix, radiusSq]
    ring
  rw [h]
  exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)

noncomputable def circle (t : ℝ) : Space 3 := ![Real.cos t, Real.sin t, 0]

theorem circleRadius (t : ℝ) : radiusSq (circle t) = 1 := by
  simp [radiusSq, circle, Real.cos_sq_add_sin_sq]

theorem circleTrajectory : IsPeriodicTrajectory field circle := by
  refine ⟨?_, ⟨2 * Real.pi, by positivity, ?_⟩, ⟨0, Real.pi, ?_⟩⟩
  · intro t i
    fin_cases i
    · simpa [field, circle, radiusSq, Real.cos_sq_add_sin_sq] using Real.hasDerivAt_cos t
    · simpa [field, circle, radiusSq, Real.cos_sq_add_sin_sq] using Real.hasDerivAt_sin t
    · simpa [field, circle] using hasDerivAt_const t (0 : ℝ)
  · intro t
    funext i
    fin_cases i <;> simp [circle, Real.cos_periodic t, Real.sin_periodic t]
  · intro h
    have h₀ := congrFun h (0 : Fin 3)
    norm_num [circle] at h₀

theorem memCircle {q : Space 3} (hr : radiusSq q = 1) (hz : q 2 = 0) :
    q ∈ Set.range circle := by
  let z : ℂ := ⟨q 0, q 1⟩
  have hs : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simpa [z, Complex.normSq_apply, radiusSq, pow_two] using hr
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hn
  refine ⟨z.arg, ?_⟩
  funext i
  fin_cases i
  · simp [circle, Complex.cos_arg hne, hn, z]
  · simp [circle, Complex.sin_arg, hn, z]
  · simpa [circle] using hz.symm

theorem antitonePeriodicConstant {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) (ha : Antitone f) :
    f = fun _ => f 0 := by
  have ordered (a b : ℝ) (hab : a ≤ b) : f a = f b := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / T)
    have hnt := (div_lt_iff₀ hT).mp hn
    have hba : b ≤ a + (n : ℝ) * T := by linarith
    have hle := ha hba
    rw [hp.nat_mul n a] at hle
    exact le_antisymm hle (ha hab)
  funext t
  rcases le_total t 0 with h | h
  · exact ordered t 0 h
  · exact (ordered 0 t h).symm

noncomputable def energy (q : Space 3) : ℝ := (radiusSq q - 1)^2 + (q 2)^2

theorem energyDeriv {η : ℝ → Space 3}
    (h : ∀ t i, HasDerivAt (fun s => η s i) (field (η t) i) t) (t : ℝ) :
    HasDerivAt (fun s => energy (η s))
      (-(8 * radiusSq (η t) * (radiusSq (η t) - 1)^2 + 2 * (η t 2)^2)) t := by
  have hr := radiusDeriv (h t 0) (h t 1)
  have hz := h t 2
  have hd := ((hr.sub_const 1).pow 2).add (hz.pow 2)
  change HasDerivAt (fun s => energy (η s)) _ t at hd
  convert hd using 1
  simp [field, radiusSq]
  ring

theorem cycle : HasLimitCycle field := by
  refine ⟨circle, circleTrajectory, radiusSq ⁻¹' Set.Ioi 0,
    smoothRadius.continuous.isOpen_preimage _ isOpen_Ioi, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    change 0 < radiusSq (circle t)
    rw [circleRadius]
    norm_num
  · intro η hη t ht
    change 0 < radiusSq (η t) at ht
    obtain ⟨hη, ⟨T, hT, hp⟩, _⟩ := hη
    have hd := energyDeriv hη
    have ha : Antitone (fun s => energy (η s)) :=
      antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt) (fun s => by
        rw [(hd s).deriv]
        apply neg_nonpos.mpr
        unfold radiusSq
        positivity)
    have hconst := antitonePeriodicConstant hT (fun s => congrArg energy (hp s)) ha
    have hzero := (hd t).deriv
    rw [hconst, deriv_const] at hzero
    have hnonneg : 0 ≤ 8 * radiusSq (η t) * (radiusSq (η t) - 1)^2 := by positivity
    have hz : η t 2 = 0 := by nlinarith [sq_nonneg (η t 2)]
    have hr : radiusSq (η t) = 1 := by
      rw [hz] at hzero
      by_contra hne
      have hpos : 0 < 8 * radiusSq (η t) * (radiusSq (η t) - 1)^2 :=
        mul_pos (mul_pos (by norm_num) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      nlinarith
    exact memCircle hr hz

end RealSpectrumCycle

theorem OMA.solution : type_of% @OMA.S_mo_499573.main := by
  exact ⟨3, le_rfl, RealSpectrumCycle.field, RealSpectrumCycle.smoothField,
    RealSpectrumCycle.spectrum, RealSpectrumCycle.cycle⟩
