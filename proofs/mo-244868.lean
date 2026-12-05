import OMAStatements.S_mo_244868
import Mathlib

open Complex Polynomial OMA.S_mo_244868

private noncomputable def sx (t : ℝ) := (1 - t ^ 2) / (1 + t ^ 2)
private noncomputable def sy (t : ℝ) := (2 * t) / (1 + t ^ 2)

private noncomputable def stereo (t : ℝ) : Circle := by
  refine ⟨(sx t : ℂ) + (sy t : ℂ) * Complex.I, ?_⟩
  change dist _ 0 = 1
  rw [dist_zero_right]
  have h : 0 < 1 + t ^ 2 := by positivity
  have hs : ‖(sx t : ℂ) + (sy t : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    unfold sx sy
    field_simp
    ring
  nlinarith [norm_nonneg ((sx t : ℂ) + (sy t : ℂ) * Complex.I)]

private theorem stereo_re (t : ℝ) : (stereo t : ℂ).re = sx t := by
  change ((sx t : ℂ) + (sy t : ℂ) * Complex.I).re = _
  simp [Complex.mul_re]

private theorem stereo_im (t : ℝ) : (stereo t : ℂ).im = sy t := by
  change ((sx t : ℂ) + (sy t : ℂ) * Complex.I).im = _
  simp [Complex.mul_im]

private theorem stereo_cont : Continuous stereo := by
  apply Continuous.subtype_mk
  apply (Complex.continuous_ofReal.comp _).add ((Complex.continuous_ofReal.comp _).mul continuous_const)
  · unfold sx
    exact (continuous_const.sub (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2)) (by intro t; positivity)
  · unfold sy
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (by intro t; positivity)

private theorem constancy (f : Circle → ℂ) (hf : Continuous f)
    (hi : ∀ q : Circle, rationalPoint q → ∀ g, f (q * g) = f g) :
    f = fun _ => f 1 := by
  have hrat : ∀ q, rationalPoint q → f q = f 1 := by
    intro q hq
    simpa using hi q hq 1
  have he : (fun t => f (stereo t)) = fun _ => f 1 := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer (hf.comp stereo_cont) continuous_const
    funext q
    apply hrat
    refine ⟨(1 - q^2)/(1 + q^2), (2*q)/(1+q^2), ?_, ?_⟩
    · simp [stereo_re, sx]
    · simp [stereo_im, sy]
  funext z
  let a := (z : ℂ).re
  let b := (z : ℂ).im
  have hab : a * a + b * b = 1 := by
    have h := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    simpa [a,b] using h.symm
  by_cases ha : a = -1
  · have hb : b = 0 := by rw [ha] at hab; nlinarith
    exact hrat z ⟨-1, 0, by simpa using ha, by simpa using hb⟩
  · have hne : 1 + a ≠ 0 := by intro h; apply ha; linarith
    have hz : stereo (b / (1+a)) = z := by
      apply Circle.ext
      apply Complex.ext
      · rw [stereo_re]
        change sx (b/(1+a)) = a
        unfold sx
        field_simp
        linear_combination -(1+a) * hab
      · rw [stereo_im]
        change sy (b/(1+a)) = b
        unfold sy
        field_simp
        linear_combination -b * hab
    simpa only [hz] using congrFun he (b / (1+a))

private theorem const_act (p : ℂ[X]) (c : ℂ) (g : Circle) :
    act p (fun _ => c) g = p.eval 0 * c := by
  classical
  have hd : ∀ n : ℕ, deriv^[n+1] (fun _ : ℝ => c) = fun _ => 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp
  unfold act
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  cases n with
  | zero => simp
  | succ n => simp [hd n]

private theorem criterion (I J : Ideal ℂ[X]) :
    (∃ f : Circle → ℂ, Continuous f ∧
      (∀ q : Circle, rationalPoint q → ∀ g, f (q * g) = f g) ∧
      annihilates I f ∧ ¬ annihilates J f) ↔
    (∀ p ∈ I, p.eval 0 = 0) ∧ (∃ p ∈ J, p.eval 0 ≠ 0) := by
  classical
  constructor
  · rintro ⟨f, hf, hi, hI, hJ⟩
    rw [constancy f hf hi] at hI hJ
    have hc : f 1 ≠ 0 := by
      intro h
      apply hJ
      intro p hp g
      simp [const_act, h]
    refine ⟨fun p hp => (mul_eq_zero.mp (by simpa only [const_act] using hI p hp 1)).resolve_right hc, ?_⟩
    by_contra hh
    push Not at hh
    apply hJ
    intro p hp g
    simp [const_act, hh p hp]
  · rintro ⟨hI, p, hp, h0⟩
    refine ⟨fun _ => 1, continuous_const, fun _ _ _ => rfl, ?_, ?_⟩
    · intro q hq g
      simp [const_act, hI q hq]
    · intro h
      simpa [const_act, h0] using h p hp 1

theorem OMA.solution : type_of% @OMA.S_mo_244868.main := by
  refine ⟨?_, criterion⟩
  let I : Ideal ℂ[X] := Ideal.span {X ^ 2}
  let J : Ideal ℂ[X] := Ideal.span {X}
  refine ⟨I, J, ?_, ?_, ?_, ?_⟩
  · apply lt_of_le_of_ne
    · apply Ideal.span_le.mpr
      simp [J, Ideal.mem_span_singleton, pow_two]
    · intro e
      have h : X ∈ I := e.symm ▸ (show X ∈ J from Ideal.subset_span (Set.mem_singleton X))
      have hd : (X : ℂ[X]) ^ 2 ∣ X := Ideal.mem_span_singleton.mp h
      have hh := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero : (X : ℂ[X]) ≠ 0)
      simpa using hh
  · exact (AdjoinRoot.powerBasis (by simp : (X : ℂ[X]) ^ 2 ≠ 0)).finite
  · exact (AdjoinRoot.powerBasis (Polynomial.X_ne_zero : (X : ℂ[X]) ≠ 0)).finite
  · rw [criterion]
    rintro ⟨_, p, hp, h0⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    exact h0 (by simp)
