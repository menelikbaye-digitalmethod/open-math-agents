import OMAStatements.S_mo_365164

namespace OMA.S_mo_365164
namespace Sol

open MeasureTheory

/-- The integration box `[-π, π]^d`. -/
noncomputable def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)

/-- The lattice character `k ↦ exp(i k·m)`. -/
noncomputable def E {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((m j : ℤ) : ℂ))

/-- `S k = 2 ∑ cos k_j`, so that `gam k = 2d - S k`. -/
noncomputable def S {d : ℕ} (k : Fin d → ℝ) : ℝ := 2 * ∑ j, Real.cos (k j)

/-- The unit steps `± e_j`. -/
noncomputable def v {d : ℕ} (e : Fin d × Bool) : Fin d → ℤ :=
  Pi.single e.1 (if e.2 then 1 else -1)

/- Section: Shared basic facts -/

lemma E_continuous {d : ℕ} (m : Fin d → ℤ) : Continuous (E m) := by
  unfold E
  fun_prop

lemma S_continuous {d : ℕ} : Continuous (S (d := d)) := by
  unfold S
  fun_prop

lemma box_compact (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma integrableOn_box {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (box d) :=
  hf.continuousOn.integrableOn_compact (box_compact d)

lemma volume_box_lt_top (d : ℕ) : volume (box d) < ⊤ :=
  (box_compact d).measure_lt_top

lemma volume_box (d : ℕ) : volume.real (box d) = (2 * Real.pi) ^ d := by
  rw [Measure.real, box, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

lemma gam_eq {d : ℕ} (k : Fin d → ℝ) : gam k = 2 * (d : ℝ) - S k := by
  unfold gam S
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma abs_S_le {d : ℕ} (k : Fin d → ℝ) : |S k| ≤ 2 * (d : ℝ) := by
  unfold S
  rw [abs_mul, abs_two]
  have : |∑ j, Real.cos (k j)| ≤ ∑ _j : Fin d, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _)
  simp at this
  linarith

lemma E_mul {d : ℕ} (a b : Fin d → ℤ) (k : Fin d → ℝ) : E a k * E b k = E (a + b) k := by
  unfold E
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  ring

/- Section: W1: character integrals -/

namespace W1

lemma integral_char_1d (a : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * ((t : ℂ) * (a : ℂ)))
      = if a = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases ha : a = 0
  · subst ha
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, if_true]
    simp only [intervalIntegral.integral_const]
    rw [Complex.real_smul]
    push_cast
    ring
  · rw [if_neg ha]
    have hc : Complex.I * (a : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast ha
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((t : ℂ) * (a : ℂ))))
        = fun t : ℝ => Complex.exp ((Complex.I * (a : ℂ)) * (t : ℂ)) := by
      funext t
      congr 1
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have hper : Complex.exp ((Complex.I * (a : ℂ)) * ((Real.pi : ℝ) : ℂ))
        = Complex.exp ((Complex.I * (a : ℂ)) * ((-Real.pi : ℝ) : ℂ)) := by
      have h2 : (Complex.I * (a : ℂ)) * ((Real.pi : ℝ) : ℂ)
          = (Complex.I * (a : ℂ)) * ((-Real.pi : ℝ) : ℂ)
            + (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

end W1

lemma integral_E {d : ℕ} (m : Fin d → ℤ) :
    ∫ k in box d, E m k = if m = 0 then (((2 * Real.pi) ^ d : ℝ) : ℂ) else 0 := by
  have hE : ∀ k : Fin d → ℝ, E m k
      = ∏ j, Complex.exp (Complex.I * (((k j : ℝ) : ℂ) * ((m j : ℤ) : ℂ))) := by
    intro k
    unfold E
    rw [Finset.mul_sum, Complex.exp_sum]
  simp_rw [hE]
  rw [box, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod
    (fun (j : Fin d) (t : ℝ) => Complex.exp (Complex.I * ((t : ℂ) * ((m j : ℤ) : ℂ))))]
  simp_rw [W1.integral_char_1d]
  by_cases hm : m = 0
  · rw [if_pos hm]
    subst hm
    simp only [Pi.zero_apply, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  · rw [if_neg hm]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
    simp only [Pi.zero_apply] at hj
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [if_neg hj]

/- Section: W2: expansion of `S^n` into characters -/

namespace W2

lemma E_single {d : ℕ} (j : Fin d) (s : ℤ) (k : Fin d → ℝ) :
    E (Pi.single j s) k = Complex.exp (Complex.I * (((k j : ℝ) : ℂ) * ((s : ℤ) : ℂ))) := by
  unfold E
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma S_cast {d : ℕ} (k : Fin d → ℝ) :
    ((S k : ℝ) : ℂ) = ∑ e : Fin d × Bool, E (v e) k := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  unfold S v
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W2.E_single, W2.E_single, Complex.two_cos]
  push_cast
  congr 1
  · congr 1
    ring
  · congr 1
    ring

lemma prod_E {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → Fin d → ℤ)
    (k : Fin d → ℝ) : ∏ l ∈ s, E (a l) k = E (∑ l ∈ s, a l) k := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, E_mul]

lemma abs_v_le {d : ℕ} (e : Fin d × Bool) (j : Fin d) : |v e j| ≤ 1 := by
  unfold v
  rw [Pi.single_apply]
  split_ifs
  · simp
  · simp
  · simp

end W2

lemma S_pow_expand {d : ℕ} (n : ℕ) (k : Fin d → ℝ) :
    ((S k ^ n : ℝ) : ℂ) = ∑ w : Fin n → Fin d × Bool, E (∑ l, v (w l)) k := by
  rw [Complex.ofReal_pow, W2.S_cast, ← Fin.prod_const n, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact W2.prod_E _ _ _

lemma abs_sum_v_le {d : ℕ} (n : ℕ) (w : Fin n → Fin d × Bool) (j : Fin d) :
    |(∑ l, v (w l)) j| ≤ (n : ℤ) := by
  rw [Finset.sum_apply]
  calc |∑ l, v (w l) j| ≤ ∑ l, |v (w l) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin n, (1 : ℤ) := Finset.sum_le_sum fun l _ => W2.abs_v_le _ _
    _ = n := by simp

/- Section: W3: head integrals -/

namespace W3

lemma expand_integral {d : ℕ} (z : Fin d → ℤ) (n : ℕ) :
    ∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ) =
      ∑ w : Fin n → Fin d × Bool, ∫ k in box d, E (z + ∑ l, v (w l)) k := by
  have h : (fun k => E z k * ((S k ^ n : ℝ) : ℂ)) =
      fun k => ∑ w : Fin n → Fin d × Bool, E (z + ∑ l, v (w l)) k := by
    funext k
    rw [S_pow_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [E_mul]
  rw [h, integral_finsetSum]
  intro w _
  exact integrableOn_box (E_continuous _)

end W3

lemma head_integral_im {d : ℕ} (z : Fin d → ℤ) (n : ℕ) :
    (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)).im = 0 := by
  rw [W3.expand_integral, Complex.im_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [integral_E]
  split_ifs
  · exact Complex.ofReal_im _
  · exact Complex.zero_im

lemma head_integral_zero {d : ℕ} (z : Fin d → ℤ) (n : ℕ) (h : ∃ j, (n : ℤ) < |z j|) :
    ∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ) = 0 := by
  obtain ⟨j, hj⟩ := h
  rw [W3.expand_integral]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [integral_E, if_neg]
  intro hw
  have h1 := abs_sum_v_le n w j
  have h2 : (z + ∑ l, v (w l)) j = 0 := by
    rw [hw]
    rfl
  rw [Pi.add_apply] at h2
  have h3 : z j = -(∑ l, v (w l)) j := by linarith
  rw [h3, abs_neg] at hj
  linarith

/- Section: W4: the finite geometric split and the remainder bound -/

namespace W4

lemma c_sub_S_ge {d : ℕ} (p : ℝ) (k : Fin d → ℝ) :
    p ≤ 2 * (d : ℝ) + p - S k := by
  have h1 := abs_S_le k
  have h2 := le_abs_self (S k)
  linarith

lemma c_sub_S_pos {d : ℕ} (p : ℝ) (hp : 0 < p) (k : Fin d → ℝ) :
    0 < 2 * (d : ℝ) + p - S k :=
  lt_of_lt_of_le hp (c_sub_S_ge p k)

lemma geom_real (c s : ℝ) (hc : c ≠ 0) (hcs : c - s ≠ 0) (N : ℕ) :
    1 / (c - s) = ∑ n ∈ Finset.range N, s ^ n / c ^ (n + 1) + (s / c) ^ N / (c - s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [div_pow, div_pow]
    field_simp
    ring

lemma norm_E {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) : ‖E m k‖ = 1 := by
  unfold E
  have h : (∑ j, ((k j : ℝ) : ℂ) * ((m j : ℤ) : ℂ)) = ((∑ j, k j * (m j : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.norm_exp_I_mul_ofReal]

lemma pointwise {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ) (k : Fin d → ℝ) :
    Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) / ((gam k + p : ℝ) : ℂ)
      / (((2 * Real.pi) ^ d : ℝ) : ℂ) =
    ∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (E z k * ((S k ^ n : ℝ) : ℂ))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          (E z k * (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)) := by
  have hc : 0 < 2 * (d : ℝ) + p := by positivity
  have hcs := c_sub_S_pos p hp k
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hg : gam k + p = 2 * (d : ℝ) + p - S k := by
    rw [gam_eq]
    ring
  have key : 1 / (gam k + p) / (2 * Real.pi) ^ d =
      ∑ n ∈ Finset.range N, 1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) * S k ^ n
        + 1 / (2 * Real.pi) ^ d * ((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k)) := by
    rw [hg, geom_real _ (S k) hc.ne' hcs.ne' N, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    · field_simp
  have lhs : Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))
      / ((gam k + p : ℝ) : ℂ) / (((2 * Real.pi) ^ d : ℝ) : ℂ) =
      E z k * ((1 / (gam k + p) / (2 * Real.pi) ^ d : ℝ) : ℂ) := by
    unfold E
    push_cast
    ring
  rw [lhs, key]
  push_cast
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · ring

/-- `G_split` with the intended parenthesization (each head integral and the
remainder integral bracketed). -/
lemma G_split' {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ) :
    G d p z = (∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          (∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)) := by
  have e1 : G d p z = ∫ k in box d,
      (∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (E z k * ((S k ^ n : ℝ) : ℂ))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          (E z k * (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ))) := by
    unfold G
    exact congrArg (fun f => ∫ k in box d, f k) (funext (W4.pointwise p hp z N))
  have hf : ∀ n ∈ Finset.range N, Integrable (fun k =>
      ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
        (E z k * ((S k ^ n : ℝ) : ℂ))) (volume.restrict (box d)) := by
    intro n _
    apply integrableOn_box
    exact continuous_const.mul ((E_continuous z).mul
      (Complex.continuous_ofReal.comp (S_continuous.pow n)))
  have hg : Integrable (fun k => ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
      (E z k * (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)))
      (volume.restrict (box d)) := by
    apply integrableOn_box
    refine continuous_const.mul ((E_continuous z).mul (Complex.continuous_ofReal.comp ?_))
    exact Continuous.div ((S_continuous.div_const _).pow N) (continuous_const.sub S_continuous)
      (fun k => (W4.c_sub_S_pos p hp k).ne')
  rw [e1, integral_add (integrable_finsetSum _ hf) hg, integral_finsetSum _ hf,
    integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  exact integral_const_mul _ _


end W4

lemma G_split {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ) :
    G d p z = (∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          (∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)) :=
  W4.G_split' p hp z N

lemma rem_bound {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ) :
    ‖((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          ∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)‖
      ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := by
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hc : 0 < 2 * (d : ℝ) + p := by positivity
  have hbound : ∀ k ∈ box d, ‖E z k *
      (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)‖
        ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := by
    intro k _
    have hcs := W4.c_sub_S_pos p hp k
    rw [norm_mul, W4.norm_E, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_div, abs_of_pos hc, abs_of_pos hcs]
    have h1 : |S k| / (2 * (d : ℝ) + p) ≤ 2 * (d : ℝ) / (2 * (d : ℝ) + p) :=
      div_le_div_of_nonneg_right (abs_S_le k) hc.le
    have h2 : (|S k| / (2 * (d : ℝ) + p)) ^ N ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N :=
      pow_le_pow_left₀ (by positivity) h1 N
    calc (|S k| / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k)
        ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) :=
          div_le_div_of_nonneg_right h2 hcs.le
      _ ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p :=
          div_le_div_of_nonneg_left (by positivity) hp (W4.c_sub_S_ge p k)
  have hI := norm_setIntegral_le_of_norm_le_const (volume_box_lt_top d) hbound
  rw [volume_box] at hI
  have hpos : (0 : ℝ) < 1 / (2 * Real.pi) ^ d := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  calc 1 / (2 * Real.pi) ^ d * ‖∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)‖
      ≤ 1 / (2 * Real.pi) ^ d *
          ((2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p * (2 * Real.pi) ^ d) :=
        mul_le_mul_of_nonneg_left hI hpos.le
    _ = (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := by
        field_simp

/- Section: W5: assembly -/

namespace W5

/-- The intended shape of `G_split`, with the head sum and the head integrals parenthesised. -/
lemma norm_le_of_split {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ)
    (hN : ∀ n < N, ∃ j, (n : ℤ) < |z j|)
    (hs : G d p z = (∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          ∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)) :
    ‖G d p z‖ ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := by
  rw [hs]
  have h0 : ∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [head_integral_zero z n (hN n (Finset.mem_range.mp hn)), mul_zero]
  rw [h0, zero_add]
  exact rem_bound p hp z N

lemma abs_im_le_of_split {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ)
    (hs : G d p z = (∑ n ∈ Finset.range N,
        ((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
          (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ)))
      + ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) *
          ∫ k in box d, E z k *
            (((S k / (2 * (d : ℝ) + p)) ^ N / (2 * (d : ℝ) + p - S k) : ℝ) : ℂ)) :
    |(G d p z).im| ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := by
  rw [hs, Complex.add_im, Complex.im_sum]
  have h0 : ∑ n ∈ Finset.range N,
      (((1 / ((2 * Real.pi) ^ d * (2 * (d : ℝ) + p) ^ (n + 1)) : ℝ) : ℂ) *
        (∫ k in box d, E z k * ((S k ^ n : ℝ) : ℂ))).im = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Complex.im_ofReal_mul, head_integral_im z n, mul_zero]
  rw [h0, zero_add]
  exact (Complex.abs_im_le_norm _).trans (rem_bound p hp z N)

lemma eq_zero_of_abs_le_pow {d : ℕ} (p : ℝ) (hp : 0 < p) (x : ℝ)
    (hb : ∀ N : ℕ, |x| ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p) : x = 0 := by
  have hq0 : 0 ≤ 2 * (d : ℝ) / (2 * (d : ℝ) + p) := by positivity
  have hq1 : 2 * (d : ℝ) / (2 * (d : ℝ) + p) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlim : Filter.Tendsto (fun N : ℕ => (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p)
      Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).div_const p
    simpa using this
  have h : |x| ≤ 0 := ge_of_tendsto' hlim hb
  exact abs_nonpos_iff.mp h

end W5

lemma G_norm_le {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ)
    (hN : ∀ n < N, ∃ j, (n : ℤ) < |z j|) :
    ‖G d p z‖ ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p :=
  W5.norm_le_of_split p hp z N hN (G_split p hp z N)

lemma G_im {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) : (G d p z).im = 0 :=
  W5.eq_zero_of_abs_le_pow p hp _ fun N => W5.abs_im_le_of_split p hp z N (G_split p hp z N)

lemma exists_coord_of_lt_norm {d : ℕ} (z : Fin d → ℤ) (n : ℕ) (h : (n : ℝ) < ‖z‖) :
    ∃ j, (n : ℤ) < |z j| := by
  by_contra hc
  push Not at hc
  have hle : ‖z‖ ≤ (n : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun j => ?_
    rw [Int.norm_eq_abs]
    have hj := hc j
    exact_mod_cast hj
  linarith

theorem main_proof : ∀ (d : ℕ) (p : ℝ), 0 < p → ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
    ∀ x y : Fin d → ℤ,
      (G d p (x - y)).im = 0 ∧
      ‖G d p (x - y)‖ ≤ K * Real.exp (-α * ‖x - y‖) ∧
      ‖G d p (x - y)‖ ≤ K * Real.exp (α * ‖x - y‖) := by
  intro d p hp
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.log (1 + p / (2 * (d : ℝ) + 1)) := ⟨_, rfl⟩
  have hd1 : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  have hpd : 0 < p / (2 * (d : ℝ) + 1) := div_pos hp hd1
  have hαpos : 0 < α := by
    rw [hα]
    exact Real.log_pos (by linarith)
  refine ⟨1 / p, α, by positivity, hαpos, fun x y => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin d → ℤ, z = x - y := ⟨_, rfl⟩
  rw [← hz]
  have hdecay : ‖G d p z‖ ≤ 1 / p * Real.exp (-α * ‖z‖) := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈‖z‖⌉₊ := ⟨_, rfl⟩
    have hG := G_norm_le p hp z N (fun n hn => exists_coord_of_lt_norm z n
      (Nat.lt_ceil.mp (hN ▸ hn)))
    have hq0 : 0 ≤ 2 * (d : ℝ) / (2 * (d : ℝ) + p) := by positivity
    have hqe : 2 * (d : ℝ) / (2 * (d : ℝ) + p) ≤ Real.exp (-α) := by
      rw [Real.exp_neg, hα, Real.exp_log (by linarith)]
      have he : 1 + p / (2 * (d : ℝ) + 1) = (2 * (d : ℝ) + 1 + p) / (2 * (d : ℝ) + 1) := by
        field_simp
      rw [he, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N ≤ Real.exp (-α) ^ N :=
      pow_le_pow_left₀ hq0 hqe N
    have h2 : Real.exp (-α) ^ N = Real.exp (-α * N) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (-α * N) ≤ Real.exp (-α * ‖z‖) := by
      apply Real.exp_le_exp.mpr
      have hzN : ‖z‖ ≤ (N : ℝ) := hN ▸ Nat.le_ceil _
      nlinarith
    calc ‖G d p z‖ ≤ (2 * (d : ℝ) / (2 * (d : ℝ) + p)) ^ N / p := hG
      _ ≤ Real.exp (-α * ‖z‖) / p := by
        gcongr
        exact h1.trans (h2.le.trans h3)
      _ = 1 / p * Real.exp (-α * ‖z‖) := by ring
  refine ⟨G_im p hp z, hdecay, hdecay.trans ?_⟩
  have hneg : -α * ‖z‖ ≤ α * ‖z‖ := by nlinarith [norm_nonneg z]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by positivity)

end Sol
end OMA.S_mo_365164

theorem OMA.solution : type_of% @OMA.S_mo_365164.main := by
  exact OMA.S_mo_365164.Sol.main_proof
