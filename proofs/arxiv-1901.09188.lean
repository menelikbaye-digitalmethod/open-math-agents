import OMAStatements.S_arxiv_1901_09188

/-!
Proof of Proposition 1.2 of arXiv 1901.09188 (Arbel, Marchal, Nguyen): symmetry is neither
sufficient nor necessary for strict sub-Gaussianity, using the paper's two Dirac mixtures.

* Not sufficient: the symmetric law (1/200) at -1 and at 1, (99/100) at 0 (the paper's (20) with
  eta = 1/100) has variance 1/100, but its moment generating function at t = 5 exceeds
  exp(1/8), since exp 5 is at least 65 and exp(1/8) is below 8/7.
* Not necessary: the law (22) with masses 1/13, 4/7, 32/91 at -2, -1/2, 5/4 has mean 0,
  variance 1 and nonzero fifth moment, so it is not symmetric. The paper checks its strict
  sub-Gaussianity numerically; here it is proved for every t. With m k the k-th moment, the
  series of the moment generating function is the sum of m k t^k / k!. Each odd term is bounded
  through |t|^(2j+1) at most (t^(2j) + t^(2j+2)) / 2, which leaves even coefficients f j; these are
  at most 1 / (2^j j!), the coefficients of exp(t^2/2), by direct evaluation for j below 7 and by
  |m k| at most 2^k with (j+4) 8^j j! at most 2 (2j)! beyond.
-/

open Finset Filter Topology

namespace OMA.P1901.T

noncomputable def m (k : ℕ) : ℝ := 1/13 * (-2:ℝ)^k + 4/7 * (-1/2:ℝ)^k + 32/91 * (5/4:ℝ)^k

noncomputable def h (k : ℕ) : ℝ := |m (2*k+1)| / (2 * (2*k+1).factorial)

noncomputable def g (N : ℕ) : ℝ := if N = 0 then 0 else h (N-1)

noncomputable def f (j : ℕ) : ℝ := m (2*j) / (2*j).factorial + h j + g j

lemma m_even_nonneg (j : ℕ) : 0 ≤ m (2*j) := by
  unfold m; rw [pow_mul, pow_mul, pow_mul]; positivity

lemma h_nonneg (k : ℕ) : 0 ≤ h k := by unfold h; positivity

lemma g_nonneg (k : ℕ) : 0 ≤ g k := by unfold g; split_ifs <;> [exact le_rfl; exact h_nonneg _]

lemma abs_m_le (k : ℕ) : |m k| ≤ 2^k := by
  unfold m
  have h1 : |(-2:ℝ)^k| = 2^k := by rw [abs_pow]; norm_num
  have h2 : |(-1/2:ℝ)^k| ≤ 2^k := by
    rw [abs_pow]; norm_num
    exact le_trans (pow_le_one₀ (by norm_num) (by norm_num)) (one_le_pow₀ (by norm_num))
  have h3 : |(5/4:ℝ)^k| ≤ 2^k := by
    rw [abs_pow]; norm_num; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc _ ≤ |1/13 * (-2:ℝ)^k| + |4/7 * (-1/2:ℝ)^k| + |32/91 * (5/4:ℝ)^k| := abs_add_three _ _ _
    _ = 1/13 * |(-2:ℝ)^k| + 4/7 * |(-1/2:ℝ)^k| + 32/91 * |(5/4:ℝ)^k| := by
        simp only [abs_mul]; norm_num
    _ ≤ 1/13 * 2^k + 4/7 * 2^k + 32/91 * 2^k := by gcongr; exact h1.le
    _ = 2^k := by ring

lemma nat_bound (j : ℕ) (hj : 7 ≤ j) : (j+4) * 8^j * j.factorial ≤ 2 * (2*j).factorial := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have e1 : (2*(j+1)).factorial = (2*j+2)*(2*j+1)*(2*j).factorial := by
      rw [show 2*(j+1) = (2*j+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [e1, Nat.factorial_succ, pow_succ]
    have : (j+1+4)*8*(j+1) ≤ (j+4)*((2*j+2)*(2*j+1)) := by
      have h7 : 49 ≤ j*j := Nat.mul_le_mul hj hj
      have h8 : 49*(j+1) ≤ j*j*(j+1) := Nat.mul_le_mul_right _ h7
      nlinarith
    calc (j+1+4) * (8^j*8) * ((j+1) * j.factorial)
        = ((j+1+4)*8*(j+1)) * (8^j * j.factorial) := by ring
      _ ≤ ((j+4)*((2*j+2)*(2*j+1))) * (8^j * j.factorial) := Nat.mul_le_mul_right _ this
      _ = ((2*j+2)*(2*j+1)) * ((j+4) * 8^j * j.factorial) := by ring
      _ ≤ ((2*j+2)*(2*j+1)) * (2 * (2*j).factorial) := Nat.mul_le_mul_left _ ih
      _ = 2 * ((2 * j + 2) * (2 * j + 1) * (2 * j).factorial) := by ring


lemma f_small : ∀ j < 7, f j ≤ 1 / (2^j * j.factorial) := by
  intro j hj
  interval_cases j <;> norm_num [f, m, h, g, Nat.factorial, abs_of_nonneg, abs_of_nonpos]

lemma f_large (j : ℕ) (hj : 7 ≤ j) : f j ≤ 1 / (2^j * j.factorial) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hg : g (i+1) = h i := by simp [g]
  have F0 : (0:ℝ) < ((2*(i+1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e1 : ((2*(i+1)).factorial : ℝ) = (2*i+2) * ((2*i+1).factorial : ℝ) := by
    rw [show 2*(i+1) = (2*i+1)+1 by ring, Nat.factorial_succ]; push_cast; ring
  have e2 : ((2*(i+1)+1).factorial : ℝ) = (2*i+3) * ((2*(i+1)).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have G0 : (0:ℝ) < ((2*i+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set A : ℝ := ((2*i+1).factorial : ℝ)
  have p1 : m (2*(i+1)) ≤ 4^(i+1) := by
    have := (le_abs_self _).trans (abs_m_le (2*(i+1))); rw [pow_mul] at this; norm_num at this; exact this
  have p2 : |m (2*(i+1)+1)| ≤ 2 * 4^(i+1) := by
    have := abs_m_le (2*(i+1)+1); rw [pow_succ, pow_mul] at this; norm_num at this; linarith
  have p3 : |m (2*i+1)| ≤ 2 * 4^i := by
    have := abs_m_le (2*i+1); rw [pow_succ, pow_mul] at this; norm_num at this; linarith
  have key : f (i+1) ≤ 4^(i+1) * ((i+1:ℝ)+4) / (2 * ((2*(i+1)).factorial : ℝ)) := by
    unfold f; rw [hg]; unfold h
    rw [e2]
    set F : ℝ := ((2*(i+1)).factorial : ℝ)
    have t1 : m (2*(i+1)) / F ≤ 4^(i+1) / F := div_le_div_of_nonneg_right p1 F0.le
    have t2 : |m (2*(i+1)+1)| / (2 * ((2*(i:ℝ)+3) * F)) ≤ 4^(i+1) / F := by
      rw [div_le_div_iff₀ (by positivity) F0]
      have : (1:ℝ) ≤ 2*(i:ℝ)+3 := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      have hp : (0:ℝ) ≤ 4^(i+1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right p2 F0.le, mul_le_mul_of_nonneg_left this (mul_nonneg hp F0.le)]
    have t3 : |m (2*i+1)| / (2 * ((2*i+1).factorial : ℝ)) ≤ 4^(i+1) * ((i:ℝ)+1) / (2 * F) := by
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : (0:ℝ) ≤ 4^i := by positivity
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right p3 (mul_pos (by positivity : (0:ℝ) < 2 * (2*i+2)) G0).le]
    calc _ ≤ 4^(i+1) / F + 4^(i+1) / F + 4^(i+1) * ((i:ℝ)+1) / (2 * F) := by linarith
      _ = _ := by field_simp; ring
  refine key.trans ?_
  have nb := nat_bound (i+1) hj
  have nb' : ((i+1:ℝ)+4) * 8^(i+1) * ((i+1).factorial : ℝ) ≤ 2 * ((2*(i+1)).factorial : ℝ) := by
    exact_mod_cast nb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (8:ℝ)^(i+1) = 4^(i+1) * 2^(i+1) := by rw [← mul_pow]; norm_num
  rw [this] at nb'
  nlinarith [nb']

lemma f_le (j : ℕ) : f j ≤ 1 / (2^j * j.factorial) := by
  rcases lt_or_ge j 7 with hj | hj
  · exact f_small j hj
  · exact f_large j hj

noncomputable def a (t : ℝ) (k : ℕ) : ℝ := m k * t^k / k.factorial

noncomputable def M (t : ℝ) : ℝ :=
  1/13 * Real.exp (-2 * t) + 4/7 * Real.exp (-1/2 * t) + 32/91 * Real.exp (5/4 * t)

lemma hasSum_exp (y : ℝ) : HasSum (fun n : ℕ => y^n / n.factorial) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y

lemma hasSum_a (t : ℝ) : HasSum (a t) (M t) := by
  have := (((hasSum_exp (-2*t)).mul_left (1/13)).add ((hasSum_exp (-1/2*t)).mul_left (4/7))).add
    ((hasSum_exp (5/4*t)).mul_left (32/91))
  have e : (fun k : ℕ => 1/13 * ((-2*t)^k / k.factorial) + 4/7 * ((-1/2*t)^k / k.factorial)
      + 32/91 * ((5/4*t)^k / k.factorial)) = a t := by
    funext k; simp only [a, m, mul_pow]; ring
  rw [e] at this; exact this

lemma odd_le (t : ℝ) (k : ℕ) : a t (2*k+1) ≤ h k * (t^(2*k) + t^(2*k+2)) := by
  unfold a h
  have hf : (0:ℝ) < ((2*k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have amgm : |t|^(2*k+1) ≤ (t^(2*k) + t^(2*k+2)) / 2 := by
    have e0 : t^(2*k) = |t|^(2*k) := by rw [pow_mul, pow_mul, sq_abs]
    have e2 : t^(2*k+2) = |t|^(2*k+2) := by rw [show 2*k+2 = 2*(k+1) by ring, pow_mul, pow_mul, sq_abs]
    rw [e0, e2]
    have hq : 0 ≤ |t|^(2*k) * (|t| - 1)^2 := by positivity
    have : |t|^(2*k+1) = |t|^(2*k) * |t| := pow_succ _ _
    have : |t|^(2*k+2) = |t|^(2*k) * |t|^2 := by rw [pow_add]
    nlinarith
  have h1 : m (2*k+1) * t^(2*k+1) ≤ |m (2*k+1)| * |t|^(2*k+1) := by
    rw [← abs_pow, ← abs_mul]; exact le_abs_self _
  calc m (2*k+1) * t^(2*k+1) / ((2*k+1).factorial : ℝ)
      ≤ |m (2*k+1)| * ((t^(2*k) + t^(2*k+2)) / 2) / ((2*k+1).factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hf.le
        exact h1.trans (mul_le_mul_of_nonneg_left amgm (abs_nonneg _))
    _ = _ := by field_simp

lemma partial_le (t : ℝ) (N : ℕ) :
    ∑ k ∈ range (2*N), a t k ≤ ∑ j ∈ range N, f j * t^(2*j) + g N * t^(2*N) := by
  induction N with
  | zero => simp [g]
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ]
    have ho := odd_le t N
    have he : a t (2*N) = m (2*N) / (2*N).factorial * t^(2*N) := by unfold a; ring
    have hg1 : g (N+1) = h N := by simp [g]
    rw [hg1, show 2*N+1+1 = 2*N+2 by ring, he]
    have hfN : f N = m (2*N) / (2*N).factorial + h N + g N := rfl
    rw [hfN]; rw [mul_add] at ho
    linarith

lemma M_le (t : ℝ) : M t ≤ Real.exp (t^2/2) := by
  have tend : Tendsto (fun N => ∑ k ∈ range (2*N), a t k) atTop (𝓝 (M t)) :=
    (hasSum_a t).tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => by show n ≤ 2*n; omega) tendsto_id)
  refine le_of_tendsto' tend (fun N => ?_)
  refine (partial_le t N).trans ?_
  have t2 : ∀ j, 0 ≤ t^(2*j) := fun j => by rw [pow_mul]; positivity
  calc ∑ j ∈ range N, f j * t^(2*j) + g N * t^(2*N)
      ≤ ∑ j ∈ range (N+1), f j * t^(2*j) := by
        rw [sum_range_succ]
        have h1 : g N ≤ f N := by
          have := div_nonneg (m_even_nonneg N) (Nat.cast_nonneg (α := ℝ) (2*N).factorial)
          unfold f; linarith [h_nonneg N]
        have h2 := mul_le_mul_of_nonneg_right h1 (t2 N)
        linarith
    _ ≤ ∑ j ∈ range (N+1), (t^2/2)^j / j.factorial := by
        apply sum_le_sum; intro j _
        have := mul_le_mul_of_nonneg_right (f_le j) (t2 j)
        refine this.trans (le_of_eq ?_)
        rw [pow_mul, div_pow]; field_simp
    _ ≤ Real.exp (t^2/2) := Real.sum_le_exp_of_nonneg (by positivity) _

end OMA.P1901.T

namespace OMA.P1901.W
open MeasureTheory ProbabilityTheory OMA.S_arxiv_1901_09188

noncomputable def nu (p q r a b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b +
    ENNReal.ofReal r • Measure.dirac c

lemma nu_integrable (p q r a b c : ℝ) (F : ℝ → ℝ) : Integrable F (nu p q r a b c) := by
  unfold nu
  refine ((Integrable.smul_measure ?_ ENNReal.ofReal_ne_top).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top) <;> exact integrable_dirac (by simp)

lemma nu_integral (p q r a b c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (F : ℝ → ℝ) :
    ∫ x, F x ∂(nu p q r a b c) = p * F a + q * F b + r * F c := by
  unfold nu
  have i1 : Integrable F (ENNReal.ofReal p • Measure.dirac a) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  have i2 : Integrable F (ENNReal.ofReal q • Measure.dirac b) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  have i3 : Integrable F (ENNReal.ofReal r • Measure.dirac c) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  rw [integral_add_measure (i1.add_measure i2) i3, integral_add_measure i1 i2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hr]
  simp [smul_eq_mul]

lemma nu_prob (p q r a b c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h1 : p + q + r = 1) :
    IsProbabilityMeasure (nu p q r a b c) := by
  constructor
  simp only [nu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (by linarith) hr, h1, ENNReal.ofReal_one]

lemma nu_bounded (p q r a b c C : ℝ) (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C) :
    IsBoundedLaw (nu p q r a b c) := by
  refine ⟨C, ?_⟩
  rw [ae_iff]
  have hS : MeasurableSet {x : ℝ | ¬ |x| ≤ C} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  simp only [nu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  simp [Set.indicator, ha, hb, hc]

noncomputable def μA : Measure ℝ := nu (1/13) (4/7) (32/91) (-2) (-1/2) (5/4)
noncomputable def μS : Measure ℝ := nu (1/200) (1/200) (99/100) (-1) 1 0

lemma μA_int (F : ℝ → ℝ) : ∫ x, F x ∂μA = 1/13 * F (-2) + 4/7 * F (-1/2) + 32/91 * F (5/4) :=
  nu_integral _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) F

lemma μS_int (F : ℝ → ℝ) : ∫ x, F x ∂μS = 1/200 * F (-1) + 1/200 * F 1 + 99/100 * F 0 :=
  nu_integral _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) F

lemma μA_mean : ∫ x, x ∂μA = 0 := by rw [μA_int (fun x => x)]; norm_num
lemma μS_mean : ∫ x, x ∂μS = 0 := by rw [μS_int (fun x => x)]; norm_num

lemma μA_var : variance id μA = 1 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id]; rw [μA_mean, μA_int (fun x => (x - 0)^2)]; norm_num

lemma μS_var : variance id μS = 1/100 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id]; rw [μS_mean, μS_int (fun x => (x - 0)^2)]; norm_num

lemma partA :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ ¬ IsSymmetricLaw μ ∧
        IsStrictlySubGaussian μ := by
  refine ⟨μA, nu_prob _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nu_bounded _ _ _ _ _ _ 2 (by norm_num [abs_of_neg]) (by norm_num [abs_of_neg])
      (by norm_num [abs_of_pos]), ?_, ?_⟩
  · intro hs
    unfold IsSymmetricLaw at hs
    rw [μA_mean] at hs
    have h5 : ∫ x, x^5 ∂(μA.map (fun x => 2 * 0 - x)) = ∫ x, x^5 ∂μA := by rw [hs]
    rw [integral_map (by fun_prop : AEMeasurable (fun x : ℝ => 2 * 0 - x) μA)
      ((continuous_pow 5).aestronglyMeasurable)] at h5
    rw [μA_int (fun x => (2 * 0 - x)^5), μA_int (fun x => x^5)] at h5
    norm_num at h5
  · unfold IsStrictlySubGaussian
    rw [μA_mean, μA_var]
    refine ⟨fun t => nu_integrable _ _ _ _ _ _ _, fun t => ?_⟩
    unfold mgf
    rw [μA_int (fun x => Real.exp (t * (x - 0)))]
    have := OMA.P1901.T.M_le t
    unfold OMA.P1901.T.M at this
    simp only [sub_zero, Real.toNNReal_one, NNReal.coe_one, one_mul]
    convert this using 2 <;> ring_nf

lemma partS :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ IsSymmetricLaw μ ∧
        ¬ IsStrictlySubGaussian μ := by
  refine ⟨μS, nu_prob _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nu_bounded _ _ _ _ _ _ 1 (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · unfold IsSymmetricLaw
    rw [μS_mean]
    have hm : Measurable (fun x : ℝ => 2 * 0 - x) := by fun_prop
    simp only [μS, nu, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_dirac' hm]
    norm_num
    rw [add_comm (ENNReal.ofReal (1/200) • Measure.dirac (1:ℝ))]
  · rintro ⟨-, hle⟩
    have h := hle 5
    unfold mgf at h
    rw [μS_mean, μS_var, μS_int (fun x => Real.exp (5 * (x - 0)))] at h
    have e5 : (65 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (x := 5) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have eq : Real.exp (1/8) < 8/7 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 1/8) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have hpos := Real.exp_pos (-5)
    norm_num at h
    linarith

theorem final :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ IsSymmetricLaw μ ∧
        ¬ IsStrictlySubGaussian μ) ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ ¬ IsSymmetricLaw μ ∧
        IsStrictlySubGaussian μ) := ⟨partS, partA⟩

end OMA.P1901.W

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_09188.main := OMA.P1901.W.final
