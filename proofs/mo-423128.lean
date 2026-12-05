import OMAStatements.S_mo_423128

open OMA.S_mo_423128

universe u

lemma OMA.sum_cons {E : Type u} [Fintype E] (n : ℕ) (F : (Fin (n + 1) → E) → ℝ) :
    ∑ w, F w = ∑ x : E, ∑ w : Fin n → E, F (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => E)) _ _ (fun _ => rfl)).symm

lemma OMA.moments {E : Type u} [Fintype E] (p h : E → ℝ) (hsum : ∑ x, p x = 1)
    (h0 : ∑ x, p x * h x = 0) (n : ℕ) :
    (∑ w : Fin n → E, ∏ i, p (w i)) = 1 ∧
    (∑ w : Fin n → E, (∏ i, p (w i)) * ∑ i, h (w i)) = 0 ∧
    (∑ w : Fin n → E, (∏ i, p (w i)) * (∑ i, h (w i)) ^ 2) = n * ∑ x, p x * h x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.sum_cons]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [← Finset.mul_sum, i1, mul_one, hsum]
    · rw [OMA.sum_cons]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have key : ∀ x : E, ∑ w : Fin n → E, p x * (∏ i, p (w i)) * (h x + ∑ i, h (w i))
          = p x * h x * (∑ w : Fin n → E, ∏ i, p (w i))
            + p x * ∑ w : Fin n → E, (∏ i, p (w i)) * ∑ i, h (w i) := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      simp_rw [key, i1, i2]
      simpa using h0
    · rw [OMA.sum_cons]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have key : ∀ x : E, ∑ w : Fin n → E, p x * (∏ i, p (w i)) * (h x + ∑ i, h (w i)) ^ 2
          = p x * h x ^ 2 * (∑ w : Fin n → E, ∏ i, p (w i))
            + 2 * (p x * h x) * (∑ w : Fin n → E, (∏ i, p (w i)) * ∑ i, h (w i))
            + p x * ∑ w : Fin n → E, (∏ i, p (w i)) * (∑ i, h (w i)) ^ 2 := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      simp_rw [key, i1, i2, i3]
      simp only [mul_one, mul_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
      push_cast
      ring

/-- Entropy. -/
noncomputable def OMA.HH {E : Type u} [Fintype E] (p : E → ℝ) : ℝ := ∑ x, Real.negMulLog (p x)

/-- Centred information content of a letter. -/
noncomputable def OMA.hh {E : Type u} [Fintype E] (p : E → ℝ) (x : E) : ℝ :=
  -Real.log (p x) - OMA.HH p

/-- Probability of a word. -/
noncomputable def OMA.PP {E : Type u} (p : E → ℝ) {n : ℕ} (w : Fin n → E) : ℝ := ∏ i, p (w i)

/-- Centred information content of a word. -/
noncomputable def OMA.SS {E : Type u} [Fintype E] (p : E → ℝ) {n : ℕ} (w : Fin n → E) : ℝ :=
  ∑ i, OMA.hh p (w i)

/-- Variance of the information content of a letter. -/
noncomputable def OMA.VV {E : Type u} [Fintype E] (p : E → ℝ) : ℝ := ∑ x, p x * OMA.hh p x ^ 2

lemma OMA.hh_mean {E : Type u} [Fintype E] (p : E → ℝ) (hsum : ∑ x, p x = 1) :
    ∑ x, p x * OMA.hh p x = 0 := by
  have : ∀ x, p x * OMA.hh p x = Real.negMulLog (p x) - p x * OMA.HH p := by
    intro x
    simp only [OMA.hh, Real.negMulLog]
    ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, OMA.HH]
  ring

lemma OMA.VV_nonneg {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) : 0 ≤ OMA.VV p :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

lemma OMA.PP_nonneg {E : Type u} (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) {n : ℕ} (w : Fin n → E) :
    0 ≤ OMA.PP p w := Finset.prod_nonneg (fun i _ => hp (w i))

lemma OMA.PP_exp {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) {n : ℕ}
    (w : Fin n → E) (hw : 0 < OMA.PP p w) :
    OMA.PP p w = Real.exp (-(OMA.SS p w) - n * OMA.HH p) := by
  have hpos : ∀ i, 0 < p (w i) := by
    intro i
    have hne : p (w i) ≠ 0 := by
      intro h0
      have : OMA.PP p w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [this] at hw
      exact lt_irrefl _ hw
    exact lt_of_le_of_ne (hp _) (Ne.symm hne)
  have h1 : -(OMA.SS p w) - n * OMA.HH p = ∑ i, Real.log (p (w i)) := by
    simp only [OMA.SS, OMA.hh, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, Real.exp_sum]
  exact Finset.prod_congr rfl (fun i _ => (Real.exp_log (hpos i)).symm)

open Classical in
/-- The typical words. -/
noncomputable def OMA.TT {E : Type u} [Fintype E] (p : E → ℝ) (η : ℝ) (n : ℕ) :
    Finset (Fin n → E) :=
  Finset.univ.filter (fun w => OMA.SS p w ^ 2 < (n * η) ^ 2 ∧ 0 < OMA.PP p w)

open Classical in
lemma OMA.cheb {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 0 < n) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → E => w ∉ OMA.TT p η n), OMA.PP p w
      ≤ OMA.VV p / (n * η ^ 2) := by
  obtain ⟨-, -, m2⟩ := OMA.moments p (OMA.hh p) hsum (OMA.hh_mean p hsum) n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n * η) ^ 2 := by positivity
  have step : (n * η) ^ 2 * ∑ w ∈ Finset.univ.filter (fun w : Fin n → E => w ∉ OMA.TT p η n),
      OMA.PP p w ≤ n * OMA.VV p := by
    rw [Finset.mul_sum]
    calc ∑ w ∈ Finset.univ.filter (fun w : Fin n → E => w ∉ OMA.TT p η n), (n * η) ^ 2 * OMA.PP p w
        ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin n → E => w ∉ OMA.TT p η n),
            OMA.PP p w * OMA.SS p w ^ 2 := by
          apply Finset.sum_le_sum
          intro w hw
          rw [Finset.mem_filter] at hw
          have hw2 := hw.2
          simp only [OMA.TT, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hw2
          by_cases hc : OMA.SS p w ^ 2 < (n * η) ^ 2
          · have h0 : OMA.PP p w = 0 := le_antisymm (hw2 hc) (OMA.PP_nonneg p hp w)
            simp [h0]
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (not_lt.mp hc) (OMA.PP_nonneg p hp w)
      _ ≤ ∑ w : Fin n → E, OMA.PP p w * OMA.SS p w ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => mul_nonneg (OMA.PP_nonneg p hp w) (sq_nonneg _))
      _ = n * OMA.VV p := m2
  rw [le_div_iff₀ (by positivity)]
  have : (n * η) ^ 2 = n * (n * η ^ 2) := by ring
  rw [this, mul_assoc] at step
  have := le_of_mul_le_mul_left step hn'
  linarith

open Classical in
lemma OMA.TT_mass {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 0 < n) :
    1 - OMA.VV p / (n * η ^ 2) ≤ ∑ w ∈ OMA.TT p η n, OMA.PP p w := by
  obtain ⟨m0, -, -⟩ := OMA.moments p (OMA.hh p) hsum (OMA.hh_mean p hsum) n
  have hc := OMA.cheb p hp hsum η hη n hn
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → E))
    (fun w => w ∈ OMA.TT p η n) (fun w => OMA.PP p w)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
  have m0' : ∑ w : Fin n → E, OMA.PP p w = 1 := m0
  linarith

lemma OMA.TT_bounds {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x)
    (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 0 < n) (w : Fin n → E) (hw : w ∈ OMA.TT p η n) :
    Real.exp (-(n * (OMA.HH p + η))) ≤ OMA.PP p w ∧
      OMA.PP p w ≤ Real.exp (-(n * (OMA.HH p - η))) := by
  classical
  simp only [OMA.TT, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have habs := abs_lt_of_sq_lt_sq hw.1 (by positivity)
  rw [abs_lt] at habs
  rw [OMA.PP_exp p hp w hw.2]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [habs.1, habs.2]
  · apply Real.exp_le_exp.mpr
    nlinarith [habs.1, habs.2]

lemma OMA.upper {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (ε η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 0 < n) (hV : OMA.VV p / (n * η ^ 2) ≤ ε) :
    (coverSize p ε n : ℝ) ≤ Real.exp (n * (OMA.HH p + η)) := by
  have hmass := OMA.TT_mass p hp hsum η hη n hn
  have hle : coverSize p ε n ≤ (OMA.TT p η n).card := by
    apply Nat.sInf_le
    refine ⟨OMA.TT p η n, rfl, ?_⟩
    change 1 - ε ≤ ∑ w ∈ OMA.TT p η n, OMA.PP p w
    linarith
  obtain ⟨m0, -, -⟩ := OMA.moments p (OMA.hh p) hsum (OMA.hh_mean p hsum) n
  have hcard : ((OMA.TT p η n).card : ℝ) * Real.exp (-(n * (OMA.HH p + η))) ≤ 1 := by
    calc ((OMA.TT p η n).card : ℝ) * Real.exp (-(n * (OMA.HH p + η)))
        = ∑ _w ∈ OMA.TT p η n, Real.exp (-(n * (OMA.HH p + η))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ OMA.TT p η n, OMA.PP p w :=
          Finset.sum_le_sum (fun w hw => (OMA.TT_bounds p hp η hη n hn w hw).1)
      _ ≤ ∑ w : Fin n → E, OMA.PP p w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => OMA.PP_nonneg p hp w)
      _ = 1 := m0
  have hpos := Real.exp_pos (n * (OMA.HH p + η))
  rw [Real.exp_neg] at hcard
  have h2 : ((OMA.TT p η n).card : ℝ) ≤ Real.exp (n * (OMA.HH p + η)) := by
    have := mul_le_mul_of_nonneg_right hcard hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  exact le_trans (by exact_mod_cast hle) h2

lemma OMA.lower {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (n : ℕ) (hn : 0 < n)
    (hV : OMA.VV p / (n * η ^ 2) ≤ (1 - ε) / 2) :
    (1 - ε) / 2 * Real.exp (n * (OMA.HH p - η)) ≤ (coverSize p ε n : ℝ) := by
  classical
  obtain ⟨m0, -, -⟩ := OMA.moments p (OMA.hh p) hsum (OMA.hh_mean p hsum) n
  have hne : {k : ℕ | ∃ A : Finset (Fin n → E), A.card = k ∧
      1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}.Nonempty :=
    ⟨_, Finset.univ, rfl, by rw [m0]; linarith⟩
  obtain ⟨A, hAc, hAm⟩ := Nat.sInf_mem hne
  have hk : A.card = coverSize p ε n := hAc
  have hAm' : 1 - ε ≤ ∑ w ∈ A, OMA.PP p w := hAm
  have hsplit := Finset.sum_filter_add_sum_filter_not A
    (fun w => w ∈ OMA.TT p η n) (fun w => OMA.PP p w)
  have hbad : ∑ w ∈ A.filter (fun w => w ∉ OMA.TT p η n), OMA.PP p w
      ≤ OMA.VV p / (n * η ^ 2) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.subset_univ A))
      (fun w _ _ => OMA.PP_nonneg p hp w)) (OMA.cheb p hp hsum η hη n hn)
  have hgood : ∑ w ∈ A.filter (fun w => w ∈ OMA.TT p η n), OMA.PP p w
      ≤ (A.card : ℝ) * Real.exp (-(n * (OMA.HH p - η))) := by
    calc ∑ w ∈ A.filter (fun w => w ∈ OMA.TT p η n), OMA.PP p w
        ≤ ∑ _w ∈ A.filter (fun w => w ∈ OMA.TT p η n), Real.exp (-(n * (OMA.HH p - η))) :=
          Finset.sum_le_sum (fun w hw =>
            (OMA.TT_bounds p hp η hη n hn w (Finset.mem_filter.mp hw).2).2)
      _ = ((A.filter (fun w => w ∈ OMA.TT p η n)).card : ℝ)
            * Real.exp (-(n * (OMA.HH p - η))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * Real.exp (-(n * (OMA.HH p - η))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact_mod_cast Finset.card_filter_le _ _
  have hpos := Real.exp_pos (n * (OMA.HH p - η))
  have h3 : (1 - ε) / 2 ≤ (A.card : ℝ) * Real.exp (-(n * (OMA.HH p - η))) := by linarith
  rw [Real.exp_neg] at h3
  have := mul_le_mul_of_nonneg_right h3 hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
  rw [← hk]
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_423128.main := by
  intro E _ p hp hsum ε hε0 hε1
  change Filter.Tendsto _ _ (nhds (OMA.HH p))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hη : 0 < δ / 2 := by positivity
  have h1ε : 0 < (1 - ε) / 2 := by linarith
  have hV := OMA.VV_nonneg p hp
  obtain ⟨N1, hN1⟩ := exists_nat_ge (OMA.VV p / ((δ / 2) ^ 2 * ε))
  obtain ⟨N2, hN2⟩ := exists_nat_ge (OMA.VV p / ((δ / 2) ^ 2 * ((1 - ε) / 2)))
  obtain ⟨N3, hN3⟩ := exists_nat_gt (-Real.log ((1 - ε) / 2) / (δ / 2))
  refine ⟨max (max N1 N2) (max N3 1), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn0⟩ := hn
  have hn0' : 0 < n := hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0'
  have hV1 : OMA.VV p / (n * (δ / 2) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h : OMA.VV p / ((δ / 2) ^ 2 * ε) ≤ n := le_trans hN1 (by exact_mod_cast hn1)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hV2 : OMA.VV p / (n * (δ / 2) ^ 2) ≤ (1 - ε) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : OMA.VV p / ((δ / 2) ^ 2 * ((1 - ε) / 2)) ≤ n := le_trans hN2 (by exact_mod_cast hn2)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hup := OMA.upper p hp hsum ε (δ / 2) hη n hn0' hV1
  have hlo := OMA.lower p hp hsum ε (δ / 2) hε0 hη n hn0' hV2
  have hkpos : (0 : ℝ) < coverSize p ε n := lt_of_lt_of_le (by positivity) hlo
  have hlogup : Real.log (coverSize p ε n) ≤ n * (OMA.HH p + δ / 2) := by
    rw [← Real.log_exp (n * (OMA.HH p + δ / 2))]
    exact Real.log_le_log hkpos hup
  have hloglo : Real.log ((1 - ε) / 2) + n * (OMA.HH p - δ / 2)
      ≤ Real.log (coverSize p ε n) := by
    have := Real.log_le_log (by positivity) hlo
    rwa [Real.log_mul h1ε.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hc : -Real.log ((1 - ε) / 2) < n * (δ / 2) := by
    have h : -Real.log ((1 - ε) / 2) / (δ / 2) < n := lt_of_lt_of_le hN3 (by exact_mod_cast hn3)
    rwa [div_lt_iff₀ hη] at h
  have e : Real.log (coverSize p ε n) / n - OMA.HH p
      = (Real.log (coverSize p ε n) - n * OMA.HH p) / n := by
    field_simp
  rw [Real.dist_eq, abs_lt, e, lt_div_iff₀ hnR, div_lt_iff₀ hnR]
  constructor <;> nlinarith
