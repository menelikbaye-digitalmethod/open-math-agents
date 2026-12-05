import OMAStatements.S_mo_146164

open Matrix Filter MeasureTheory MvPolynomial ProbabilityTheory
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

namespace OMA.S_mo_146164

noncomputable def d {n : ℕ} (x : Fin n → ℂ) (lam c : ℝ) (i : Fin n) : ℂ :=
  (Complex.normSq (x i) / (lam + c * Complex.normSq (x i)) : ℝ)

private theorem observed_unit {n : ℕ} (R : Mat n) (x : Fin n → ℂ) (lam : ℝ) (hR : R.PosSemidef)
    (hl : 0 < lam) : IsUnit (observed R x lam).det := by
  have hs : (scalar (n := n) lam).PosDef := .diagonal fun _ => by exact_mod_cast hl
  exact (isUnit_iff_isUnit_det _).mp <| by
    rw [observed, add_comm]
    exact (hs.add_posSemidef (hR.mul_mul_conjTranspose_same (diagonal x))).isUnit

private theorem weighted_fix {n : ℕ} (R : Mat n) (x : Fin n → ℂ) (lam c : ℝ) (hR : R.PosSemidef)
    (hl : 0 < lam) (hc : 0 ≤ c) :
    Q R x lam = diagonal (d x lam c) + diagonal (d x lam c) * shift R c * Q R x lam := by
  let X := diagonal x
  let L : Mat n := diagonal (fun i => (((lam + c * Complex.normSq (x i))⁻¹ : ℝ) : ℂ))
  let P : Mat n := diagonal (fun i => ((lam + c * Complex.normSq (x i) : ℝ) : ℂ))
  let A := observed R x lam
  let H := X * shift R c * Xᴴ
  have hLP : L * P = 1 := by
    dsimp only [L,P]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have h : 0 < lam + c * Complex.normSq (x i) :=
      add_pos_of_pos_of_nonneg hl (mul_nonneg hc (Complex.normSq_nonneg _))
    exact_mod_cast inv_mul_cancel₀ (ne_of_gt h)
  have hP : P = A + H := by
    dsimp only [A,H,observed,shift,X,P]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel_nf
    simp only [scalar, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    funext i
    simp [Complex.ofReal_add, Complex.ofReal_mul, ← Complex.mul_conj]; ring
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (observed_unit R x lam hR hl)
  have hI : A⁻¹ = L + L*H*A⁻¹ := by
    calc
      A⁻¹ = (L*P)*A⁻¹ := by rw [hLP,one_mul]
      _ = L + L*H*A⁻¹ := by rw [hP,mul_add,add_mul,mul_assoc,hA,mul_one]
  have hD : Xᴴ * L * X = diagonal (d x lam c) := by
    simp only [X,L,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [d, ← Complex.mul_conj, div_eq_mul_inv]; ring
  change Xᴴ * A⁻¹ * X = _ + _ * _ * (Xᴴ * A⁻¹ * X)
  conv_lhs => rw [hI]
  rw [mul_add,add_mul,hD]
  congr 1
  dsimp [H]
  rw [← hD]
  noncomm_ring

private theorem expand {n : ℕ} (R : Mat n) (x : Fin n → ℂ) (lam c : ℝ) (hR : R.PosSemidef)
    (hl : 0 < lam) (hc : 0 ≤ c) (m : ℕ) :
    let D := diagonal (d x lam c)
    let T := D * shift R c
    Q R x lam = (∑ k ∈ Finset.range m, T^k * D) + T^m * Q R x lam := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ,pow_succ,add_assoc,mul_assoc, ← mul_add, ← weighted_fix R x lam c hR hl hc]

private theorem shrink_cont (lam c : ℝ) (hl : 0 < lam) (hc : 0 ≤ c) : Continuous (shrink lam c) := by
  have h (z : ℂ) : 0 < lam + c * Complex.normSq z :=
    add_pos_of_pos_of_nonneg hl (mul_nonneg hc (Complex.normSq_nonneg _))
  exact Complex.continuous_ofReal.comp <| Complex.continuous_normSq.div
    (continuous_const.add (continuous_const.mul Complex.continuous_normSq)) (fun z => (h z).ne')

private theorem shrink_lt (lam c : ℝ) (z : ℂ) (hl : 0 < lam) (hc : 0 < c) :
    ‖shrink lam c z‖ < 1/c := by
  have h : 0 < lam + c * Complex.normSq z :=
    add_pos_of_pos_of_nonneg hl (mul_nonneg hc.le (Complex.normSq_nonneg _))
  rw [shrink,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Complex.normSq_nonneg _) h.le)]
  rw [div_lt_div_iff₀ h hc]
  linarith [mul_comm c (Complex.normSq z)]

private theorem eval_paths {n : ℕ} (C : Mat n) (z : Fin n → ℂ) (k : ℕ) (i j : Fin n) :
    MvPolynomial.eval z (paths C k i j) = ((Matrix.diagonal z * C)^k * Matrix.diagonal z) i j := by
  let D := Matrix.diagonal (fun i : Fin n => (MvPolynomial.X i : Pol n))
  let E := (MvPolynomial.eval z).mapMatrix (m := Fin n)
  have hD : E D = diagonal z := by
    ext a b
    by_cases h : a = b <;> simp [E,D,Matrix.diagonal,h]
  have hC : E (C.map MvPolynomial.C) = C := by ext a b; simp [E]
  change (E ((D * C.map MvPolynomial.C)^k * D)) i j = _
  rw [map_mul,map_pow,map_mul,hD,hC]

private theorem power_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (lam c : ℝ)
    (hl : 0 < lam) (hc : 0 < c) (k : ℕ) : Integrable (fun z => shrink lam c z ^ k) μ := by
  apply Integrable.of_bound ((shrink_cont lam c hl hc.le).pow k).aestronglyMeasurable ((1/c)^k)
  exact .of_forall fun z => by change ‖shrink lam c z ^ k‖ ≤ _; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (shrink_lt lam c z hl hc).le _

private theorem eval_integrable {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ] (lam c : ℝ)
    (hl : 0 < lam) (hc : 0 < c) (p : Pol n) :
    Integrable (fun x : Fin n → ℂ => MvPolynomial.eval (fun i => shrink lam c (x i)) p)
      (Measure.pi fun _ : Fin n => μ) := by
  simp only [MvPolynomial.eval_eq']
  apply integrable_finsetSum
  intro m _
  exact (Integrable.fintype_prod (fun i => power_integrable μ lam c hl hc (m i))).const_mul _

private theorem integral_poly {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ] (lam c : ℝ)
    (hl : 0 < lam) (hc : 0 < c) (p : Pol n) :
    (∫ x : Fin n → ℂ, MvPolynomial.eval (fun i => shrink lam c (x i)) p
      ∂(Measure.pi fun _ : Fin n => μ)) = average μ lam c p := by
  simp only [MvPolynomial.eval_eq',average]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (fun i z => shrink lam c z ^ m i)
  · intro m _
    exact (Integrable.fintype_prod (fun i => power_integrable μ lam c hl hc (m i))).const_mul _

private theorem energy_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

private theorem diag_bound {n : ℕ} (lam c : ℝ) (x : Fin n → ℂ) (hl : 0 < lam) (hc : 0 < c) :
    ‖diagonal (fun i => shrink lam c (x i))‖ ≤ energy x / (lam + c * energy x) := by
  rw [Matrix.l2_opNorm_diagonal]
  have hs := energy_nonneg x
  have hden : 0 < lam + c * energy x := by positivity
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hs hden.le)).2
  intro i
  have hi := Complex.normSq_nonneg (x i)
  have hx : Complex.normSq (x i) ≤ energy x :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
  have hiD : 0 < lam + c * Complex.normSq (x i) := by positivity
  rw [shrink, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hi hiD.le),
      div_le_div_iff₀ hiD hden]
  nlinarith [mul_le_mul_of_nonneg_left hx hl.le]

private theorem resolvent_bound {n : ℕ} (D C Q : Mat n) (s lam c : ℝ)
    (hs : 0 ≤ s) (hl : 0 < lam) (hc : 0 < c) (hC : ‖C‖ ≤ c)
    (hD : ‖D‖ ≤ s / (lam+c*s)) (hQ : Q = D + D*C*Q) :
    ‖D*C‖ < 1 ∧ ‖Q‖ ≤ s / lam := by
  have hp : 0 < lam + c*s := by positivity
  let q := s / (lam + c*s) * c
  have hq : q < 1 := by dsimp [q]; rw [div_mul_eq_mul_div,div_lt_one hp]; linarith [mul_comm c s]
  have hDC : ‖D*C‖ ≤ q := (norm_mul_le _ _).trans
    (mul_le_mul hD hC (norm_nonneg _) (by positivity))
  refine ⟨lt_of_le_of_lt hDC hq, ?_⟩
  have hx : ‖Q‖ ≤ s/(lam+c*s) + q*‖Q‖ := calc
    ‖Q‖ = ‖D+D*C*Q‖ := congrArg norm hQ
    _ ≤ ‖D‖ + ‖D*C*Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hD <| (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hDC (norm_nonneg _))
  dsimp [q] at hx
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at hx
  rw [le_div_iff₀ hp] at hx
  rw [le_div_iff₀ hl]
  nlinarith

private theorem partial_norm {G : Type*} [NormedRing G] [NormOneClass G] (S T Q : G)
    (hT : ‖T‖ ≤ 1) (m : ℕ) (h : Q = S + T^m*Q) : ‖S‖ ≤ 2 * ‖Q‖ := by
  have he : S = Q-T^m*Q := eq_sub_of_add_eq h.symm
  have hp : ‖T^m‖ ≤ 1 := (norm_pow_le T m).trans (pow_le_one₀ (norm_nonneg T) hT)
  calc
    ‖S‖ = ‖Q-T^m*Q‖ := congrArg norm he
    _ ≤ ‖Q‖ + ‖T^m*Q‖ := norm_sub_le _ _
    _ ≤ ‖Q‖ + 1 * ‖Q‖ := add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg Q)))
    _ = _ := by ring

private theorem shift_norm {n : ℕ} [NeZero n] (R : Mat n) (c : ℝ) (hR : R.PosSemidef)
    (hc : 0 ≤ c) (hr : ‖R‖ ≤ c) : ‖diagonal (fun _ : Fin n => (c : ℂ)) - R‖ ≤ c := by
  change ‖algebraMap ℝ (Mat n) c - R‖ ≤ c
  have hRa : R ≤ algebraMap ℝ (Mat n) c :=
    (CStarAlgebra.norm_le_iff_le_algebraMap R hc hR.nonneg).mp hr
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hc (sub_nonneg.mpr hRa)).2
    (sub_le_self _ hR.nonneg)

private theorem quadratic_eq {n : ℕ} (r : Fin n → ℂ) (A : Mat n) :
    quadratic r A = ∑ i, ∑ j, (star (r i)*r j) * A i j := by
  rfl

private theorem eval_approximation {n : ℕ} (R : Mat n) (r : Fin n → ℂ) (z : Fin n → ℂ) (c : ℝ) (m : ℕ) :
    MvPolynomial.eval z (approximation R r c m)
      = quadratic r (∑ k ∈ Finset.range m, (diagonal z * shift R c)^k * diagonal z) := by
  simp [approximation, map_sum,eval_paths,quadratic_eq]

instance : IsGaussian pilotLaw := by unfold pilotLaw; infer_instance

private theorem energy_integrable {n : ℕ} (μ : Measure ℂ) [IsGaussian μ] :
    Integrable (@energy n) (Measure.pi fun _ : Fin n => μ) := by
  have hs : Integrable (fun z : ℂ => Complex.normSq z) μ := by
    have hm := IsGaussian.memLp_two_id (μ := μ)
    simpa [Function.id_def,Complex.sq_norm] using hm.norm.integrable_sq
  apply integrable_finsetSum
  intro i _
  exact integrable_comp_eval hs

private theorem solve {n : ℕ} [NeZero n] (R : Mat n) (r : Fin n → ℂ) (lam c : ℝ)
    (hR : R.PosSemidef) (hl : 0 < lam) (hc : 0 < c) (hRc : ‖R‖ ≤ c) :
    Tendsto (fun m => average pilotLaw lam c (approximation R r c m)) atTop
      (𝓝 (∫ x : Fin n → ℂ, quadratic r (Q R x lam) ∂(Measure.pi fun _ : Fin n => pilotLaw))) := by
  let μ := Measure.pi fun _ : Fin n => pilotLaw
  let F (m : ℕ) (x : Fin n → ℂ) := MvPolynomial.eval (fun i => shrink lam c (x i)) (approximation R r c m)
  let C := shift R c
  let D (x : Fin n → ℂ) := diagonal (d x lam c)
  let T (x : Fin n → ℂ) := D x * C
  let P (m : ℕ) (x : Fin n → ℂ) := ∑ k ∈ Finset.range m, (T x)^k * (D x)
  have hexp (x) (m) : Q R x lam = P m x + (T x)^m*Q R x lam := expand R x lam c hR hl hc.le m
  have hnorm (x) : ‖T x‖ < 1 ∧ ‖Q R x lam‖ ≤ energy x / lam :=
    resolvent_bound (D x) C _ (energy x) lam c (energy_nonneg x) hl hc
      (shift_norm R c hR hc.le hRc) (diag_bound lam c x hl hc) (weighted_fix R x lam c hR hl hc.le)
  have hF (m x) : F m x = quadratic r (P m x) :=
    eval_approximation R r _ c m
  have hmean (m) : average pilotLaw lam c (approximation R r c m) = ∫ x, F m x ∂μ :=
    (integral_poly pilotLaw lam c hl hc _).symm
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun x => (‖quadratic r‖*2/lam) * energy x)
  · intro m
    exact (eval_integrable pilotLaw lam c hl hc _).aestronglyMeasurable
  · exact (energy_integrable pilotLaw).const_mul _
  · intro m
    apply Filter.Eventually.of_forall
    intro x
    rw [hF]
    calc
      ‖quadratic r (P m x)‖ ≤ ‖quadratic r‖ * ‖P m x‖ := (quadratic r).le_opNorm _
      _ ≤ ‖quadratic r‖ * (2*‖Q R x lam‖) := mul_le_mul_of_nonneg_left
        (partial_norm _ _ _ (hnorm x).1.le m (hexp x m)) (norm_nonneg _)
      _ ≤ ‖quadratic r‖ * (2*(energy x /lam)) :=
        mul_le_mul_of_nonneg_left (by linarith [(hnorm x).2]) (norm_nonneg _)
      _ = _ := by ring
  · apply Filter.Eventually.of_forall
    intro x
    simp_rw [hF]
    apply (quadratic r).continuous.continuousAt.tendsto.comp
    have hlim : Tendsto (fun m : ℕ => (T x)^m*Q R x lam) atTop (𝓝 (0*Q R x lam)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hnorm x).1).mul_const _
    rw [zero_mul] at hlim
    have hh (m) : P m x = Q R x lam - (T x)^m*Q R x lam := eq_sub_of_add_eq (hexp x m).symm
    simp_rw [hh]
    simpa using (tendsto_const_nhds (x := Q R x lam)).sub hlim

noncomputable def gain {n : ℕ} (R : Mat n) (r : Fin n → ℂ) (lam : ℝ) (x : Fin n → ℂ) : ℂ :=
  quadratic r (Q R x lam)

noncomputable def sampled {n : ℕ} (R : Mat n) (r : Fin n → ℂ) (lam c : ℝ) (m : ℕ) (x : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval (fun i => shrink lam c (x i)) (approximation R r c m)

private theorem sample_diff {n : ℕ} (R : Mat n) (r : Fin n → ℂ) (lam c : ℝ) (m : ℕ) (x : Fin n → ℂ)
    (hR : R.PosSemidef) (hl : 0 < lam) (hc : 0 ≤ c) :
    gain R r lam x - sampled R r lam c m x =
    quadratic r ((diagonal (d x lam c) * shift R c)^m * Q R x lam) := by
  rw [gain,sampled,eval_approximation]
  rw [← map_sub]
  congr 1
  apply sub_eq_of_eq_add
  rw [add_comm]
  exact expand R x lam c hR hl hc m

private theorem gain_integrable {n : ℕ} [NeZero n] (R : Mat n) (r : Fin n → ℂ) (lam c : ℝ)
    (hR : R.PosSemidef) (hl : 0 < lam) (hc : 0 < c) (hRc : ‖R‖ ≤ c) :
    Integrable (gain R r lam) (Measure.pi fun _ : Fin n => pilotLaw) := by
  let T (x : Fin n → ℂ) := diagonal (d x lam c) * shift R c
  have hnorm (x) : ‖T x‖ < 1 ∧ ‖Q R x lam‖ ≤ energy x / lam :=
    resolvent_bound _ _ _ _ _ _ (energy_nonneg x) hl hc
      (shift_norm R c hR hc.le hRc) (diag_bound lam c x hl hc) (weighted_fix R x lam c hR hl hc.le)
  have hlim (x) : Tendsto (fun m => sampled R r lam c m x) atTop (𝓝 (gain R r lam x)) := by
    have hzero : Tendsto (fun m : ℕ => (T x)^m * Q R x lam) atTop (𝓝 (0:Mat n)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hnorm x).1).mul_const (Q R x lam)
    have hlin := (quadratic r).continuous.continuousAt.tendsto.comp hzero
    change Tendsto (fun m : ℕ => quadratic r ((T x)^m * Q R x lam)) atTop (𝓝 (quadratic r 0)) at hlin
    have hsub : Tendsto (fun m => gain R r lam x - sampled R r lam c m x) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, map_zero, sample_diff R r lam c _ x hR hl hc.le] using hlin
    simpa using (tendsto_const_nhds (x := gain R r lam x)).sub hsub
  have hmeas : AEStronglyMeasurable (gain R r lam) (Measure.pi fun _ : Fin n => pilotLaw) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (eval_integrable pilotLaw lam c hl hc
      (approximation R r c m)).aestronglyMeasurable) (.of_forall hlim)
  apply ((energy_integrable pilotLaw).const_mul (‖quadratic r‖/lam)).mono' hmeas
  apply Filter.Eventually.of_forall
  intro x
  calc
    ‖gain R r lam x‖ ≤ ‖quadratic r‖ * ‖Q R x lam‖ := (quadratic r).le_opNorm _
    _ ≤ ‖quadratic r‖ * (energy x / lam) := mul_le_mul_of_nonneg_left (hnorm x).2 (norm_nonneg _)
    _ = _ := by ring

private theorem fractional_power (s c lam : ℝ) (m : ℕ) (hs : 0 ≤ s) (hc : 0 < c) (hl : 0 < lam) :
    ((s / (lam + c*s))*c)^(m+1) ≤ c*s/((m+1:ℕ)*lam) := by
  by_cases hsz : s = 0
  · simp [hsz]
  have hcs : 0 < c*s := mul_pos hc (lt_of_le_of_ne hs (Ne.symm hsz))
  have ha : 0 < 1+lam/(c*s) := by positivity
  have hm : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hb := one_add_mul_le_pow (a := lam/(c*s)) (by linarith [div_nonneg hl.le hcs.le] : -(2:ℝ) ≤ lam/(c*s)) (m+1)
  have he : (s/(lam+c*s))*c = (1+lam/(c*s))⁻¹ := by field_simp; ring
  rw [he,inv_pow,inv_le_comm₀ (by positivity) (by positivity)]
  rw [inv_div]
  have hsmall : ((m+1:ℕ):ℝ)*lam/(c*s) ≤ 1+((m+1:ℕ):ℝ)*(lam/(c*s)) := by
    rw [mul_div_assoc]; linarith
  exact hsmall.trans hb

private theorem energy_sq_integrable {n : ℕ} (μ : Measure ℂ) [IsGaussian μ] :
    Integrable (fun x : Fin n → ℂ => energy x ^ 2) (Measure.pi fun _ : Fin n => μ) := by
  have h4 : MemLp (id : ℂ → ℂ) (4:ℕ) μ := IsGaussian.memLp_id _ _ (by norm_num)
  have hsi : MemLp (fun z : ℂ => Complex.normSq z) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [Function.id_def, ← Complex.sq_norm, ← pow_mul] using h4.integrable_norm_pow (by norm_num)
  apply MemLp.integrable_sq
  apply memLp_finsetSum
  intro i _
  exact hsi.comp_measurePreserving (measurePreserving_eval _ i)

private theorem error_bound {n : ℕ} [NeZero n] (R : Mat n) (r : Fin n → ℂ) (lam c : ℝ)
    (hR : R.PosSemidef) (hl : 0 < lam) (hc : 0 < c) (hRc : ‖R‖ ≤ c) (m : ℕ) :
    ‖(∫ x, gain R r lam x ∂(Measure.pi fun _ : Fin n => pilotLaw)) -
      average pilotLaw lam c (approximation R r c (m+1))‖ ≤
      (‖quadratic r‖ * c/(((m+1:ℕ):ℝ)*lam^2)) *
      ∫ x : Fin n → ℂ, energy x ^ 2 ∂(Measure.pi fun _ : Fin n => pilotLaw) := by
  let μ := Measure.pi fun _ : Fin n => pilotLaw
  let K := ‖quadratic r‖ * c / (((m+1:ℕ):ℝ)*lam^2)
  have hmean := integral_poly pilotLaw lam c hl hc (approximation R r c (m+1))
  have hint := eval_integrable pilotLaw lam c hl hc (approximation R r c (m+1))
  rw [← hmean,← integral_sub (gain_integrable R r lam c hR hl hc hRc) hint,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((gain_integrable R r lam c hR hl hc hRc).sub hint).norm ((energy_sq_integrable pilotLaw).const_mul K)
  intro x
  change ‖gain R r lam x - sampled R r lam c (m+1) x‖ ≤ K*energy x^2
  rw [sample_diff R r lam c _ x hR hl hc.le]
  let D := diagonal (d x lam c)
  let C := shift R c
  let s := energy x
  have hs := energy_nonneg x
  have hD := diag_bound lam c x hl hc
  have hC := shift_norm R c hR hc.le hRc
  have hDC : ‖D*C‖ ≤ (s/(lam+c*s))*c :=
    (norm_mul_le _ _).trans (mul_le_mul hD hC (norm_nonneg _) (by dsimp [s]; positivity))
  have hp : ‖(D*C)^(m+1)‖ ≤ c*s/(((m+1:ℕ):ℝ)*lam) :=
    (norm_pow_le _ _).trans <| (pow_le_pow_left₀ (norm_nonneg _) hDC _).trans (fractional_power s c lam m hs hc hl)
  have hQ := (resolvent_bound D C _ s lam c hs hl hc hC hD (weighted_fix R x lam c hR hl hc.le)).2
  calc
    _ ≤ ‖quadratic r‖ * ‖(D*C)^(m+1)*Q R x lam‖ := (quadratic r).le_opNorm _
    _ ≤ ‖quadratic r‖ * (c*s/(((m+1:ℕ):ℝ)*lam) * (s/lam)) := mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul hp hQ (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = _ := by dsimp [K,s]; ring

private theorem quadratic_eq_dot {n : ℕ} (r : Fin n → ℂ) (A : Mat n) :
    quadratic r A = star r ⬝ᵥ (A *ᵥ r) := by
  simp only [quadratic_eq, dotProduct, mulVec,Pi.star_apply,Finset.mul_sum]
  congr 1; funext i; congr 1; funext j; ring

private theorem expectedRisk_eq {n : ℕ} [NeZero n] (A : Mat (n+1)) (lam c : ℝ)
    (hA : A.PosSemidef) (hl : 0 < lam) (hc : 0 < c) (hB : ‖corner A‖ ≤ c) :
    expectedRisk A lam = 1 - ∫ x, gain (corner A) (lagVector A) lam x
      ∂(Measure.pi fun _ : Fin n => pilotLaw) := by
  have hcorner : (corner A).PosSemidef := hA.submatrix Fin.castSucc
  unfold expectedRisk
  simp only [← quadratic_eq_dot]
  change (∫ x, (1 : ℂ) - gain (corner A) (lagVector A) lam x ∂(Measure.pi fun _ : Fin n => pilotLaw)) = _
  rw [integral_sub (integrable_const _) (gain_integrable _ _ lam c hcorner hl hc hB)]
  simp

theorem final_result {n : ℕ} [NeZero n] (A : Mat (n+1)) (lam c : ℝ)
    (hA : A.PosSemidef) (hl : 0 < lam) (hc : 0 < c) (hB : ‖corner A‖ ≤ c) :
    Tendsto (riskApprox A lam c) atTop (𝓝 (expectedRisk A lam)) ∧
    ∀ m : ℕ, ‖riskApprox A lam c (m+1)-expectedRisk A lam‖ ≤
      (‖quadratic (lagVector A)‖ * c / (((m+1:ℕ):ℝ)*lam^2)) *
      ∫ x : Fin n → ℂ, energy x ^ 2 ∂(Measure.pi fun _ : Fin n => pilotLaw) := by
  have hcorner : (corner A).PosSemidef := hA.submatrix Fin.castSucc
  rw [expectedRisk_eq A lam c hA hl hc hB]
  constructor
  · exact tendsto_const_nhds.sub (solve _ _ lam c hcorner hl hc hB)
  · intro m
    dsimp only [riskApprox]
    rw [sub_sub_sub_cancel_left]
    exact error_bound _ _ lam c hcorner hl hc hB m

end OMA.S_mo_146164

open OMA.S_mo_146164 in
theorem OMA.solution : type_of% @OMA.S_mo_146164.main := @final_result
