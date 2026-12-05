import OMAStatements.S_mo_423852

open Filter MeasureTheory Set Topology

namespace OMA.S_mo_423852_proof

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) := by
  have hpos : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [neg_mul, one_mul, Real.rpow_natCast]
  have hneg : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) (Iic 0) := by
    have h1 : IntegrableOn (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2)) (Ici 0) := by
      have h2 : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) (Ici 0) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact hpos
      have h3 : (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2)) =
          fun x : ℝ => (-1 : ℝ) ^ k * (x ^ k * Real.exp (-x ^ 2)) := by
        ext x
        rw [neg_sq, neg_eq_neg_one_mul, mul_pow]
        ring
      rw [h3]
      exact h2.const_mul ((-1 : ℝ) ^ k)
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iic (0 : ℝ))
      (f := fun x : ℝ => x ^ k * Real.exp (-x ^ 2))
    rw [show (fun x : ℝ => -x) ⁻¹' Iic (0 : ℝ) = Ici 0 by ext x; simp] at hcomp
    exact hcomp.mp h1
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => x ^ k * Real.exp (-x)) ?_
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  nlinarith

private lemma tendsto_pow_mul_exp_neg_sq_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2)) atBot (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_sq_atTop k).comp tendsto_neg_atBot_atTop
  have h2 : (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) =
      fun x : ℝ => (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (-(-x) ^ 2)) := by
    ext x
    rw [neg_sq, ← mul_assoc, ← mul_pow]
    simp
  rw [h2]
  simpa using h1.const_mul ((-1 : ℝ) ^ k)

private lemma integral_odd_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-(-x) ^ 2) =
      ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-x ^ 2) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-x ^ 2))
  have heq : (fun x : ℝ => (-x) ^ (2 * k + 1) * Real.exp (-(-x) ^ 2)) =
      fun x : ℝ => -(x ^ (2 * k + 1) * Real.exp (-x ^ 2)) := by
    ext x
    rw [neg_sq, Odd.neg_pow ⟨k, rfl⟩]
    ring
  rw [heq, integral_neg] at hneg
  linarith

private lemma integral_even_pow_mul_exp_neg_sq (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2) =
      Real.sqrt Real.pi * (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ j := by
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, mul_one, div_one]
    simpa only [neg_mul, one_mul, div_one] using integral_gaussian (1 : ℝ)
  | succ j ih =>
    let F : ℝ → ℝ := fun x => -(1 / 2 : ℝ) * x ^ (2 * j + 1) * Real.exp (-x ^ 2)
    let F' : ℝ → ℝ := fun x =>
      x ^ (2 * (j + 1)) * Real.exp (-x ^ 2) -
        ((2 * (j : ℝ) + 1) / 2) * (x ^ (2 * j) * Real.exp (-x ^ 2))
    have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (2 * j + 1))
          (-(1 / 2 : ℝ) * ((2 * j + 1 : ℕ) * x ^ (2 * j))) x := by
        simpa using (hasDerivAt_pow (2 * j + 1) x).const_mul (-(1 / 2 : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2))
          (Real.exp (-x ^ 2) * (-2 * x)) x := by
        have hsq0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
          have := hsq0.neg
          simpa [Pi.neg_def, neg_mul] using this
        exact hsq.exp
      have hmul : HasDerivAt F
          (-(1 / 2 : ℝ) * ((2 * j + 1 : ℕ) * x ^ (2 * j)) * Real.exp (-x ^ 2) +
            -(1 / 2 : ℝ) * x ^ (2 * j + 1) * (Real.exp (-x ^ 2) * (-2 * x))) x :=
        h1.mul h2
      refine hmul.congr_deriv ?_
      dsimp only [F']
      have hpow : x ^ (2 * (j + 1)) = x ^ (2 * j + 1) * x := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]
      rw [hpow]
      push_cast
      ring
    have hintF' : Integrable F' :=
      (integrable_pow_mul_exp_neg_sq (2 * (j + 1))).sub
        ((integrable_pow_mul_exp_neg_sq (2 * j)).const_mul ((2 * (j : ℝ) + 1) / 2))
    have htop : Tendsto F atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atTop (2 * j + 1)).const_mul (-(1 / 2 : ℝ))
      simpa only [F, mul_zero, mul_assoc] using h
    have hbot : Tendsto F atBot (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atBot (2 * j + 1)).const_mul (-(1 / 2 : ℝ))
      simpa only [F, mul_zero, mul_assoc] using h
    have hzero : ∫ x : ℝ, F' x = 0 := by
      simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hderiv hintF' hbot htop
    have hsplit : ∫ x : ℝ, F' x =
        (∫ x : ℝ, x ^ (2 * (j + 1)) * Real.exp (-x ^ 2)) -
          ((2 * (j : ℝ) + 1) / 2) * ∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2) := by
      dsimp only [F']
      rw [integral_sub (integrable_pow_mul_exp_neg_sq (2 * (j + 1)))
          ((integrable_pow_mul_exp_neg_sq (2 * j)).const_mul _), integral_const_mul]
    have hstep : ∫ x : ℝ, x ^ (2 * (j + 1)) * Real.exp (-x ^ 2) =
        ((2 * (j : ℝ) + 1) / 2) * ∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2) := by
      linarith
    rw [hstep, ih, Finset.prod_range_succ, pow_succ]
    ring

private lemma integrable_pow_mul_exp_shifted (m : ℕ) (c : ℝ) :
    Integrable (fun u : ℝ => u ^ m * Real.exp (-u ^ 2 + c * u)) := by
  have hshift : (fun v : ℝ => (v + c / 2) ^ m * Real.exp (-(v + c / 2) ^ 2 + c * (v + c / 2))) =
      fun v : ℝ => Real.exp (c ^ 2 / 4) *
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * (c / 2) ^ (m - r)) * (v ^ r * Real.exp (-v ^ 2)) := by
    ext v
    have hexp : -(v + c / 2) ^ 2 + c * (v + c / 2) = c ^ 2 / 4 + (-v ^ 2) := by ring
    rw [hexp, Real.exp_add, add_pow, Finset.sum_mul, Finset.mul_sum]
    congr 1
    ext r
    ring
  have hint_shift : Integrable (fun v : ℝ =>
      (v + c / 2) ^ m * Real.exp (-(v + c / 2) ^ 2 + c * (v + c / 2))) := by
    rw [hshift]
    refine Integrable.const_mul ?_ (Real.exp (c ^ 2 / 4))
    refine integrable_finsetSum _ fun r _ => ?_
    exact (integrable_pow_mul_exp_neg_sq r).const_mul _
  exact ((measurePreserving_add_right (volume : Measure ℝ) (c / 2)).integrable_comp_emb
    (Homeomorph.addRight (c / 2)).measurableEmbedding
    (g := fun u : ℝ => u ^ m * Real.exp (-u ^ 2 + c * u))).mp hint_shift

private lemma integral_even_pow_mul_exp_shifted (m : ℕ) (c : ℝ) :
    ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2 + c * u) =
      OMA.S_mo_423852.gaussianMomentEven m c := by
  rw [← integral_add_right_eq_self
    (fun u : ℝ => u ^ (2 * m) * Real.exp (-u ^ 2 + c * u)) (c / 2)]
  have hshift : (fun v : ℝ =>
      (v + c / 2) ^ (2 * m) * Real.exp (-(v + c / 2) ^ 2 + c * (v + c / 2))) =
      fun v : ℝ => Real.exp (c ^ 2 / 4) *
        ∑ r ∈ Finset.range (2 * m + 1),
          ((2 * m).choose r : ℝ) * (c / 2) ^ (2 * m - r) * (v ^ r * Real.exp (-v ^ 2)) := by
    ext v
    have hexp : -(v + c / 2) ^ 2 + c * (v + c / 2) = c ^ 2 / 4 + (-v ^ 2) := by ring
    rw [hexp, Real.exp_add, add_pow, Finset.sum_mul, Finset.mul_sum]
    congr 1
    ext r
    ring
  rw [hshift, integral_const_mul, integral_finsetSum]
  swap
  · intro r _
    exact (integrable_pow_mul_exp_neg_sq r).const_mul _
  simp_rw [integral_const_mul]
  let g : ℕ → ℝ := fun r =>
    ((2 * m).choose r : ℝ) * (c / 2) ^ (2 * m - r) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2)
  change Real.exp (c ^ 2 / 4) * ∑ r ∈ Finset.range (2 * m + 1), g r = _
  have hsum_even : ∑ r ∈ Finset.range (2 * m + 1), g r =
      ∑ j ∈ Finset.range (m + 1), g (2 * j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) Even]
    have hodd : ∑ r ∈ (Finset.range (2 * m + 1)).filter (fun r => ¬ Even r), g r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hr.2
      simp only [g, integral_odd_pow_mul_exp_neg_sq k, mul_zero]
    rw [hodd, add_zero]
    refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul j⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨j, rfl⟩ := hr.2
      refine ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hsum_even]
  unfold OMA.S_mo_423852.gaussianMomentEven
  rw [mul_comm (Real.sqrt Real.pi) (Real.exp (c ^ 2 / 4)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [g]
  rw [integral_even_pow_mul_exp_neg_sq j]
  have hexp : 2 * m - 2 * j = 2 * (m - j) := by omega
  rw [hexp]
  ring

private lemma posDef_fin2_props {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    G 1 0 = G 0 1 ∧ 0 < G 0 0 ∧ 0 < G.det := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hG
  rcases hG with ⟨hH, hpos⟩
  have hsym : G 1 0 = G 0 1 := by
    have := congr_fun (congr_fun hH 0) 1
    simpa [Matrix.conjTranspose] using this
  have h00 : 0 < G 0 0 := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have := congr_fun h 0
      norm_num at this
    have hq := hpos hv
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  have hdet : 0 < G.det := by
    have hv : (![-G 0 1, G 0 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have := congr_fun h 1
      simp at this
      linarith
    have hq := hpos hv
    have hq' : 0 < G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) := by
      have : dotProduct (star (![-G 0 1, G 0 0] : Fin 2 → ℝ)) (G.mulVec ![-G 0 1, G 0 0]) =
          G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
        ring
      linarith
    have hdet_eq : G.det = G 0 0 * G 1 1 - G 0 1 * G 0 1 := by
      rw [Matrix.det_fin_two, hsym]
    rw [hdet_eq]
    nlinarith
  exact ⟨hsym, h00, hdet⟩

private lemma exists_orthog_diag_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      Q.transpose * Q = 1 ∧ Q.transpose * A * Q = Matrix.diagonal lam := by
  have hsym : A 1 0 = A 0 1 := by
    have := congr_fun (congr_fun hA 0) 1
    simpa [Matrix.transpose] using this
  let p : ℝ := A 0 0
  let q : ℝ := A 0 1
  let r : ℝ := A 1 1
  by_cases hq : q = 0
  · refine ⟨1, ![p, r], by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, q, r, hsym, hq]
  · let R : ℝ := Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)
    have hR2 : R ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hq])
    let u : ℝ := (p - r) / R
    have hu_sq : u ^ 2 + (2 * q / R) ^ 2 = 1 := by
      dsimp only [u]
      field_simp [hR_pos.ne']
      linarith [hR2]
    have hu_le : |u| ≤ 1 := by
      have hsq : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * q / R)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hu1 : 0 ≤ (1 + u) / 2 := by linarith [(abs_le.mp hu_le).1]
    have hu2 : 0 ≤ (1 - u) / 2 := by linarith [(abs_le.mp hu_le).2]
    let sgn : ℝ := if 0 ≤ q then 1 else -1
    have hsgn2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_abs : sgn * |q| = q := by
      dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h
        rw [abs_of_neg h]
        ring
    let c : ℝ := Real.sqrt ((1 + u) / 2)
    let s : ℝ := sgn * Real.sqrt ((1 - u) / 2)
    have hc2 : c ^ 2 = (1 + u) / 2 := Real.sq_sqrt hu1
    have hs2 : s ^ 2 = (1 - u) / 2 := by
      dsimp only [s]
      rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt hu2]
    have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith
    have hcs_sub : c ^ 2 - s ^ 2 = u := by linarith
    have h2cs : 2 * c * s = 2 * q / R := by
      have hprod : Real.sqrt ((1 + u) / 2) * Real.sqrt ((1 - u) / 2) = |q| / R := by
        rw [← Real.sqrt_mul hu1]
        have hinner : (1 + u) / 2 * ((1 - u) / 2) = (|q| / R) ^ 2 := by
          have : 1 - u ^ 2 = (2 * q / R) ^ 2 := by linarith [hu_sq]
          calc (1 + u) / 2 * ((1 - u) / 2) = (1 - u ^ 2) / 4 := by ring
            _ = (2 * q / R) ^ 2 / 4 := by rw [this]
            _ = (q / R) ^ 2 := by ring
            _ = (|q| / R) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        rw [hinner, Real.sqrt_sq (by positivity)]
      dsimp only [c, s]
      calc 2 * Real.sqrt ((1 + u) / 2) * (sgn * Real.sqrt ((1 - u) / 2))
          = 2 * sgn * (Real.sqrt ((1 + u) / 2) * Real.sqrt ((1 - u) / 2)) := by ring
        _ = 2 * sgn * (|q| / R) := by rw [hprod]
        _ = 2 * (sgn * |q|) / R := by ring
        _ = 2 * q / R := by rw [hsgn_abs]
    have hoff : (r - p) * (c * s) + q * (c ^ 2 - s ^ 2) = 0 := by
      have hcs : c * s = q / R := by
        have h2 : 2 * (c * s) = 2 * (q / R) := by
          rw [← mul_assoc, h2cs]
          ring
        linarith
      rw [hcs, hcs_sub]
      dsimp only [u]
      ring
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![c, -s], ![s, c]]
    let l0 : ℝ := p * c ^ 2 + 2 * q * c * s + r * s ^ 2
    let l1 : ℝ := p * s ^ 2 - 2 * q * c * s + r * c ^ 2
    refine ⟨Q, ![l0, l1], ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Q] <;> linarith [hcs1]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Q, l0, l1, p, q, r, hsym] <;> linarith [hoff]

private lemma exists_simul_diag_fin2 {G F : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hF : F.IsSymm) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      P.transpose * G * P = 1 ∧ P.transpose * F * P = Matrix.diagonal lam := by
  obtain ⟨hsymG, h00, hdet⟩ := posDef_fin2_props hG
  let a : ℝ := G 0 0
  let b : ℝ := G 0 1
  let d : ℝ := G.det
  have ha_pos : 0 < a := h00
  have hd_pos : 0 < d := hdet
  have hdet_eq : a * G 1 1 - b ^ 2 = d := by
    dsimp only [a, b, d]
    rw [Matrix.det_fin_two, hsymG]
    ring
  let s00 : ℝ := 1 / Real.sqrt a
  let s01 : ℝ := -b / Real.sqrt (a * d)
  let s11 : ℝ := Real.sqrt (a / d)
  let S : Matrix (Fin 2) (Fin 2) ℝ := ![![s00, s01], ![0, s11]]
  have hS_G : S.transpose * G * S = 1 := by
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hsad : Real.sqrt (a * d) = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha_pos.le d
    have hsad' : Real.sqrt (a / d) = Real.sqrt a / Real.sqrt d := Real.sqrt_div ha_pos.le d
    have hsqa : Real.sqrt (G 0 0) ^ 2 = G 0 0 := Real.sq_sqrt ha_pos.le
    have hsqd : Real.sqrt G.det ^ 2 = G.det := Real.sq_sqrt hd_pos.le
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [S, s00, s01, s11, hsad, hsad', hsymG, a, b, d]
    · field_simp [hsa]
      rw [hsqa]
    · field_simp [hsa, hsd]
      rw [hsqa]
      ring
    · left
      field_simp [hsa, hsd]
      rw [hsqa]
      ring
    · field_simp [hsa, hsd]
      rw [hsqa, hsqd]
      dsimp only [a, b, d] at hdet_eq
      linear_combination G 0 0 * hdet_eq
  have hA_symm : (S.transpose * F * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hF.eq, Matrix.mul_assoc]
  obtain ⟨Q, lam, hQ_orth, hQ_diag⟩ := exists_orthog_diag_fin2 hA_symm
  refine ⟨S * Q, lam, ?_, ?_⟩
  · calc (S * Q).transpose * G * (S * Q)
        = Q.transpose * (S.transpose * G * S) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q.transpose * 1 * Q := by rw [hS_G]
      _ = 1 := by simpa only [Matrix.mul_one] using hQ_orth
  · calc (S * Q).transpose * F * (S * Q)
        = Q.transpose * (S.transpose * F * S) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal lam := hQ_diag

private lemma integral_comp_mulVec_fin2
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) (Φ : (Fin 2 → ℝ) → ℝ) :
    ∫ x : Fin 2 → ℝ, Φ x = |P.det| * ∫ u : Fin 2 → ℝ, Φ (P.mulVec u) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' P
  have hLdet : LinearMap.det L = P.det := LinearMap.det_toLin' P
  have hLne : LinearMap.det L ≠ 0 := hLdet ▸ hP
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    (L.equivOfDetNeZero hLne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_apply : ∀ u, e u = P.mulVec u := fun _ => rfl
  have hmap : Measure.map e (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |(P.det)⁻¹| • (volume : Measure (Fin 2 → ℝ)) := by
    have hfun : (e : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = (L : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := rfl
    rw [hfun]
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 2 → ℝ)) hLne
    simpa only [hLdet] using h
  have hint : ∫ u : Fin 2 → ℝ, Φ (P.mulVec u) = |(P.det)⁻¹| * ∫ x : Fin 2 → ℝ, Φ x := by
    calc ∫ u : Fin 2 → ℝ, Φ (P.mulVec u)
        = ∫ u : Fin 2 → ℝ, Φ (e u) := rfl
      _ = ∫ x : Fin 2 → ℝ, Φ x ∂(Measure.map e volume) := (integral_map_equiv e Φ).symm
      _ = ∫ x : Fin 2 → ℝ, Φ x ∂(ENNReal.ofReal |(P.det)⁻¹| • volume) := by rw [hmap]
      _ = |(P.det)⁻¹| * ∫ x : Fin 2 → ℝ, Φ x := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [hint, ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hP), one_mul]

private lemma gaussian_integral_eval
    (G F P : Matrix (Fin 2) (Fin 2) ℝ) (lam h : Fin 2 → ℝ) (n : ℕ)
    (hG : G.PosDef)
    (hPG : P.transpose * G * P = 1)
    (hPF : P.transpose * F * P = Matrix.diagonal lam) :
    ∫ x : Fin 2 → ℝ,
        (dotProduct x (F.mulVec x)) ^ n *
          Real.exp (-dotProduct x (G.mulVec x) + dotProduct x h) =
      (1 / Real.sqrt G.det) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k) *
            OMA.S_mo_423852.gaussianMomentEven k ((P.transpose.mulVec h) 0) *
            OMA.S_mo_423852.gaussianMomentEven (n - k) ((P.transpose.mulVec h) 1) := by
  obtain ⟨_, _, hGdet_pos⟩ := posDef_fin2_props hG
  have hPdet_sq : P.det ^ 2 * G.det = 1 := by
    have hdet := congr_arg Matrix.det hPG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    linarith [hdet]
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hPdet_sq
    norm_num at hPdet_sq
  have hPdet_abs : |P.det| = 1 / Real.sqrt G.det := by
    have h1 : |P.det| ^ 2 = (1 / Real.sqrt G.det) ^ 2 := by
      rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hGdet_pos.le]
      field_simp [hGdet_pos.ne']
      linarith [hPdet_sq]
    have hpos_rhs : 0 ≤ 1 / Real.sqrt G.det := by positivity
    nlinarith [abs_nonneg P.det]
  rw [integral_comp_mulVec_fin2 P hPdet_ne, hPdet_abs]
  congr 1
  let c : Fin 2 → ℝ := P.transpose.mulVec h
  have hintegrand : (fun u : Fin 2 → ℝ =>
      (dotProduct (P.mulVec u) (F.mulVec (P.mulVec u))) ^ n *
        Real.exp (-dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) +
          dotProduct (P.mulVec u) h)) =
      fun u : Fin 2 → ℝ =>
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k)) *
            (((u 0) ^ (2 * k) * Real.exp (-(u 0) ^ 2 + c 0 * u 0)) *
             ((u 1) ^ (2 * (n - k)) * Real.exp (-(u 1) ^ 2 + c 1 * u 1))) := by
    ext u
    have hquadF : dotProduct (P.mulVec u) (F.mulVec (P.mulVec u)) =
        lam 0 * (u 0) ^ 2 + lam 1 * (u 1) ^ 2 := by
      have h1 : dotProduct (P.mulVec u) (F.mulVec (P.mulVec u)) =
          dotProduct u ((P.transpose * F * P).mulVec u) := by
        calc dotProduct (P.mulVec u) (F.mulVec (P.mulVec u))
            = dotProduct (Matrix.vecMul u P.transpose) (F.mulVec (P.mulVec u)) := by
              rw [Matrix.vecMul_transpose]
          _ = dotProduct u (P.transpose.mulVec (F.mulVec (P.mulVec u))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct u ((P.transpose * F * P).mulVec u) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hPF]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      ring
    have hquadG : dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) =
        (u 0) ^ 2 + (u 1) ^ 2 := by
      have h1 : dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) =
          dotProduct u ((P.transpose * G * P).mulVec u) := by
        calc dotProduct (P.mulVec u) (G.mulVec (P.mulVec u))
            = dotProduct (Matrix.vecMul u P.transpose) (G.mulVec (P.mulVec u)) := by
              rw [Matrix.vecMul_transpose]
          _ = dotProduct u (P.transpose.mulVec (G.mulVec (P.mulVec u))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct u ((P.transpose * G * P).mulVec u) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hPG]
      simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
      ring
    have hlin : dotProduct (P.mulVec u) h = c 0 * u 0 + c 1 * u 1 := by
      have : dotProduct (P.mulVec u) h = dotProduct u c := by
        dsimp only [c]
        rw [← Matrix.vecMul_transpose P u, ← Matrix.dotProduct_mulVec]
      rw [this]
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    rw [hquadF, hquadG, hlin, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : -((u 0) ^ 2 + (u 1) ^ 2) + (c 0 * u 0 + c 1 * u 1) =
        (-(u 0) ^ 2 + c 0 * u 0) + (-(u 1) ^ 2 + c 1 * u 1) := by ring
    rw [hexp, Real.exp_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    ring
  rw [hintegrand, integral_finsetSum]
  swap
  · intro k _
    have hprod : Integrable (fun z : ℝ × ℝ =>
        (z.1 ^ (2 * k) * Real.exp (-z.1 ^ 2 + c 0 * z.1)) *
        (z.2 ^ (2 * (n - k)) * Real.exp (-z.2 ^ 2 + c 1 * z.2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (integrable_pow_mul_exp_shifted (2 * k) (c 0)).mul_prod
        (integrable_pow_mul_exp_shifted (2 * (n - k)) (c 1))
    have hmp := (volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (g := fun z : ℝ × ℝ =>
        (z.1 ^ (2 * k) * Real.exp (-z.1 ^ 2 + c 0 * z.1)) *
        (z.2 ^ (2 * (n - k)) * Real.exp (-z.2 ^ 2 + c 1 * z.2)))
    have hcomp : Integrable (fun u : Fin 2 → ℝ =>
        ((u 0) ^ (2 * k) * Real.exp (-(u 0) ^ 2 + c 0 * u 0)) *
        ((u 1) ^ (2 * (n - k)) * Real.exp (-(u 1) ^ 2 + c 1 * u 1))) :=
      hmp.mpr hprod
    exact hcomp.const_mul _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  have hfub : ∫ u : Fin 2 → ℝ,
      ((u 0) ^ (2 * k) * Real.exp (-(u 0) ^ 2 + c 0 * u 0)) *
      ((u 1) ^ (2 * (n - k)) * Real.exp (-(u 1) ^ 2 + c 1 * u 1)) =
      (∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2 + c 0 * x)) *
      (∫ y : ℝ, y ^ (2 * (n - k)) * Real.exp (-y ^ 2 + c 1 * y)) := by
    have h1 := (volume_preserving_finTwoArrow ℝ).integral_comp'
      (g := fun z : ℝ × ℝ =>
        (z.1 ^ (2 * k) * Real.exp (-z.1 ^ 2 + c 0 * z.1)) *
        (z.2 ^ (2 * (n - k)) * Real.exp (-z.2 ^ 2 + c 1 * z.2)))
    rw [Measure.volume_eq_prod] at h1
    exact h1.trans (integral_prod_mul
      (fun x : ℝ => x ^ (2 * k) * Real.exp (-x ^ 2 + c 0 * x))
      (fun y : ℝ => y ^ (2 * (n - k)) * Real.exp (-y ^ 2 + c 1 * y)))
  rw [hfub, integral_even_pow_mul_exp_shifted k (c 0),
    integral_even_pow_mul_exp_shifted (n - k) (c 1)]
  ring

end OMA.S_mo_423852_proof

theorem OMA.solution : type_of% @OMA.S_mo_423852.main := by
  intro G F hG hF
  exact ⟨OMA.S_mo_423852_proof.exists_simul_diag_fin2 hG hF,
    fun P lam h n hPG hPF =>
      OMA.S_mo_423852_proof.gaussian_integral_eval G F P lam h n hG hPG hPF⟩
