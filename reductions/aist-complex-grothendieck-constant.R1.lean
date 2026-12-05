import OMAStatements.S_aist_complex_grothendieck_constant

-- Reduction aist-complex-grothendieck-constant.R1 of Value of the complex Grothendieck constant
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_complex_grothendieck_constant_R1

open scoped BigOperators

private lemma exists_unimodular_ge_linear {m : ℕ} (c u : Fin m → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ s : Fin m → ℂ, (∀ i, ‖s i‖ = 1) ∧
      ‖∑ i, c i * u i‖ ≤ ‖∑ i, c i * s i‖ := by
  let s : Fin m → ℂ := fun i =>
    if c i = 0 then 1 else starRingEnd ℂ (c i) / ((‖c i‖ : ℝ) : ℂ)
  refine ⟨s, ?_, ?_⟩
  · intro i
    dsimp only [s]
    split_ifs with h
    · simp
    · have hnorm_ne : ‖c i‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self hnorm_ne]
  · have hcs : ∀ i, c i * s i = ((‖c i‖ : ℝ) : ℂ) := by
      intro i
      dsimp only [s]
      split_ifs with h
      · simp [h]
      · have hnorm_ne : ((‖c i‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
        have hmul : c i * starRingEnd ℂ (c i) = ((‖c i‖ : ℝ) : ℂ) * ((‖c i‖ : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
        rw [mul_div_assoc', hmul, mul_div_cancel_right₀ _ hnorm_ne]
    simp_rw [hcs]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      ‖∑ i, c i * u i‖ ≤ ∑ i, ‖c i * u i‖ := norm_sum_le _ _
      _ = ∑ i, ‖c i‖ * ‖u i‖ := by simp_rw [norm_mul]
      _ ≤ ∑ i, ‖c i‖ * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
      _ = ∑ i, ‖c i‖ := by simp

private lemma exists_unimodular_ge_polydisk {m n : ℕ} (a : Fin m → Fin n → ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ,
      (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * u i * v j‖ ≤ ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  have h1 : ∃ s : Fin m → ℂ, (∀ i, ‖s i‖ = 1) ∧
      ‖∑ i, (∑ j, a i j * v j) * u i‖ ≤ ‖∑ i, (∑ j, a i j * v j) * s i‖ :=
    exists_unimodular_ge_linear (fun i => ∑ j, a i j * v j) u hu
  rcases h1 with ⟨s, hs, hstep1⟩
  have h2 : ∃ t : Fin n → ℂ, (∀ j, ‖t j‖ = 1) ∧
      ‖∑ j, (∑ i, a i j * s i) * v j‖ ≤ ‖∑ j, (∑ i, a i j * s i) * t j‖ :=
    exists_unimodular_ge_linear (fun j => ∑ i, a i j * s i) v hv
  rcases h2 with ⟨t, ht, hstep2⟩
  refine ⟨s, t, hs, ht, ?_⟩
  have hlhs : ∑ i, ∑ j, a i j * u i * v j = ∑ i, (∑ j, a i j * v j) * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmid : ∑ i, (∑ j, a i j * v j) * s i = ∑ j, (∑ i, a i j * s i) * v j := by
    calc
      ∑ i, (∑ j, a i j * v j) * s i = ∑ i, ∑ j, a i j * s i * v j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, a i j * s i * v j := Finset.sum_comm
      _ = ∑ j, (∑ i, a i j * s i) * v j := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hrhs : ∑ j, (∑ i, a i j * s i) * t j = ∑ i, ∑ j, a i j * s i * t j := by
    calc
      ∑ j, (∑ i, a i j * s i) * t j = ∑ j, ∑ i, a i j * s i * t j := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, a i j * s i * t j := Finset.sum_comm
  rw [hlhs, ← hrhs]
  exact hstep1.trans (by rw [hmid]; exact hstep2)

private lemma exists_max_unimodular_bilinear {m n : ℕ} (a : Fin m → Fin n → ℂ) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ,
      (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ∀ s' : Fin m → ℂ, ∀ t' : Fin n → ℂ,
        (∀ i, ‖s' i‖ = 1) → (∀ j, ‖t' j‖ = 1) →
        ‖∑ i, ∑ j, a i j * s' i * t' j‖ ≤ ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  let S : Set ((Fin m → ℂ) × (Fin n → ℂ)) :=
    (Set.univ.pi fun _ : Fin m => Metric.sphere (0 : ℂ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin n => Metric.sphere (0 : ℂ) 1)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ) 1).prod
      (isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ) 1)
  have hS_ne : S.Nonempty :=
    ⟨(fun _ => 1, fun _ => 1), ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩
  let f : (Fin m → ℂ) × (Fin n → ℂ) → ℝ :=
    fun p => ‖∑ i, ∑ j, a i j * p.1 i * p.2 j‖
  have hf_cont : Continuous f := by
    refine continuous_norm.comp ?_
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)
  rcases hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn with ⟨⟨s0, t0⟩, hmem, hmax⟩
  refine ⟨s0, t0, ?_, ?_, ?_⟩
  · intro i
    exact mem_sphere_zero_iff_norm.mp (hmem.1 i (Set.mem_univ i))
  · intro j
    exact mem_sphere_zero_iff_norm.mp (hmem.2 j (Set.mem_univ j))
  · intro s' t' hs' ht'
    have hmem' : (s', t') ∈ S :=
      ⟨fun i _ => mem_sphere_zero_iff_norm.mpr (hs' i),
        fun j _ => mem_sphere_zero_iff_norm.mpr (ht' j)⟩
    exact isMaxOn_iff.mp hmax (s', t') hmem'

private lemma norm_inner_le_one {d : ℕ} (x y : Fin d → ℂ)
    (hx : ∑ k, ‖x k‖ ^ 2 = 1) (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 1 := by
  have h2 : 2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 2 := by
    calc
      2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖
          ≤ 2 * ∑ k, ‖starRingEnd ℂ (x k) * y k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ = ∑ k, (2 * (‖x k‖ * ‖y k‖)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_conj]
      _ ≤ ∑ k, (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
      _ = (∑ k, ‖x k‖ ^ 2) + ∑ k, ‖y k‖ ^ 2 := Finset.sum_add_distrib
      _ = 2 := by rw [hx, hy]; norm_num
  linarith

private lemma sum_prod_eq_pow_real {d : ℕ} (r : ℕ) (g : Fin d → ℝ) :
    (∑ f : Fin r → Fin d, ∏ l : Fin r, g (f l)) = (∑ k : Fin d, g k) ^ r := by
  simpa [Fintype.piFinset_univ] using (Finset.sum_pow' (Finset.univ : Finset (Fin d)) g r).symm

private lemma sum_prod_eq_pow_complex {d : ℕ} (r : ℕ) (g : Fin d → ℂ) :
    (∑ f : Fin r → Fin d, ∏ l : Fin r, g (f l)) = (∑ k : Fin d, g k) ^ r := by
  simpa [Fintype.piFinset_univ] using (Finset.sum_pow' (Finset.univ : Finset (Fin d)) g r).symm

private lemma complex_tensor_pow_unit {m n d : ℕ} (p q : ℕ)
    (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ (D : ℕ) (X : Fin m → Fin D → ℂ) (Y : Fin n → Fin D → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) ∧
      (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) ∧
      (∀ i j, ∑ k, starRingEnd ℂ (X i k) * Y j k =
        (∑ k, starRingEnd ℂ (x i k) * y j k) ^ p *
          (starRingEnd ℂ (∑ k, starRingEnd ℂ (x i k) * y j k)) ^ q) := by
  let ι := (Fin p → Fin d) × (Fin q → Fin d)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Xraw : Fin m → ι → ℂ := fun i fg =>
    (∏ l : Fin p, x i (fg.1 l)) * (∏ l : Fin q, starRingEnd ℂ (x i (fg.2 l)))
  let Yraw : Fin n → ι → ℂ := fun j fg =>
    (∏ l : Fin p, y j (fg.1 l)) * (∏ l : Fin q, starRingEnd ℂ (y j (fg.2 l)))
  refine ⟨Fintype.card ι, fun i k => Xraw i (e.symm k), fun j k => Yraw j (e.symm k), ?_, ?_, ?_⟩
  · intro i
    rw [Equiv.sum_comp e.symm (fun fg : ι => ‖Xraw i fg‖ ^ 2), Fintype.sum_prod_type]
    have hterm : ∀ f : Fin p → Fin d, ∀ g : Fin q → Fin d,
        ‖Xraw i (f, g)‖ ^ 2 =
          (∏ l : Fin p, ‖x i (f l)‖ ^ 2) * (∏ l : Fin q, ‖x i (g l)‖ ^ 2) := by
      intro f g
      dsimp only [Xraw]
      rw [norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      simp_rw [Complex.norm_conj]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_prod_eq_pow_real p (fun k => ‖x i k‖ ^ 2),
      sum_prod_eq_pow_real q (fun k => ‖x i k‖ ^ 2), hx i, one_pow, one_pow, mul_one]
  · intro j
    rw [Equiv.sum_comp e.symm (fun fg : ι => ‖Yraw j fg‖ ^ 2), Fintype.sum_prod_type]
    have hterm : ∀ f : Fin p → Fin d, ∀ g : Fin q → Fin d,
        ‖Yraw j (f, g)‖ ^ 2 =
          (∏ l : Fin p, ‖y j (f l)‖ ^ 2) * (∏ l : Fin q, ‖y j (g l)‖ ^ 2) := by
      intro f g
      dsimp only [Yraw]
      rw [norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      simp_rw [Complex.norm_conj]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_prod_eq_pow_real p (fun k => ‖y j k‖ ^ 2),
      sum_prod_eq_pow_real q (fun k => ‖y j k‖ ^ 2), hy j, one_pow, one_pow, mul_one]
  · intro i j
    rw [Equiv.sum_comp e.symm (fun fg : ι => starRingEnd ℂ (Xraw i fg) * Yraw j fg),
      Fintype.sum_prod_type]
    have hterm : ∀ f : Fin p → Fin d, ∀ g : Fin q → Fin d,
        starRingEnd ℂ (Xraw i (f, g)) * Yraw j (f, g) =
          (∏ l : Fin p, starRingEnd ℂ (x i (f l)) * y j (f l)) *
            (∏ l : Fin q, starRingEnd ℂ (starRingEnd ℂ (x i (g l)) * y j (g l))) := by
      intro f g
      dsimp only [Xraw, Yraw]
      rw [map_mul, map_prod, map_prod]
      have hcc : ∀ l : Fin q, starRingEnd ℂ (starRingEnd ℂ (x i (g l))) = x i (g l) :=
        fun l => Complex.conj_conj (x i (g l))
      simp_rw [hcc]
      calc
        ((∏ l : Fin p, starRingEnd ℂ (x i (f l))) * (∏ l : Fin q, x i (g l))) *
            ((∏ l : Fin p, y j (f l)) * (∏ l : Fin q, starRingEnd ℂ (y j (g l))))
            = ((∏ l : Fin p, starRingEnd ℂ (x i (f l))) * (∏ l : Fin p, y j (f l))) *
              ((∏ l : Fin q, x i (g l)) * (∏ l : Fin q, starRingEnd ℂ (y j (g l)))) := by ring
        _ = (∏ l : Fin p, starRingEnd ℂ (x i (f l)) * y j (f l)) *
              (∏ l : Fin q, x i (g l) * starRingEnd ℂ (y j (g l))) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        _ = (∏ l : Fin p, starRingEnd ℂ (x i (f l)) * y j (f l)) *
              (∏ l : Fin q, starRingEnd ℂ (starRingEnd ℂ (x i (g l)) * y j (g l))) := by
              congr 1
              refine Finset.prod_congr rfl fun l _ => ?_
              rw [map_mul, Complex.conj_conj]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_prod_eq_pow_complex p (fun k => starRingEnd ℂ (x i k) * y j k),
      sum_prod_eq_pow_complex q (fun k => starRingEnd ℂ (starRingEnd ℂ (x i k) * y j k)),
      ← map_sum]

private lemma complex_tensor_power_embedding {m n d M : ℕ}
    (b : Fin M → ℂ) (p q : Fin M → ℕ)
    (hb : ∑ r : Fin M, ‖b r‖ ≤ 1)
    (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ (D : ℕ) (X : Fin m → Fin D → ℂ) (Y : Fin n → Fin D → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) ∧
      (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) ∧
      (∀ i j, ∑ k, starRingEnd ℂ (X i k) * Y j k =
        ∑ r : Fin M, b r * (∑ k, starRingEnd ℂ (x i k) * y j k) ^ p r *
          (starRingEnd ℂ (∑ k, starRingEnd ℂ (x i k) * y j k)) ^ q r) := by
  let ι := (Σ r : Fin M, (Fin (p r) → Fin d) × (Fin (q r) → Fin d)) ⊕ Bool
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let rem : ℝ := 1 - ∑ r : Fin M, ‖b r‖
  have hrem : 0 ≤ rem := sub_nonneg.mpr hb
  let phase : Fin M → ℂ := fun r =>
    if b r = 0 then 1 else b r / ((‖b r‖ : ℝ) : ℂ)
  have hphase_norm : ∀ r : Fin M, ‖phase r‖ = 1 := by
    intro r
    dsimp only [phase]
    split_ifs with h
    · simp
    · have hne : ‖b r‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne]
  have hphase_mul : ∀ r : Fin M, phase r * ((‖b r‖ : ℝ) : ℂ) = b r := by
    intro r
    dsimp only [phase]
    split_ifs with h
    · simp [h]
    · have hne : ((‖b r‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      exact div_mul_cancel₀ (b r) hne
  let Xraw : Fin m → ι → ℂ := fun i z =>
    match z with
    | Sum.inl ⟨r, fg⟩ =>
        ((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
          ((∏ l : Fin (p r), x i (fg.1 l)) * (∏ l : Fin (q r), starRingEnd ℂ (x i (fg.2 l))))
    | Sum.inr false => ((Real.sqrt rem : ℝ) : ℂ)
    | Sum.inr true => 0
  let Yraw : Fin n → ι → ℂ := fun j z =>
    match z with
    | Sum.inl ⟨r, fg⟩ =>
        (phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
          ((∏ l : Fin (p r), y j (fg.1 l)) * (∏ l : Fin (q r), starRingEnd ℂ (y j (fg.2 l))))
    | Sum.inr false => 0
    | Sum.inr true => ((Real.sqrt rem : ℝ) : ℂ)
  refine ⟨Fintype.card ι, fun i k => Xraw i (e.symm k), fun j k => Yraw j (e.symm k), ?_, ?_, ?_⟩
  · intro i
    rw [Equiv.sum_comp e.symm (fun z : ι => ‖Xraw i z‖ ^ 2)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
          ‖((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
            ((∏ l : Fin (p r), x i (fg.1 l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (x i (fg.2 l))))‖ ^ 2) =
          ∑ r : Fin M, ‖b r‖ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      have hterm : ∀ f : Fin (p r) → Fin d, ∀ g : Fin (q r) → Fin d,
          ‖((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
            ((∏ l : Fin (p r), x i (f l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (x i (g l))))‖ ^ 2 =
            ‖b r‖ * ((∏ l : Fin (p r), ‖x i (f l)‖ ^ 2) *
              (∏ l : Fin (q r), ‖x i (g l)‖ ^ 2)) := by
        intro f g
        rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _),
          norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
        simp_rw [Complex.norm_conj]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_eq_pow_real (p r) (fun k => ‖x i k‖ ^ 2),
        sum_prod_eq_pow_real (q r) (fun k => ‖x i k‖ ^ 2), hx i, one_pow, one_pow,
        mul_one, mul_one]
    change (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
        ‖((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
          ((∏ l : Fin (p r), x i (fg.1 l)) *
            (∏ l : Fin (q r), starRingEnd ℂ (x i (fg.2 l))))‖ ^ 2) +
        (‖(0 : ℂ)‖ ^ 2 + ‖((Real.sqrt rem : ℝ) : ℂ)‖ ^ 2) = 1
    rw [hleft, norm_zero, zero_pow (by norm_num), zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem]
    dsimp only [rem]
    ring
  · intro j
    rw [Equiv.sum_comp e.symm (fun z : ι => ‖Yraw j z‖ ^ 2)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
          ‖(phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
            ((∏ l : Fin (p r), y j (fg.1 l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (y j (fg.2 l))))‖ ^ 2) =
          ∑ r : Fin M, ‖b r‖ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      have hterm : ∀ f : Fin (p r) → Fin d, ∀ g : Fin (q r) → Fin d,
          ‖(phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
            ((∏ l : Fin (p r), y j (f l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (y j (g l))))‖ ^ 2 =
            ‖b r‖ * ((∏ l : Fin (p r), ‖y j (f l)‖ ^ 2) *
              (∏ l : Fin (q r), ‖y j (g l)‖ ^ 2)) := by
        intro f g
        rw [norm_mul, norm_mul, norm_mul, hphase_norm r, one_mul, mul_pow, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (norm_nonneg _), norm_prod, norm_prod,
          ← Finset.prod_pow, ← Finset.prod_pow]
        simp_rw [Complex.norm_conj]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_eq_pow_real (p r) (fun k => ‖y j k‖ ^ 2),
        sum_prod_eq_pow_real (q r) (fun k => ‖y j k‖ ^ 2), hy j, one_pow, one_pow,
        mul_one, mul_one]
    change (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
        ‖(phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
          ((∏ l : Fin (p r), y j (fg.1 l)) *
            (∏ l : Fin (q r), starRingEnd ℂ (y j (fg.2 l))))‖ ^ 2) +
        (‖((Real.sqrt rem : ℝ) : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = 1
    rw [hleft, norm_zero, zero_pow (by norm_num), add_zero, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem]
    dsimp only [rem]
    ring
  · intro i j
    rw [Equiv.sum_comp e.symm (fun z : ι => starRingEnd ℂ (Xraw i z) * Yraw j z)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
          starRingEnd ℂ (((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
            ((∏ l : Fin (p r), x i (fg.1 l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (x i (fg.2 l))))) *
          ((phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
            ((∏ l : Fin (p r), y j (fg.1 l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (y j (fg.2 l)))))) =
          ∑ r : Fin M, b r * (∑ k, starRingEnd ℂ (x i k) * y j k) ^ p r *
            (starRingEnd ℂ (∑ k, starRingEnd ℂ (x i k) * y j k)) ^ q r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      have hsq : ((Real.sqrt ‖b r‖ : ℝ) : ℂ) * ((Real.sqrt ‖b r‖ : ℝ) : ℂ) = ((‖b r‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _)]
      have hterm : ∀ f : Fin (p r) → Fin d, ∀ g : Fin (q r) → Fin d,
          starRingEnd ℂ (((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
            ((∏ l : Fin (p r), x i (f l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (x i (g l))))) *
          ((phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
            ((∏ l : Fin (p r), y j (f l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (y j (g l))))) =
            b r * ((∏ l : Fin (p r), starRingEnd ℂ (x i (f l)) * y j (f l)) *
              (∏ l : Fin (q r), starRingEnd ℂ (starRingEnd ℂ (x i (g l)) * y j (g l)))) := by
        intro f g
        rw [map_mul, map_mul, Complex.conj_ofReal, map_prod, map_prod]
        have hcc : ∀ l : Fin (q r), starRingEnd ℂ (starRingEnd ℂ (x i (g l))) = x i (g l) :=
          fun l => Complex.conj_conj (x i (g l))
        simp_rw [hcc]
        calc
          ((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
              ((∏ l : Fin (p r), starRingEnd ℂ (x i (f l))) * (∏ l : Fin (q r), x i (g l))) *
              ((phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
                ((∏ l : Fin (p r), y j (f l)) * (∏ l : Fin (q r), starRingEnd ℂ (y j (g l)))))
              = (phase r * (((Real.sqrt ‖b r‖ : ℝ) : ℂ) * ((Real.sqrt ‖b r‖ : ℝ) : ℂ))) *
                (((∏ l : Fin (p r), starRingEnd ℂ (x i (f l))) * (∏ l : Fin (p r), y j (f l))) *
                  ((∏ l : Fin (q r), x i (g l)) *
                    (∏ l : Fin (q r), starRingEnd ℂ (y j (g l))))) := by ring
          _ = b r * ((∏ l : Fin (p r), starRingEnd ℂ (x i (f l)) * y j (f l)) *
                (∏ l : Fin (q r), x i (g l) * starRingEnd ℂ (y j (g l)))) := by
                rw [hsq, hphase_mul r, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          _ = b r * ((∏ l : Fin (p r), starRingEnd ℂ (x i (f l)) * y j (f l)) *
                (∏ l : Fin (q r), starRingEnd ℂ (starRingEnd ℂ (x i (g l)) * y j (g l)))) := by
                congr 2
                refine Finset.prod_congr rfl fun l _ => ?_
                rw [map_mul, Complex.conj_conj]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_eq_pow_complex (p r) (fun k => starRingEnd ℂ (x i k) * y j k),
        sum_prod_eq_pow_complex (q r) (fun k => starRingEnd ℂ (starRingEnd ℂ (x i k) * y j k)),
        ← map_sum, mul_assoc]
    change (∑ r : Fin M, ∑ fg : (Fin (p r) → Fin d) × (Fin (q r) → Fin d),
        starRingEnd ℂ (((Real.sqrt ‖b r‖ : ℝ) : ℂ) *
          ((∏ l : Fin (p r), x i (fg.1 l)) *
            (∏ l : Fin (q r), starRingEnd ℂ (x i (fg.2 l))))) *
        ((phase r * ((Real.sqrt ‖b r‖ : ℝ) : ℂ)) *
          ((∏ l : Fin (p r), y j (fg.1 l)) *
            (∏ l : Fin (q r), starRingEnd ℂ (y j (fg.2 l)))))) +
        (starRingEnd ℂ (0 : ℂ) * ((Real.sqrt rem : ℝ) : ℂ) +
          starRingEnd ℂ ((Real.sqrt rem : ℝ) : ℂ) * 0) =
        ∑ r : Fin M, b r * (∑ k, starRingEnd ℂ (x i k) * y j k) ^ p r *
          (starRingEnd ℂ (∑ k, starRingEnd ℂ (x i k) * y j k)) ^ q r
    rw [hleft, map_zero, zero_mul, mul_zero, add_zero, add_zero]

private lemma works_of_complex_kernel_bootstrap
    (Φ : ℂ → ℂ) (M : ℕ) (b : Fin M → ℂ) (p q : Fin M → ℕ)
    (hb : ∑ r : Fin M, ‖b r‖ ≤ 1)
    (α : ℝ) (hα : 0 < α)
    (e : ℕ × ℕ → ℂ) (he_sum : Summable (fun pq => ‖e pq‖))
    (hbound : (10 ^ 12 : ℝ) / 1404898554746 < α - ∑' pq : ℕ × ℕ, ‖e pq‖)
    (hΦ_real : ∀ (m n d : ℕ) (X : Fin m → Fin d → ℂ) (Y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℂ) (v : Fin L → Fin n → ℂ),
          (∀ ℓ, 0 ≤ w ℓ) ∧ (∑ ℓ, w ℓ = 1) ∧
          (∀ ℓ i, ‖u ℓ i‖ ≤ 1) ∧ (∀ ℓ j, ‖v ℓ j‖ ≤ 1) ∧
          ∀ i j, ‖Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
            ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j‖ ≤ ε)
    (hΦ_series : ∀ z : ℂ, ‖z‖ ≤ 1 →
      Φ (∑ r : Fin M, b r * z ^ p r * (starRingEnd ℂ z) ^ q r) =
        ((α : ℝ) : ℂ) * z + ∑' pq : ℕ × ℕ, e pq * z ^ pq.1 * (starRingEnd ℂ z) ^ pq.2) :
    ∃ K : ℝ, K < 1404898554746 / 10 ^ 12 ∧
      OMA.S_aist_complex_grothendieck_constant.Works K := by
  let β : ℝ := ∑' pq : ℕ × ℕ, ‖e pq‖
  have hβ_nonneg : 0 ≤ β := tsum_nonneg fun _ => norm_nonneg _
  have hgap : (10 ^ 12 : ℝ) / 1404898554746 < α - β := hbound
  have hgap_pos : 0 < α - β := by linarith
  let K : ℝ := (α - β)⁻¹
  have hK_lt : K < 1404898554746 / 10 ^ 12 := by
    have hpos : (0 : ℝ) < (10 ^ 12 : ℝ) / 1404898554746 := by norm_num
    have hinv : (α - β)⁻¹ < ((10 ^ 12 : ℝ) / 1404898554746)⁻¹ :=
      inv_strictAnti₀ hpos hgap
    simpa [K, inv_div] using hinv
  refine ⟨K, hK_lt, ?_⟩
  intro m n d a x y hx hy
  rcases exists_max_unimodular_bilinear a with ⟨s0, t0, hs0, ht0, hmax⟩
  let Bmax : ℝ := ‖∑ i, ∑ j, a i j * s0 i * t0 j‖
  have hBmax_nonneg : 0 ≤ Bmax := norm_nonneg _
  let Anorm : ℝ := ∑ i, ∑ j, ‖a i j‖
  have hAnorm_nonneg : 0 ≤ Anorm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hPhi_le_Bmax : ∀ (D : ℕ) (X : Fin m → Fin D → ℂ) (Y : Fin n → Fin D → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) →
      ‖∑ i, ∑ j, a i j * Φ (∑ k, starRingEnd ℂ (X i k) * Y j k)‖ ≤ Bmax := by
    intro D X Y hX hY
    by_cases hA0 : Anorm = 0
    · have ha0 : ∀ i j, a i j = 0 := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∑ j, ‖a i j‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)).mp hA0
        intro i j
        have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖a i j‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg _)).mp
            (h1 i (Finset.mem_univ i))
        exact norm_eq_zero.mp (h2 j (Finset.mem_univ j))
      simp [ha0, hBmax_nonneg]
    · have hApos : 0 < Anorm := lt_of_le_of_ne hAnorm_nonneg (Ne.symm hA0)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hδ : 0 < ε / Anorm := div_pos hε hApos
      rcases hΦ_real m n D X Y hX hY (ε / Anorm) hδ with
        ⟨L, w, u, v, hw_nn, hw_sum, hu, hv, happrox⟩
      have hswap :
          (∑ i, ∑ j, a i j * ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j) =
            ∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j := by
        calc
          ∑ i, ∑ j, a i j * ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j
              = ∑ i, ∑ j, ∑ ℓ, ((w ℓ : ℝ) : ℂ) * (a i j * u ℓ i * v ℓ j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ℓ _ => by ring
          _ = ∑ i, ∑ ℓ, ∑ j, ((w ℓ : ℝ) : ℂ) * (a i j * u ℓ i * v ℓ j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ ℓ, ∑ i, ∑ j, ((w ℓ : ℝ) : ℂ) * (a i j * u ℓ i * v ℓ j) := Finset.sum_comm
          _ = ∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have hdiff :
          ‖(∑ i, ∑ j, a i j * Φ (∑ k, starRingEnd ℂ (X i k) * Y j k)) -
            (∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j)‖ ≤ ε := by
        rw [← hswap]
        have hrew :
            (∑ i, ∑ j, a i j * Φ (∑ k, starRingEnd ℂ (X i k) * Y j k)) -
              (∑ i, ∑ j, a i j * ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j) =
              ∑ i, ∑ j, a i j * (Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
                ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        calc
          ‖∑ i, ∑ j, a i j * (Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
              ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j)‖
              ≤ ∑ i, ‖∑ j, a i j * (Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
                ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j)‖ := norm_sum_le _ _
          _ ≤ ∑ i, ∑ j, ‖a i j * (Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
                ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j)‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
          _ = ∑ i, ∑ j, ‖a i j‖ * ‖Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
                ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j‖ := by
                simp_rw [norm_mul]
          _ ≤ ∑ i, ∑ j, ‖a i j‖ * (ε / Anorm) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                exact mul_le_mul_of_nonneg_left (happrox i j) (norm_nonneg _)
          _ = Anorm * (ε / Anorm) := by
                dsimp only [Anorm]
                simp_rw [← Finset.sum_mul]
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hApos)
      have hconv : ‖∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j‖ ≤ Bmax := by
        calc
          ‖∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j‖
              ≤ ∑ ℓ, ‖((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j‖ :=
                norm_sum_le _ _
          _ = ∑ ℓ, w ℓ * ‖∑ i, ∑ j, a i j * u ℓ i * v ℓ j‖ := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ℓ)]
          _ ≤ ∑ ℓ, w ℓ * Bmax := by
                refine Finset.sum_le_sum fun ℓ _ => ?_
                rcases exists_unimodular_ge_polydisk a (u ℓ) (v ℓ) (hu ℓ) (hv ℓ) with
                  ⟨s', t', hs', ht', hpoly⟩
                exact mul_le_mul_of_nonneg_left (hpoly.trans (hmax s' t' hs' ht')) (hw_nn ℓ)
          _ = (∑ ℓ, w ℓ) * Bmax := by rw [← Finset.sum_mul]
          _ = Bmax := by rw [hw_sum, one_mul]
      have htri := norm_sub_norm_le
        (∑ i, ∑ j, a i j * Φ (∑ k, starRingEnd ℂ (X i k) * Y j k))
        (∑ ℓ, ((w ℓ : ℝ) : ℂ) * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j)
      linarith
  let Vals : Set ℝ :=
    {val : ℝ | ∃ (d' : ℕ) (x' : Fin m → Fin d' → ℂ) (y' : Fin n → Fin d' → ℂ),
      (∀ i, ∑ k, ‖x' i k‖ ^ 2 = 1) ∧ (∀ j, ∑ k, ‖y' j k‖ ^ 2 = 1) ∧
      val = ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x' i k) * y' j k‖}
  have hVals_ne : Vals.Nonempty := by
    refine ⟨‖∑ i, ∑ j, a i j * ∑ _k : Fin 1, starRingEnd ℂ (1 : ℂ) * 1‖, 1,
      fun _ _ => 1, fun _ _ => 1, ?_, ?_, rfl⟩
    · intro _; simp
    · intro _; simp
  have hVals_bdd : BddAbove Vals := by
    refine ⟨Anorm, ?_⟩
    rintro val ⟨d', x', y', hx', hy', rfl⟩
    calc
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x' i k) * y' j k‖
          ≤ ∑ i, ‖∑ j, a i j * ∑ k, starRingEnd ℂ (x' i k) * y' j k‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖a i j * ∑ k, starRingEnd ℂ (x' i k) * y' j k‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖a i j‖ * ‖∑ k, starRingEnd ℂ (x' i k) * y' j k‖ := by simp_rw [norm_mul]
      _ ≤ ∑ i, ∑ j, ‖a i j‖ * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (norm_inner_le_one (x' i) (y' j) (hx' i) (hy' j))
              (norm_nonneg _)
      _ = Anorm := by simp [Anorm]
  let S : ℝ := sSup Vals
  have hval_le_S : ∀ (d' : ℕ) (x' : Fin m → Fin d' → ℂ) (y' : Fin n → Fin d' → ℂ),
      (∀ i, ∑ k, ‖x' i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y' j k‖ ^ 2 = 1) →
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x' i k) * y' j k‖ ≤ S := by
    intro d' x' y' hx' hy'
    exact le_csSup hVals_bdd ⟨d', x', y', hx', hy', rfl⟩
  have hS_step : ∀ val ∈ Vals, val ≤ (Bmax + β * S) / α := by
    rintro val ⟨d', x', y', hx', hy', rfl⟩
    let z : Fin m → Fin n → ℂ := fun i j => ∑ k, starRingEnd ℂ (x' i k) * y' j k
    have hz_le : ∀ i j, ‖z i j‖ ≤ 1 := fun i j => norm_inner_le_one (x' i) (y' j) (hx' i) (hy' j)
    rcases complex_tensor_power_embedding b p q hb x' y' hx' hy' with ⟨D, X, Y, hX, hY, hXY⟩
    have hPhi_bound :
        ‖∑ i, ∑ j, a i j *
          Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r)‖ ≤ Bmax := by
      have heq : ∀ i j, ∑ k, starRingEnd ℂ (X i k) * Y j k =
          ∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r :=
        fun i j => hXY i j
      simpa only [heq] using hPhi_le_Bmax D X Y hX hY
    have hsum_e : ∀ i j,
        Summable (fun pq : ℕ × ℕ =>
          a i j * (e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)) := by
      intro i j
      have hterm : Summable (fun pq : ℕ × ℕ =>
          e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2) := by
        refine Summable.of_norm_bounded he_sum fun pq => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
        have h1 : ‖z i j‖ ^ pq.1 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hz_le i j) pq.1
        have h2 : ‖z i j‖ ^ pq.2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hz_le i j) pq.2
        calc
          ‖e pq‖ * ‖z i j‖ ^ pq.1 * ‖z i j‖ ^ pq.2
              ≤ ‖e pq‖ * 1 * 1 := by
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
                  (pow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) (by norm_num))
          _ = ‖e pq‖ := by ring
      exact hterm.mul_left (a i j)
    have hPhi_expand :
        (∑ i, ∑ j, a i j *
          Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r)) =
          ((α : ℝ) : ℂ) * (∑ i, ∑ j, a i j * z i j) +
            ∑' pq : ℕ × ℕ, e pq *
              (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)) := by
      have hrew : ∀ i j,
          a i j * Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r) =
            a i j * (((α : ℝ) : ℂ) * z i j) +
              ∑' pq : ℕ × ℕ, a i j * (e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2) := by
        intro i j
        rw [hΦ_series (z i j) (hz_le i j), mul_add, tsum_mul_left]
      simp_rw [hrew, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · have hinner : ∀ i : Fin m,
            (∑ j : Fin n, ∑' pq : ℕ × ℕ,
              a i j * (e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)) =
              ∑' pq : ℕ × ℕ, ∑ j : Fin n,
                a i j * (e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2) := by
          intro i
          exact (Summable.tsum_finsetSum fun j _ => hsum_e i j).symm
        simp_rw [hinner]
        have houter_sum : ∀ i : Fin m,
            Summable (fun pq : ℕ × ℕ => ∑ j : Fin n,
              a i j * (e pq * (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)) := by
          intro i
          exact summable_sum fun j _ => hsum_e i j
        rw [(Summable.tsum_finsetSum fun i _ => houter_sum i).symm]
        refine tsum_congr fun pq => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hpow_le_S : ∀ pq : ℕ × ℕ,
        ‖∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)‖ ≤ S := by
      intro pq
      rcases complex_tensor_pow_unit pq.1 pq.2 x' y' hx' hy' with ⟨Dr, Xr, Yr, hXr, hYr, hXYr⟩
      have hrew : ∀ i j, ∑ k, starRingEnd ℂ (Xr i k) * Yr j k =
          (z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2 := fun i j => hXYr i j
      simpa only [hrew] using hval_le_S Dr Xr Yr hXr hYr
    have htail_bound :
        ‖∑' pq : ℕ × ℕ, e pq *
          (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))‖ ≤ β * S := by
      have hdom : Summable (fun pq : ℕ × ℕ => ‖e pq‖ * S) := he_sum.mul_right S
      have hnorm_sum : Summable (fun pq : ℕ × ℕ =>
          ‖e pq * (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pq => ?_) hdom
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le_S pq) (norm_nonneg _)
      calc
        ‖∑' pq : ℕ × ℕ, e pq *
            (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))‖
            ≤ ∑' pq : ℕ × ℕ,
              ‖e pq * (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' pq : ℕ × ℕ, ‖e pq‖ * S := by
              refine hnorm_sum.tsum_le_tsum (fun pq => ?_) hdom
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hpow_le_S pq) (norm_nonneg _)
        _ = β * S := by rw [tsum_mul_right]
    have hα_mul : α * ‖∑ i, ∑ j, a i j * z i j‖ ≤ Bmax + β * S := by
      have heq :
          ((α : ℝ) : ℂ) * (∑ i, ∑ j, a i j * z i j) =
            (∑ i, ∑ j, a i j *
              Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r)) -
              (∑' pq : ℕ × ℕ, e pq *
                (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))) := by
        exact eq_sub_of_add_eq hPhi_expand.symm
      have hnorm_le :
          ‖((α : ℝ) : ℂ) * (∑ i, ∑ j, a i j * z i j)‖ ≤ Bmax + β * S := by
        rw [heq]
        calc
          ‖(∑ i, ∑ j, a i j *
              Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r)) -
              (∑' pq : ℕ × ℕ, e pq *
                (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2)))‖
              ≤ ‖∑ i, ∑ j, a i j *
                  Φ (∑ r : Fin M, b r * (z i j) ^ p r * (starRingEnd ℂ (z i j)) ^ q r)‖ +
                ‖∑' pq : ℕ × ℕ, e pq *
                  (∑ i, ∑ j, a i j * ((z i j) ^ pq.1 * (starRingEnd ℂ (z i j)) ^ pq.2))‖ :=
                norm_sub_le _ _
          _ ≤ Bmax + β * S := add_le_add hPhi_bound htail_bound
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at hnorm_le
    exact (le_div_iff₀' hα).mpr hα_mul
  have hS_le : S ≤ (Bmax + β * S) / α := csSup_le hVals_ne hS_step
  have hS_le_KB : S ≤ K * Bmax := by
    have h1 : α * S ≤ Bmax + β * S := (le_div_iff₀' hα).mp hS_le
    have h2 : (α - β) * S ≤ Bmax := by linarith
    have h3 : S ≤ Bmax / (α - β) := (le_div_iff₀' hgap_pos).mpr h2
    simpa [K, div_eq_inv_mul] using h3
  exact ⟨s0, t0, hs0, ht0, (hval_le_S d x y hx hy).trans hS_le_KB⟩

private lemma complex_3x4_torus_bound (z1 z2 : ℂ) (hz1 : ‖z1‖ = 1) (hz2 : ‖z2‖ = 1) :
    ‖(1 : ℂ) + z1 + z2‖ + ‖(1 : ℂ) + z1 - z2‖ +
      ‖(1 : ℂ) - z1 + z2‖ + ‖(1 : ℂ) - z1 - z2‖ ≤ 548 / 81 := by
  let u0 : ℝ := ‖(1 : ℂ) + z1 + z2‖
  let u1 : ℝ := ‖(1 : ℂ) + z1 - z2‖
  let u2 : ℝ := ‖(1 : ℂ) - z1 + z2‖
  let u3 : ℝ := ‖(1 : ℂ) - z1 - z2‖
  have hu0_nn : 0 ≤ u0 := norm_nonneg _
  have hu1_nn : 0 ≤ u1 := norm_nonneg _
  have hu2_nn : 0 ≤ u2 := norm_nonneg _
  have hu3_nn : 0 ≤ u3 := norm_nonneg _
  have hu0_le : u0 ≤ 3 := by
    calc
      u0 ≤ ‖(1 : ℂ) + z1‖ + ‖z2‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z1‖) + ‖z2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 3 := by rw [norm_one, hz1, hz2]; norm_num
  have hu1_le : u1 ≤ 3 := by
    calc
      u1 ≤ ‖(1 : ℂ) + z1‖ + ‖z2‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z1‖) + ‖z2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 3 := by rw [norm_one, hz1, hz2]; norm_num
  have hu2_le : u2 ≤ 3 := by
    calc
      u2 ≤ ‖(1 : ℂ) - z1‖ + ‖z2‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z1‖) + ‖z2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = 3 := by rw [norm_one, hz1, hz2]; norm_num
  have hu3_le : u3 ≤ 3 := by
    calc
      u3 ≤ ‖(1 : ℂ) - z1‖ + ‖z2‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z1‖) + ‖z2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = 3 := by rw [norm_one, hz1, hz2]; norm_num
  have hz1_sq : z1.re ^ 2 + z1.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z1
    rw [hz1, one_pow, Complex.normSq_apply] at h
    simpa only [sq] using h
  have hz2_sq : z2.re ^ 2 + z2.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z2
    rw [hz2, one_pow, Complex.normSq_apply] at h
    simpa only [sq] using h
  let p : ℝ := z1.re
  let q : ℝ := z2.re
  let r : ℝ := z1.re * z2.re + z1.im * z2.im
  have hdisc : p ^ 2 + q ^ 2 + r ^ 2 - 2 * p * q * r = 1 := by
    have h1 : (r - p * q) ^ 2 = (z1.im ^ 2) * (z2.im ^ 2) := by
      dsimp only [p, q, r]
      ring
    have h2 : z1.im ^ 2 = 1 - p ^ 2 := by dsimp only [p]; linarith only [hz1_sq]
    have h3 : z2.im ^ 2 = 1 - q ^ 2 := by dsimp only [q]; linarith only [hz2_sq]
    rw [h2, h3] at h1
    linear_combination h1
  have hsum_pqr : (3 : ℝ) / 4 ≤ p ^ 2 + q ^ 2 + r ^ 2 := by
    let a : ℝ := p ^ 2
    let b : ℝ := q ^ 2
    let c : ℝ := r ^ 2
    have ha : 0 ≤ a := sq_nonneg p
    have hb : 0 ≤ b := sq_nonneg q
    have hc : 0 ≤ c := sq_nonneg r
    have hamgm : 27 * (p * q * r) ^ 2 ≤ (a + b + c) ^ 3 := by
      have hid : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
          (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
            6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
      have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
          6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
        positivity
      have habc : a * b * c = (p * q * r) ^ 2 := by dsimp only [a, b, c]; ring
      linarith only [hid, hnn, habc]
    by_contra hlt
    have hS_lt : a + b + c < 3 / 4 := lt_of_not_ge hlt
    have hS_nn : 0 ≤ a + b + c := by positivity
    have hS3 : (a + b + c) ^ 3 < 27 / 64 := by
      have hpow : (a + b + c) ^ 3 < (3 / 4 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hS_lt hS_nn (by norm_num)
      norm_num at hpow
      exact hpow
    have h2pqr : 2 * p * q * r = (a + b + c) - 1 := by
      dsimp only [a, b, c]
      linarith only [hdisc]
    have h4 : 1 / 16 < (2 * p * q * r) ^ 2 := by
      have hneg : (1 / 4 : ℝ) < 1 - (a + b + c) := by linarith only [hS_lt]
      have hsq : (1 / 4 : ℝ) ^ 2 < (1 - (a + b + c)) ^ 2 :=
        pow_lt_pow_left₀ hneg (by norm_num) (by norm_num)
      have heq : (2 * p * q * r) ^ 2 = (1 - (a + b + c)) ^ 2 := by
        rw [h2pqr]
        ring
      norm_num at hsq
      linarith only [hsq, heq]
    have h27 : 27 / 64 < 27 * (p * q * r) ^ 2 := by
      have heq : 27 * (p * q * r) ^ 2 = (27 / 4) * (2 * p * q * r) ^ 2 := by ring
      linarith only [h4, heq]
    linarith only [hamgm, hS3, h27]
  have hu0_sq : u0 ^ 2 = 3 + 2 * p + 2 * q + 2 * r := by
    have h := (Complex.normSq_eq_norm_sq ((1 : ℂ) + z1 + z2)).symm
    change u0 ^ 2 = Complex.normSq ((1 : ℂ) + z1 + z2) at h
    rw [h, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    dsimp only [p, q, r]
    linear_combination hz1_sq + hz2_sq
  have hu1_sq : u1 ^ 2 = 3 + 2 * p - 2 * q - 2 * r := by
    have h := (Complex.normSq_eq_norm_sq ((1 : ℂ) + z1 - z2)).symm
    change u1 ^ 2 = Complex.normSq ((1 : ℂ) + z1 - z2) at h
    rw [h, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, zero_add]
    dsimp only [p, q, r]
    linear_combination hz1_sq + hz2_sq
  have hu2_sq : u2 ^ 2 = 3 - 2 * p + 2 * q - 2 * r := by
    have h := (Complex.normSq_eq_norm_sq ((1 : ℂ) - z1 + z2)).symm
    change u2 ^ 2 = Complex.normSq ((1 : ℂ) - z1 + z2) at h
    rw [h, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im, zero_sub]
    dsimp only [p, q, r]
    linear_combination hz1_sq + hz2_sq
  have hu3_sq : u3 ^ 2 = 3 - 2 * p - 2 * q + 2 * r := by
    have h := (Complex.normSq_eq_norm_sq ((1 : ℂ) - z1 - z2)).symm
    change u3 ^ 2 = Complex.normSq ((1 : ℂ) - z1 - z2) at h
    rw [h, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    dsimp only [p, q, r]
    linear_combination hz1_sq + hz2_sq
  have hsum2 : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 12 := by
    linarith only [hu0_sq, hu1_sq, hu2_sq, hu3_sq]
  have hsum4 : 48 ≤ u0 ^ 4 + u1 ^ 4 + u2 ^ 4 + u3 ^ 4 := by
    have hsum4_eq : u0 ^ 4 + u1 ^ 4 + u2 ^ 4 + u3 ^ 4 =
        36 + 16 * (p ^ 2 + q ^ 2 + r ^ 2) := by
      have hpow : u0 ^ 4 + u1 ^ 4 + u2 ^ 4 + u3 ^ 4 =
          (u0 ^ 2) ^ 2 + (u1 ^ 2) ^ 2 + (u2 ^ 2) ^ 2 + (u3 ^ 2) ^ 2 := by ring
      rw [hpow, hu0_sq, hu1_sq, hu2_sq, hu3_sq]
      ring
    linarith only [hsum4_eq, hsum_pqr]
  have hquartic : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → 243 * u ≤ 162 + 99 * u ^ 2 - 4 * u ^ 4 := by
    intro u hu0 hu3
    have hid : 162 + 99 * u ^ 2 - 4 * u ^ 4 - 243 * u =
        (2 * u - 3) ^ 2 * (3 - u) * (u + 6) := by ring
    have hnn : 0 ≤ (2 * u - 3) ^ 2 * (3 - u) * (u + 6) := by
      have h1 : 0 ≤ (2 * u - 3) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 3 - u := by linarith only [hu3]
      have h3 : 0 ≤ u + 6 := by linarith only [hu0]
      positivity
    linarith only [hid, hnn]
  have hq0 := hquartic u0 hu0_nn hu0_le
  have hq1 := hquartic u1 hu1_nn hu1_le
  have hq2 := hquartic u2 hu2_nn hu2_le
  have hq3 := hquartic u3 hu3_nn hu3_le
  change u0 + u1 + u2 + u3 ≤ 548 / 81
  linarith only [hq0, hq1, hq2, hq3, hsum2, hsum4]

private lemma lower_bound_81_sqrt_3_div_137 (K : ℝ)
    (hK : OMA.S_aist_complex_grothendieck_constant.Works K) :
    81 * Real.sqrt 3 / 137 ≤ K := by
  let aR : Fin 3 → Fin 4 → ℝ := fun i j =>
    match i.val with
    | 0 => 1
    | 1 => if j.val < 2 then 1 else -1
    | _ => if j.val % 2 = 0 then 1 else -1
  let a : Fin 3 → Fin 4 → ℂ := fun i j => ((aR i j : ℝ) : ℂ)
  let x : Fin 3 → Fin 3 → ℂ := fun i k => if i = k then 1 else 0
  let y : Fin 4 → Fin 3 → ℂ := fun j k => (((aR k j / Real.sqrt 3) : ℝ) : ℂ)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have haR_sq : ∀ i : Fin 3, ∀ j : Fin 4, aR i j ^ 2 = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [aR]
  have hx : ∀ i : Fin 3, ∑ k : Fin 3, ‖x i k‖ ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_three, x]
  have hy : ∀ j : Fin 4, ∑ k : Fin 3, ‖y j k‖ ^ 2 = 1 := by
    intro j
    rw [Fin.sum_univ_three]
    have hterm : ∀ k : Fin 3, ‖y j k‖ ^ 2 = 1 / 3 := by
      intro k
      dsimp only [y]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, haR_sq k j, hsq3]
    rw [hterm 0, hterm 1, hterm 2]
    norm_num
  rcases hK 3 4 3 a x y hx hy with ⟨s, t, hs, ht, hle⟩
  have hlhs : ‖∑ i : Fin 3, ∑ j : Fin 4, a i j * ∑ k : Fin 3, starRingEnd ℂ (x i k) * y j k‖ =
      4 * Real.sqrt 3 := by
    have hinner : ∀ i : Fin 3, ∀ j : Fin 4,
        a i j * ∑ k : Fin 3, starRingEnd ℂ (x i k) * y j k =
          (((1 / Real.sqrt 3) : ℝ) : ℂ) := by
      intro i j
      have hsumk : (∑ k : Fin 3, starRingEnd ℂ (x i k) * y j k) = y j i := by
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro k _ hki
          simp [x, Ne.symm hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsumk]
      dsimp only [a, y]
      rw [← Complex.ofReal_mul]
      congr 1
      have hsq := haR_sq i j
      calc
        aR i j * (aR i j / Real.sqrt 3) = aR i j ^ 2 / Real.sqrt 3 := by ring
        _ = 1 / Real.sqrt 3 := by rw [hsq]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : (3 : ℂ) * ((4 : ℂ) * (((1 / Real.sqrt 3) : ℝ) : ℂ)) =
        (((4 * Real.sqrt 3) : ℝ) : ℂ) := by
      have hreal : (3 : ℝ) * (4 * (1 / Real.sqrt 3)) = 4 * Real.sqrt 3 := by
        have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
        field_simp [hne]
        nlinarith [hsq3]
      rw [← hreal]
      push_cast
      ring
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hrhs : ‖∑ i : Fin 3, ∑ j : Fin 4, a i j * s i * t j‖ ≤ 548 / 81 := by
    have hcomm : (∑ i : Fin 3, ∑ j : Fin 4, a i j * s i * t j) =
        ∑ j : Fin 4, (∑ i : Fin 3, a i j * s i) * t j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    rw [hcomm]
    have hstep1 : ‖∑ j : Fin 4, (∑ i : Fin 3, a i j * s i) * t j‖ ≤
        ∑ j : Fin 4, ‖∑ i : Fin 3, a i j * s i‖ := by
      calc
        ‖∑ j : Fin 4, (∑ i : Fin 3, a i j * s i) * t j‖
            ≤ ∑ j : Fin 4, ‖(∑ i : Fin 3, a i j * s i) * t j‖ := norm_sum_le _ _
        _ = ∑ j : Fin 4, ‖∑ i : Fin 3, a i j * s i‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, ht j, mul_one]
    let z1 : ℂ := starRingEnd ℂ (s 0) * s 1
    let z2 : ℂ := starRingEnd ℂ (s 0) * s 2
    have hz1 : ‖z1‖ = 1 := by rw [norm_mul, Complex.norm_conj, hs 0, hs 1, mul_one]
    have hz2 : ‖z2‖ = 1 := by rw [norm_mul, Complex.norm_conj, hs 0, hs 2, mul_one]
    have hs0_mul : starRingEnd ℂ (s 0) * s 0 = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs 0]
      norm_num
    have hshift : ∀ w : ℂ, ‖w‖ = ‖starRingEnd ℂ (s 0) * w‖ := by
      intro w
      rw [norm_mul, Complex.norm_conj, hs 0, one_mul]
    have hsum4 : (∑ j : Fin 4, ‖∑ i : Fin 3, a i j * s i‖) =
        ‖(1 : ℂ) + z1 + z2‖ + ‖(1 : ℂ) + z1 - z2‖ +
          ‖(1 : ℂ) - z1 + z2‖ + ‖(1 : ℂ) - z1 - z2‖ := by
      rw [Fin.sum_univ_four]
      have h0 : ‖∑ i : Fin 3, a i 0 * s i‖ = ‖(1 : ℂ) + z1 + z2‖ := by
        rw [hshift, Fin.sum_univ_three]
        congr 1
        simp only [a, aR, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        dsimp only [z1, z2]
        linear_combination hs0_mul
      have h1 : ‖∑ i : Fin 3, a i 1 * s i‖ = ‖(1 : ℂ) + z1 - z2‖ := by
        rw [hshift, Fin.sum_univ_three]
        congr 1
        simp only [a, aR, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        dsimp only [z1, z2]
        linear_combination hs0_mul
      have h2 : ‖∑ i : Fin 3, a i 2 * s i‖ = ‖(1 : ℂ) - z1 + z2‖ := by
        rw [hshift, Fin.sum_univ_three]
        congr 1
        simp only [a, aR, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        dsimp only [z1, z2]
        linear_combination hs0_mul
      have h3 : ‖∑ i : Fin 3, a i 3 * s i‖ = ‖(1 : ℂ) - z1 - z2‖ := by
        rw [hshift, Fin.sum_univ_three]
        congr 1
        simp only [a, aR, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        dsimp only [z1, z2]
        linear_combination hs0_mul
      rw [h0, h1, h2, h3]
    exact hstep1.trans (hsum4 ▸ complex_3x4_torus_bound z1 z2 hz1 hz2)
  rw [hlhs] at hle
  have hK_nn : 0 ≤ K := by
    by_contra hneg
    have hK_lt : K < 0 := lt_of_not_ge hneg
    have hprod_le : K * ‖∑ i : Fin 3, ∑ j : Fin 4, a i j * s i * t j‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK_lt.le (norm_nonneg _)
    linarith only [hle, hprod_le, hsqrt3_pos]
  have hle2 : 4 * Real.sqrt 3 ≤ K * (548 / 81) :=
    hle.trans (mul_le_mul_of_nonneg_left hrhs hK_nn)
  linarith only [hle2]

private lemma complex_ball_to_sphere_lift {m n d : ℕ}
    (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) :
    ∃ (X : Fin m → Fin (d + 2) → ℂ) (Y : Fin n → Fin (d + 2) → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) ∧
      (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) ∧
      (∀ i j, ∑ k, starRingEnd ℂ (X i k) * Y j k =
        ∑ k, starRingEnd ℂ (x i k) * y j k) := by
  let X : Fin m → Fin (d + 2) → ℂ := fun i k =>
    if h : (k : ℕ) < d then x i ⟨k, h⟩
    else if (k : ℕ) = d then ((Real.sqrt (1 - ∑ r, ‖x i r‖ ^ 2) : ℝ) : ℂ)
    else 0
  let Y : Fin n → Fin (d + 2) → ℂ := fun j k =>
    if h : (k : ℕ) < d then y j ⟨k, h⟩
    else if (k : ℕ) = d then 0
    else ((Real.sqrt (1 - ∑ r, ‖y j r‖ ^ 2) : ℝ) : ℂ)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, ‖X i k.castSucc.castSucc‖ ^ 2 = ‖x i k‖ ^ 2 := by
      intro k
      simp [X, k.isLt]
    have hlast1 : ‖X i (Fin.last d).castSucc‖ ^ 2 = 1 - ∑ r, ‖x i r‖ ^ 2 := by
      have h1 : ¬ (d : ℕ) < d := lt_irrefl d
      simp only [X, Fin.val_castSucc, Fin.val_last, h1, ↓reduceDIte, ↓reduceIte,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (sub_nonneg.mpr (hx i))
    have hlast2 : ‖X i (Fin.last (d + 1))‖ ^ 2 = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, ‖Y j k.castSucc.castSucc‖ ^ 2 = ‖y j k‖ ^ 2 := by
      intro k
      simp [Y, k.isLt]
    have hlast1 : ‖Y j (Fin.last d).castSucc‖ ^ 2 = 0 := by
      simp [Y]
    have hlast2 : ‖Y j (Fin.last (d + 1))‖ ^ 2 = 1 - ∑ r, ‖y j r‖ ^ 2 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      have h2 : (d + 1 : ℕ) ≠ d := by omega
      simp only [Y, Fin.val_last, h1, h2, ↓reduceDIte, ↓reduceIte,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (sub_nonneg.mpr (hy j))
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro i j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d,
        starRingEnd ℂ (X i k.castSucc.castSucc) * Y j k.castSucc.castSucc =
          starRingEnd ℂ (x i k) * y j k := by
      intro k
      simp [X, Y, k.isLt]
    have hlast1 : starRingEnd ℂ (X i (Fin.last d).castSucc) * Y j (Fin.last d).castSucc = 0 := by
      simp [X, Y]
    have hlast2 : starRingEnd ℂ (X i (Fin.last (d + 1))) * Y j (Fin.last (d + 1)) = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, Y, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring

def H1 : Prop :=
  ∃ (Φ : ℂ → ℂ) (M : ℕ) (b : Fin M → ℂ) (p q : Fin M → ℕ) (α : ℝ) (e : ℕ × ℕ → ℂ),
    (∑ r : Fin M, ‖b r‖ ≤ 1) ∧
    0 < α ∧
    Summable (fun pq => ‖e pq‖) ∧
    (10 ^ 12 : ℝ) / 1404898554746 < α - ∑' pq : ℕ × ℕ, ‖e pq‖ ∧
    (∀ (m n d : ℕ) (X : Fin m → Fin d → ℂ) (Y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℂ) (v : Fin L → Fin n → ℂ),
          (∀ ℓ, 0 ≤ w ℓ) ∧ (∑ ℓ, w ℓ = 1) ∧
          (∀ ℓ i, ‖u ℓ i‖ ≤ 1) ∧ (∀ ℓ j, ‖v ℓ j‖ ≤ 1) ∧
          ∀ i j, ‖Φ (∑ k, starRingEnd ℂ (X i k) * Y j k) -
            ∑ ℓ, ((w ℓ : ℝ) : ℂ) * u ℓ i * v ℓ j‖ ≤ ε) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      Φ (∑ r : Fin M, b r * z ^ p r * (starRingEnd ℂ z) ^ q r) =
        ((α : ℝ) : ℂ) * z + ∑' pq : ℕ × ℕ, e pq * z ^ pq.1 * (starRingEnd ℂ z) ^ pq.2)

def H2 : Prop :=
  ∀ K : ℝ, 81 * Real.sqrt 3 / 137 ≤ K → K ≤ 14 / 10 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℂ)
      (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℂ, ∀ t : Fin n → ℂ,
        (∀ i, ‖s i‖ = 1) → (∀ j, ‖t j‖ = 1) →
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ <
          ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖

theorem main : H1 → H2 → type_of% @OMA.S_aist_complex_grothendieck_constant.main := by
  intro h1 h2
  constructor
  · rcases h1 with ⟨Φ, M, b, p, q, α, e, hb, hα, he_sum, hbound, hΦ_real, hΦ_series⟩
    exact works_of_complex_kernel_bootstrap Φ M b p q hb α hα e he_sum hbound hΦ_real hΦ_series
  · intro K hKle hWorks
    have hlo : 81 * Real.sqrt 3 / 137 ≤ K := lower_bound_81_sqrt_3_div_137 K hWorks
    rcases h2 K hlo hKle with ⟨m, n, d, a, x, y, hx, hy, hwit⟩
    rcases complex_ball_to_sphere_lift x y hx hy with ⟨X, Y, hX, hY, hXY⟩
    rcases hWorks m n (d + 2) a X Y hX hY with ⟨s, t, hs, ht, hle⟩
    have hstrict := hwit s t hs ht
    simp_rw [hXY] at hle
    linarith

end OMA.R_aist_complex_grothendieck_constant_R1
