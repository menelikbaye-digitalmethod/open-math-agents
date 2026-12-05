import OMAStatements.S_mo_412631

open OMA.S_mo_412631

namespace Mo412631Proof

open scoped Classical

/-! ### Part 1: Gauss absolute value on `Polynomial K` and `RatFunc K` -/

/-- The norm on a normed field bundled as an `AbsoluteValue`. -/
noncomputable def normAbs (K : Type*) [NormedField K] : AbsoluteValue K ℝ where
  toFun x := ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

lemma isNonarchimedean_normAbs (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsNonarchimedean (normAbs K) :=
  fun x y => IsUltrametricDist.norm_add_le_max x y

/-- The Gauss absolute value `p ↦ sup_i ‖p.coeff i‖` on `Polynomial K`. -/
noncomputable def polyGaussAbs (K : Type*) [NormedField K] [IsUltrametricDist K] :
    AbsoluteValue (Polynomial K) ℝ :=
  (Polynomial.gaussNorm_isAbsoluteValue (isNonarchimedean_normAbs K) zero_lt_one).toAbsoluteValue

lemma polyGaussAbs_apply {K : Type*} [NormedField K] [IsUltrametricDist K] (p : Polynomial K) :
    polyGaussAbs K p = p.gaussNorm (normAbs K) 1 := rfl

lemma isNonarchimedean_polyGaussAbs (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsNonarchimedean (polyGaussAbs K) :=
  Polynomial.isNonarchimedean_gaussNorm (normAbs K) (isNonarchimedean_normAbs K) zero_le_one

lemma polyGaussAbs_C {K : Type*} [NormedField K] [IsUltrametricDist K] (c : K) :
    polyGaussAbs K (Polynomial.C c) = ‖c‖ := by
  simp [polyGaussAbs_apply, normAbs]

lemma polyGaussAbs_X {K : Type*} [NormedField K] [IsUltrametricDist K] :
    polyGaussAbs K (Polynomial.X : Polynomial K) = 1 := by
  rw [polyGaussAbs_apply, ← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial]
  simp [normAbs]

lemma polyGaussAbs_C_sub_X {K : Type*} [NormedField K] [IsUltrametricDist K] (x : K) :
    polyGaussAbs K (Polynomial.C x - Polynomial.X) = max ‖x‖ 1 := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    calc
      polyGaussAbs K (Polynomial.C x + -Polynomial.X)
        ≤ max (polyGaussAbs K (Polynomial.C x)) (polyGaussAbs K (-Polynomial.X)) :=
          isNonarchimedean_polyGaussAbs K _ _
      _ = max ‖x‖ 1 := by rw [polyGaussAbs_C, map_neg_eq_map, polyGaussAbs_X]
  · refine max_le ?_ ?_
    · have h0 := Polynomial.le_gaussNorm (normAbs K) (Polynomial.C x - Polynomial.X) zero_le_one 0
      simpa [polyGaussAbs_apply, normAbs] using h0
    · have h1 := Polynomial.le_gaussNorm (normAbs K) (Polynomial.C x - Polynomial.X) zero_le_one 1
      simpa [polyGaussAbs_apply, normAbs] using h1

/-- Extension of the Gauss absolute value to `RatFunc K` via `num / denom`. -/
noncomputable def ratFuncGaussAbs (K : Type*) [NormedField K] [IsUltrametricDist K] :
    AbsoluteValue (RatFunc K) ℝ where
  toFun x := polyGaussAbs K x.num / polyGaussAbs K x.denom
  nonneg' x := div_nonneg (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)
  eq_zero' x := by
    have hd : polyGaussAbs K x.denom ≠ 0 :=
      (AbsoluteValue.ne_zero_iff _).mpr (RatFunc.denom_ne_zero x)
    rw [div_eq_zero_iff]
    simp only [hd, or_false, AbsoluteValue.eq_zero]
    constructor
    · intro h
      rw [← RatFunc.num_div_denom x, h, map_zero, zero_div]
    · intro h
      subst h
      simp
  map_mul' x y := by
    have hxy := congrArg (polyGaussAbs K) (RatFunc.num_denom_mul x y)
    simp only [map_mul] at hxy
    have hdx : polyGaussAbs K x.denom ≠ 0 :=
      (AbsoluteValue.ne_zero_iff _).mpr (RatFunc.denom_ne_zero x)
    have hdy : polyGaussAbs K y.denom ≠ 0 :=
      (AbsoluteValue.ne_zero_iff _).mpr (RatFunc.denom_ne_zero y)
    have hdxy : polyGaussAbs K (x * y).denom ≠ 0 :=
      (AbsoluteValue.ne_zero_iff _).mpr (RatFunc.denom_ne_zero (x * y))
    rw [div_mul_div_comm, div_eq_div_iff hdxy (mul_ne_zero hdx hdy)]
    linarith
  add_le' x y := by
    have hadd := congrArg (polyGaussAbs K) (RatFunc.num_denom_add x y)
    simp only [map_mul] at hadd
    have hdx : 0 < polyGaussAbs K x.denom :=
      (AbsoluteValue.pos_iff _).mpr (RatFunc.denom_ne_zero x)
    have hdy : 0 < polyGaussAbs K y.denom :=
      (AbsoluteValue.pos_iff _).mpr (RatFunc.denom_ne_zero y)
    have hdxy : 0 < polyGaussAbs K (x + y).denom :=
      (AbsoluteValue.pos_iff _).mpr (RatFunc.denom_ne_zero (x + y))
    have hle1 :
        polyGaussAbs K (x.num * y.denom + x.denom * y.num) ≤
          polyGaussAbs K x.num * polyGaussAbs K y.denom +
          polyGaussAbs K x.denom * polyGaussAbs K y.num := by
      calc
        polyGaussAbs K (x.num * y.denom + x.denom * y.num)
          ≤ polyGaussAbs K (x.num * y.denom) + polyGaussAbs K (x.denom * y.num) :=
            AbsoluteValue.add_le _ _ _
        _ = polyGaussAbs K x.num * polyGaussAbs K y.denom +
            polyGaussAbs K x.denom * polyGaussAbs K y.num := by simp only [map_mul]
    have hle2 :
        polyGaussAbs K (x + y).num * (polyGaussAbs K x.denom * polyGaussAbs K y.denom) ≤
          (polyGaussAbs K x.num * polyGaussAbs K y.denom +
            polyGaussAbs K x.denom * polyGaussAbs K y.num) * polyGaussAbs K (x + y).denom := by
      rw [hadd]
      exact mul_le_mul_of_nonneg_right hle1 (le_of_lt hdxy)
    have hpos : 0 < polyGaussAbs K (x + y).denom * (polyGaussAbs K x.denom * polyGaussAbs K y.denom) :=
      mul_pos hdxy (mul_pos hdx hdy)
    rw [div_add_div _ _ (ne_of_gt hdx) (ne_of_gt hdy),
        div_le_div_iff₀ hdxy (mul_pos hdx hdy)]
    linarith

lemma ratFuncGaussAbs_algebraMap_poly {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : Polynomial K) :
    ratFuncGaussAbs K (algebraMap (Polynomial K) (RatFunc K) p) = polyGaussAbs K p := by
  change polyGaussAbs K (algebraMap (Polynomial K) (RatFunc K) p).num /
      polyGaussAbs K (algebraMap (Polynomial K) (RatFunc K) p).denom = polyGaussAbs K p
  have h1 : (algebraMap (Polynomial K) (RatFunc K) p).num * 1 =
      p * (algebraMap (Polynomial K) (RatFunc K) p).denom := by
    rw [RatFunc.num_mul_eq_mul_denom_iff one_ne_zero, map_one, div_one]
  have h2 := congrArg (polyGaussAbs K) h1
  simp only [map_mul, mul_one] at h2
  have hd : polyGaussAbs K (algebraMap (Polynomial K) (RatFunc K) p).denom ≠ 0 :=
    (AbsoluteValue.ne_zero_iff _).mpr (RatFunc.denom_ne_zero _)
  rw [h2, mul_div_cancel_right₀ _ hd]

lemma ratFuncGaussAbs_algebraMap {K : Type*} [NormedField K] [IsUltrametricDist K] (c : K) :
    ratFuncGaussAbs K (algebraMap K (RatFunc K) c) = ‖c‖ := by
  have h : algebraMap K (RatFunc K) c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq]
  rw [h, ratFuncGaussAbs_algebraMap_poly, polyGaussAbs_C]

lemma ratFuncGaussAbs_sub_X {K : Type*} [NormedField K] [IsUltrametricDist K] (x : K) :
    ratFuncGaussAbs K (algebraMap K (RatFunc K) x - RatFunc.X) = max ‖x‖ 1 := by
  have h : algebraMap K (RatFunc K) x - RatFunc.X =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C x - Polynomial.X) := by
    rw [map_sub, IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
        Polynomial.algebraMap_eq]
    rfl
  rw [h, ratFuncGaussAbs_algebraMap_poly, polyGaussAbs_C_sub_X]

/-! ### Part 2: General counterexample via completion of `WithAbs (ratFuncGaussAbs K)` -/

lemma hasSum_geometric_normedField {A : Type*} [NormedField A] [CompleteSpace A]
    {z : A} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := by
  have hsum : Summable (fun n : ℕ => z ^ n) := by
    refine Summable.of_norm ?_
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  obtain ⟨s, hs⟩ := hsum
  have hshift : HasSum (fun n : ℕ => z ^ (n + 1)) (z * s) := by
    simpa only [pow_succ'] using hs.mul_left z
  have hsplit : HasSum (fun n : ℕ => z ^ (n + 1)) (s - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  have hmul : (1 - z) * s = 1 := by
    have heq : z * s = s - 1 := hshift.unique hsplit
    calc
      (1 - z) * s = s - z * s := by ring
      _ = s - (s - 1) := by rw [heq]
      _ = 1 := by ring
  have h1z : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  have hs_eq : s = (1 - z)⁻¹ := by
    rw [← inv_mul_cancel_left₀ h1z s, hmul, mul_one]
  rwa [← hs_eq]

theorem counterexample_of_ultrametric (K : Type) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] :
    HasEmptySpectrumCounterexample K := by
  let v := ratFuncGaussAbs K
  let _ : NormedAlgebra K (WithAbs v) :=
    { norm_smul_le := fun c y => by
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
        have hsmul : (c • y).ofAbs = algebraMap K (RatFunc K) c * y.ofAbs := by
          rw [← Algebra.smul_def]; rfl
        rw [hsmul, map_mul, ratFuncGaussAbs_algebraMap] }
  let A := UniformSpace.Completion (WithAbs v)
  let _ : IsUltrametricDist A := IsUltrametricDist.of_normedAlgebra K
  let a : A := ((WithAbs.toAbs v RatFunc.X : WithAbs v) : A)
  let R : K → A := fun x => (algebraMap K A x - a)⁻¹
  have hnorm_sub : ∀ x : K, ‖algebraMap K A x - a‖ = max ‖x‖ 1 := by
    intro x
    have halg : algebraMap K A x =
        ((WithAbs.toAbs v (algebraMap K (RatFunc K) x) : WithAbs v) : A) := by
      rw [Algebra.algebraMap_eq_smul_one]
      change x • ((1 : WithAbs v) : A) = _
      rw [← UniformSpace.Completion.coe_smul]
      congr 1
      apply WithAbs.ofAbs_injective
      change x • (1 : RatFunc K) = algebraMap K (RatFunc K) x
      rw [Algebra.smul_def, mul_one]
    rw [halg]
    change ‖((WithAbs.toAbs v (algebraMap K (RatFunc K) x) : WithAbs v) : A) -
      ((WithAbs.toAbs v RatFunc.X : WithAbs v) : A)‖ = max ‖x‖ 1
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
        ← WithAbs.toAbs_sub, WithAbs.norm_toAbs_eq]
    exact ratFuncGaussAbs_sub_X x
  have hne : ∀ x : K, algebraMap K A x - a ≠ 0 := by
    intro x hc
    have h0 : ‖algebraMap K A x - a‖ = 0 := by rw [hc, norm_zero]
    rw [hnorm_sub x] at h0
    linarith [le_max_right ‖x‖ (1 : ℝ)]
  have hnorm_R : ∀ x : K, ‖R x‖ = (max ‖x‖ 1)⁻¹ := by
    intro x
    simp only [R, norm_inv, hnorm_sub]
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    a, R, ?_, ?_, hnorm_R, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact IsUnit.mk0 _ (hne x)
  · intro x
    exact mul_inv_cancel₀ (hne x)
  · intro x
    rw [hnorm_R x]
    exact inv_le_one_of_one_le₀ (le_max_right ‖x‖ 1)
  · have htend : Filter.Tendsto (fun r : ℝ => (max r 1)⁻¹) Filter.atTop (nhds 0) := by
      have hmax : Filter.Tendsto (fun r : ℝ => max r 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun r => le_max_left r 1) Filter.tendsto_id
      exact tendsto_inv_atTop_zero.comp hmax
    have hcomp := htend.comp (Filter.tendsto_comap (f := (norm : K → ℝ)))
    simpa only [Function.comp_def, hnorm_R] using hcomp
  · intro h0
    have := hnorm_R 0
    rw [h0, norm_zero, norm_zero, max_eq_right zero_le_one, inv_one] at this
    exact zero_ne_one this
  · intro x₀ x hlt
    let z : A := -((x - x₀) • R x₀)
    have hz : ‖z‖ < 1 := by
      have hmax_pos : 0 < max ‖x₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      calc
        ‖z‖ = ‖(x - x₀) • R x₀‖ := norm_neg _
        _ = ‖x - x₀‖ * ‖R x₀‖ := norm_smul _ _
        _ = ‖x - x₀‖ * (max ‖x₀‖ 1)⁻¹ := by rw [hnorm_R]
        _ = ‖x - x₀‖ / max ‖x₀‖ 1 := by rw [div_eq_mul_inv]
        _ < 1 := (div_lt_one hmax_pos).mpr hlt
    have hgeom : HasSum (fun n : ℕ => z ^ n * R x₀) ((1 - z)⁻¹ * R x₀) :=
      (hasSum_geometric_normedField hz).mul_right (R x₀)
    have hterm : ∀ n : ℕ, z ^ n * R x₀ = ((-1 : K) ^ n * (x - x₀) ^ n) • (R x₀) ^ (n + 1) := by
      intro n
      have hz_eq : z = (-(x - x₀)) • R x₀ := (neg_smul (x - x₀) (R x₀)).symm
      rw [hz_eq, smul_pow, smul_mul_assoc, ← pow_succ, neg_eq_neg_one_mul, mul_pow]
    have hsum_eq : (1 - z)⁻¹ * R x₀ = R x := by
      have h1z : 1 - z = (algebraMap K A x - a) * R x₀ := by
        simp only [z, sub_neg_eq_add, Algebra.smul_def, R]
        have h0 := mul_inv_cancel₀ (hne x₀)
        calc
          1 + algebraMap K A (x - x₀) * (algebraMap K A x₀ - a)⁻¹
            = (algebraMap K A x₀ - a) * (algebraMap K A x₀ - a)⁻¹ +
              (algebraMap K A x - algebraMap K A x₀) * (algebraMap K A x₀ - a)⁻¹ := by
              rw [h0, map_sub]
          _ = (algebraMap K A x - a) * (algebraMap K A x₀ - a)⁻¹ := by ring
      have hR0_ne : R x₀ ≠ 0 := inv_ne_zero (hne x₀)
      rw [h1z, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hR0_ne, one_mul]
    simpa only [hterm, hsum_eq] using hgeom

/-! ### Part 3: Ultrametricity and completeness of `ComplexHahn` -/

lemma dist_complexHahn (x y : ComplexHahn) : dist x y = ‖x - y‖ := by
  change hahnAbs (-x.ofAbs + y.ofAbs) = hahnAbs (x.ofAbs - y.ofAbs)
  have h : -x.ofAbs + y.ofAbs = -(x.ofAbs - y.ofAbs) := by abel
  rw [h, map_neg_eq_map]

lemma isUltrametricDist_complexHahn : IsUltrametricDist ComplexHahn := by
  refine ⟨fun x y z => ?_⟩
  rw [dist_complexHahn, dist_complexHahn, dist_complexHahn]
  change hahnAbs (x.ofAbs - z.ofAbs) ≤ max (hahnAbs (x.ofAbs - y.ofAbs)) (hahnAbs (y.ofAbs - z.ofAbs))
  have hsub : x.ofAbs - z.ofAbs = (x.ofAbs - y.ofAbs) + (y.ofAbs - z.ofAbs) := by abel
  rw [hsub]
  set f := x.ofAbs - y.ofAbs
  set g := y.ofAbs - z.ofAbs
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hfg : f + g = 0
  · simp only [hfg, map_zero]
    exact le_trans (AbsoluteValue.nonneg _ _) (le_max_left _ _)
  change (if f + g = 0 then 0 else Real.exp (-(f + g).order)) ≤
    max (if f = 0 then 0 else Real.exp (-f.order)) (if g = 0 then 0 else Real.exp (-g.order))
  rw [if_neg hfg, if_neg hf, if_neg hg]
  have hmin : min f.order g.order ≤ (f + g).order := HahnSeries.min_order_le_order_add hfg
  rcases le_total f.order g.order with h | h
  · rw [min_eq_left h] at hmin
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hmin)) (le_max_left _ _)
  · rw [min_eq_right h] at hmin
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hmin)) (le_max_right _ _)

lemma exists_norm_gt_one_complexHahn : ∃ x : ComplexHahn, 1 < ‖x‖ := by
  refine ⟨WithAbs.toAbs hahnAbs (HahnSeries.single (-1 : ℝ) (1 : ℂ)), ?_⟩
  rw [WithAbs.norm_toAbs_eq]
  have hne : HahnSeries.single (-1 : ℝ) (1 : ℂ) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  change (1 : ℝ) < if HahnSeries.single (-1 : ℝ) (1 : ℂ) = 0 then 0
    else Real.exp (-(HahnSeries.single (-1 : ℝ) (1 : ℂ)).order)
  rw [if_neg hne, HahnSeries.order_single one_ne_zero, neg_neg]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

lemma coeff_eq_of_norm_sub_lt {x y : ComplexHahn} {M : ℝ} (h : ‖x - y‖ < Real.exp (-M))
    {r : ℝ} (hr : r ≤ M) :
    x.ofAbs.coeff r = y.ofAbs.coeff r := by
  by_contra hne
  have hsub_coeff : (x.ofAbs - y.ofAbs).coeff r ≠ 0 := by
    rw [HahnSeries.coeff_sub]
    exact sub_ne_zero.mpr hne
  have hsub_ne : x.ofAbs - y.ofAbs ≠ 0 := by
    intro hc; rw [hc, HahnSeries.coeff_zero] at hsub_coeff; exact hsub_coeff rfl
  have hord : (x.ofAbs - y.ofAbs).order ≤ r := HahnSeries.order_le_of_coeff_ne_zero hsub_coeff
  have hnorm : ‖x - y‖ = Real.exp (-(x.ofAbs - y.ofAbs).order) := by
    rw [WithAbs.norm_eq_apply_ofAbs]
    change (if x.ofAbs - y.ofAbs = 0 then 0 else Real.exp (-(x.ofAbs - y.ofAbs).order)) = _
    rw [if_neg hsub_ne]
  have hge : Real.exp (-M) ≤ ‖x - y‖ := by
    rw [hnorm]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_trans hord hr))
  exact not_lt_of_ge hge h

lemma completeSpace_complexHahn : CompleteSpace ComplexHahn := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hmod : ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < Real.exp (-M) := by
    intro M
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.exp (-M)) (Real.exp_pos (-M))
    exact ⟨N, fun m hm n hn => by rw [← dist_complexHahn]; exact hN m hm n hn⟩
  choose N hN using hmod
  let c : ℝ → ℂ := fun r => (u (N r)).ofAbs.coeff r
  have hstab : ∀ M : ℝ, ∀ n ≥ N M, ∀ r ≤ M, c r = (u n).ofAbs.coeff r := by
    intro M n hn r hr
    let k := max (N r) n
    have h1 : (u (N r)).ofAbs.coeff r = (u k).ofAbs.coeff r :=
      coeff_eq_of_norm_sub_lt (hN r (N r) (le_refl _) k (le_max_left _ _)) (le_refl r)
    have h2 : (u k).ofAbs.coeff r = (u n).ofAbs.coeff r :=
      coeff_eq_of_norm_sub_lt (hN M k (le_trans hn (le_max_right _ _)) n hn) hr
    exact h1.trans h2
  have hwf : c.support.IsWF := by
    rw [Set.IsWF, Set.WellFoundedOn, WellFounded.wellFounded_iff_has_min]
    intro S hS
    obtain ⟨⟨x, hxS⟩, hmem⟩ := hS
    let T : Set ℝ := {r : ℝ | r ≤ x ∧ ∃ hr : r ∈ c.support, (⟨r, hr⟩ : c.support) ∈ S}
    have hT_sub : T ⊆ (u (N x)).ofAbs.support := by
      intro r ⟨hrx, hrc, _⟩
      show (u (N x)).ofAbs.coeff r ≠ 0
      rw [← hstab x (N x) (le_refl _) r hrx]
      exact hrc
    have hT_wf : T.IsWF := (u (N x)).ofAbs.isWF_support.mono hT_sub
    have hT_ne : T.Nonempty := ⟨x, le_refl x, hxS, hmem⟩
    let m := hT_wf.min hT_ne
    have hmT : m ∈ T := hT_wf.min_mem hT_ne
    rcases hmT with ⟨hmx, hmc, hmS⟩
    refine ⟨⟨m, hmc⟩, hmS, ?_⟩
    intro ⟨y, hyc⟩ hyS hlt
    change y < m at hlt
    have hyx : y ≤ x := le_trans (le_of_lt hlt) hmx
    have hyT : y ∈ T := ⟨hyx, hyc, hyS⟩
    exact not_lt_of_ge (hT_wf.min_le hT_ne hyT) hlt
  let L : ComplexHahn := WithAbs.toAbs hahnAbs ⟨c, hwf.isPWO⟩
  refine ⟨L, Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  let M : ℝ := -Real.log (ε / 2)
  have hM : Real.exp (-M) = ε / 2 := by
    simp only [M, neg_neg]
    exact Real.exp_log (half_pos hε)
  refine ⟨N M, fun n hn => ?_⟩
  rw [dist_complexHahn]
  by_cases heq : u n = L
  · rw [heq, sub_self, WithAbs.norm_eq_apply_ofAbs]; simp [hε]
  · have hsub_ne : (u n).ofAbs - L.ofAbs ≠ 0 := by
      intro hc
      exact heq (WithAbs.ofAbs_injective hahnAbs (sub_eq_zero.mp hc))
    have hord : M < ((u n).ofAbs - L.ofAbs).order := by
      by_contra hle
      push Not at hle
      have hcoeff : ((u n).ofAbs - L.ofAbs).coeff ((u n).ofAbs - L.ofAbs).order = 0 := by
        rw [HahnSeries.coeff_sub]
        have hEq := hstab M n hn _ hle
        change (u n).ofAbs.coeff _ - c _ = 0
        rw [hEq, sub_self]
      have hmem : ((u n).ofAbs - L.ofAbs).order ∈ ((u n).ofAbs - L.ofAbs).support := by
        rw [HahnSeries.order_of_ne hsub_ne]
        exact ((u n).ofAbs - L.ofAbs).isWF_support.min_mem
          (HahnSeries.support_nonempty_iff.mpr hsub_ne)
      exact hmem hcoeff
    have hnorm : ‖u n - L‖ = Real.exp (-((u n).ofAbs - L.ofAbs).order) := by
      rw [WithAbs.norm_eq_apply_ofAbs]
      change (if (u n).ofAbs - L.ofAbs = 0 then 0
        else Real.exp (-((u n).ofAbs - L.ofAbs).order)) = _
      rw [if_neg hsub_ne]
    rw [hnorm]
    have h1 : Real.exp (-((u n).ofAbs - L.ofAbs).order) < Real.exp (-M) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hord)
    linarith

end Mo412631Proof

theorem OMA.solution : type_of% @OMA.S_mo_412631.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _
    exact Mo412631Proof.counterexample_of_ultrametric K
  · let _ : CompleteSpace ComplexHahn := Mo412631Proof.completeSpace_complexHahn
    let _ : IsUltrametricDist ComplexHahn := Mo412631Proof.isUltrametricDist_complexHahn
    exact ⟨inferInstance, inferInstance, Mo412631Proof.exists_norm_gt_one_complexHahn,
      Mo412631Proof.counterexample_of_ultrametric ComplexHahn⟩
