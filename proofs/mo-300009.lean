import OMAStatements.S_mo_300009

/-!
# Counterexample to MathOverflow 300009

For any prime `p`, let `F := PadicAlgCl p` and equip `RatFunc F` with the Gauss valuation `v`
with parameter `c := (p : ℝ) ^ (-Real.sqrt 2 / 2)`. Let `K := Valuation.Completion v`.
Since `Real.sqrt 2` is irrational, `|Fˣ| ∩ c ^ ℤ = {1}`, so the residue field of `O_K` is
perfect of characteristic `p`, `O_K` is `p`-adically complete and `p`-torsionfree of rank 1, and
`K` contains all `p`-power roots of unity and compatible `p`-power roots of `p`. However, `K` is
not perfectoid: `X` (and `u * X` for suitable `u ∈ F`) has norm avoiding `|Fˣ| * c ^ (p * ℤ)` and
exceeding `‖p‖` (or `‖ϖ ^ p‖`), so Frobenius fails to be surjective on `O_K ⧸ p O_K` and on
`O_K ⧸ ϖ ^ p O_K`.
-/

namespace OMA.P300009

open Polynomial Valuation
open scoped NNReal

section Construction

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def q0 : ℝ := (p : ℝ) ^ (-Real.sqrt 2 / 2)

lemma q1 : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr hp.1.one_lt

lemma q2 : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (q1 p)

lemma q3 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

lemma q4 : 0 < q0 p := by
  rw [q0]
  exact Real.rpow_pos_of_pos (q2 p) _

lemma q5 : q0 p < 1 := by
  rw [q0]
  have ⟨_, _⟩ := q3
  have hexp : -Real.sqrt 2 / 2 < 0 := by linarith
  calc
    (p : ℝ) ^ (-Real.sqrt 2 / 2) < (p : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (q1 p) hexp
    _ = 1 := Real.rpow_zero _

lemma p_inv_lt_cParam : (p : ℝ)⁻¹ < q0 p := by
  rw [q0]
  have ⟨_, _⟩ := q3
  have hexp : (-1 : ℝ) < -Real.sqrt 2 / 2 := by linarith
  calc
    (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ < (p : ℝ) ^ (-Real.sqrt 2 / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (q1 p) hexp

noncomputable def q7 : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := norm
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le
  map_mul' := norm_mul

noncomputable def q8 : AbsoluteValue (PadicAlgCl p)[X] ℝ where
  toFun := Polynomial.gaussNorm (q7 p) (q0 p)
  nonneg' g := Polynomial.gaussNorm_nonneg (v := q7 p) (c := q0 p) (p := g)
    (q4 p).le
  eq_zero' g :=
    Polynomial.gaussNorm_eq_zero_iff (v := q7 p) (c := q0 p) (p := g)
      (fun _ hx => (AbsoluteValue.eq_zero _).mp hx) (q4 p)
  add_le' f g := by
    have hna : IsNonarchimedean (q7 p) := PadicAlgCl.isNonarchimedean p
    have h := Polynomial.isNonarchimedean_gaussNorm (q7 p) hna (q4 p).le f g
    exact le_trans h (max_le_add_of_nonneg
      (Polynomial.gaussNorm_nonneg (v := q7 p) (c := q0 p) (p := f)
        (q4 p).le)
      (Polynomial.gaussNorm_nonneg (v := q7 p) (c := q0 p) (p := g)
        (q4 p).le))
  map_mul' f g :=
    Polynomial.gaussNorm_mul (PadicAlgCl.isNonarchimedean p) (q4 p) f g

lemma q9 : IsNonarchimedean (q8 p) :=
  Polynomial.isNonarchimedean_gaussNorm (q7 p) (PadicAlgCl.isNonarchimedean p)
    (q4 p).le

lemma q10 (g : (PadicAlgCl p)[X]) :
    q8 p g = g.gaussNorm (q7 p) (q0 p) := rfl

lemma q11 {g : (PadicAlgCl p)[X]} (hg : g ≠ 0) :
    0 < g.gaussNorm (q7 p) (q0 p) :=
  (q8 p).pos hg

noncomputable def q12 : (PadicAlgCl p)[X] →*₀ ℝ≥0 where
  toFun g := ⟨q8 p g, (q8 p).nonneg g⟩
  map_zero' := by ext; change q8 p 0 = 0; simp
  map_one' := by
    ext
    change q8 p 1 = 1
    rw [q10, ← Polynomial.C_1, Polynomial.gaussNorm_C]
    simp [q7]
  map_mul' f g := by ext; exact (q8 p).map_mul f g

lemma q13 :
    nonZeroDivisors (PadicAlgCl p)[X] ≤ (nonZeroDivisors ℝ≥0).comap (q12 p) := by
  intro g hg
  change q12 p g ∈ nonZeroDivisors ℝ≥0
  rw [mem_nonZeroDivisors_iff_ne_zero] at hg ⊢
  intro h0
  apply hg
  rw [← (q8 p).eq_zero]
  exact congrArg Subtype.val h0

noncomputable def q14 : RatFunc (PadicAlgCl p) →*₀ ℝ≥0 :=
  RatFunc.liftMonoidWithZeroHom (q12 p) (q13 p)

lemma q15 (f : (PadicAlgCl p)[X]) {g : (PadicAlgCl p)[X]} (_hg : g ≠ 0) :
    q14 p (algebraMap _ _ f / algebraMap _ _ g) = q12 p f / q12 p g := by
  rw [q14, RatFunc.liftMonoidWithZeroHom_apply_div]

lemma q16 (x y : RatFunc (PadicAlgCl p)) :
    q14 p (x + y) ≤ max (q14 p x) (q14 p y) := by
  induction x using RatFunc.induction_on with
  | f f₁ g₁ hg₁ =>
    induction y using RatFunc.induction_on with
    | f f₂ g₂ hg₂ =>
      have hg₁' : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g₁ ≠ 0 :=
        RatFunc.algebraMap_ne_zero hg₁
      have hg₂' : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero hg₂
      have hg₁₂ : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
      have hadd :
          algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) f₁ / algebraMap _ _ g₁ +
            algebraMap _ _ f₂ / algebraMap _ _ g₂ =
          algebraMap _ _ (f₁ * g₂ + g₁ * f₂) / algebraMap _ _ (g₁ * g₂) := by
        rw [div_add_div _ _ hg₁' hg₂', ← map_mul, ← map_mul, ← map_mul, ← map_add]
      rw [hadd, q15 p _ hg₁₂, q15 p _ hg₁, q15 p _ hg₂]
      rw [← NNReal.coe_le_coe, NNReal.coe_max]
      have hpg₁ : 0 < q8 p g₁ := (q8 p).pos hg₁
      have hpg₂ : 0 < q8 p g₂ := (q8 p).pos hg₂
      have hpg₁₂ : 0 < q8 p (g₁ * g₂) := (q8 p).pos hg₁₂
      change q8 p (f₁ * g₂ + g₁ * f₂) / q8 p (g₁ * g₂) ≤
        max (q8 p f₁ / q8 p g₁) (q8 p f₂ / q8 p g₂)
      rw [div_le_iff₀ hpg₁₂, max_mul_of_nonneg _ _ hpg₁₂.le, (q8 p).map_mul g₁ g₂]
      have h1 : q8 p f₁ / q8 p g₁ * (q8 p g₁ * q8 p g₂) =
          q8 p (f₁ * g₂) := by
        rw [(q8 p).map_mul]
        field_simp [hpg₁.ne']
      have h2 : q8 p f₂ / q8 p g₂ * (q8 p g₁ * q8 p g₂) =
          q8 p (g₁ * f₂) := by
        rw [(q8 p).map_mul]
        field_simp [hpg₂.ne']
      rw [h1, h2]
      exact q9 p (f₁ * g₂) (g₁ * f₂)

noncomputable def q17 : Valuation (RatFunc (PadicAlgCl p)) ℝ≥0 where
  toFun := q14 p
  map_zero' := (q14 p).map_zero
  map_one' := (q14 p).map_one
  map_mul' := (q14 p).map_mul
  map_add_le_max' := q16 p

abbrev q18 := Valuation.Completion (q17 p)

noncomputable def q19 : PadicAlgCl p →+* q18 p :=
  (UniformSpace.Completion.coeRingHom).comp <|
    (WithVal.equiv (q17 p)).symm.toRingHom.comp
      (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))

lemma q20 (g : (PadicAlgCl p)[X]) :
    (q17 p (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g) : ℝ) =
      g.gaussNorm (q7 p) (q0 p) := by
  have h1 : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g =
      algebraMap _ _ g / algebraMap _ _ (1 : (PadicAlgCl p)[X]) := by
    rw [map_one, div_one]
  rw [h1]
  change (q14 p (algebraMap _ _ g / algebraMap _ _ 1) : ℝ) = _
  rw [q15 p g one_ne_zero, NNReal.coe_div]
  change (q8 p g : ℝ) / (q8 p 1 : ℝ) = _
  rw [q10, q10, ← Polynomial.C_1, Polynomial.gaussNorm_C]
  simp [q7]

lemma q21 (u : PadicAlgCl p) :
    ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) (q19 p u) : ℝ≥0) : ℝ) = ‖u‖ := by
  have hcoe : q19 p u =
      ((WithVal.toVal (q17 p)
        (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : q18 p) := rfl
  have hval : Valued.v (R := q18 p) (Γ₀ := ℝ≥0) (q19 p u) =
      Valued.v (WithVal.toVal (q17 p)
        (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) := by
    rw [hcoe]
    exact Valued.valuedCompletion_apply _
  rw [hval, WithVal.valued_toVal]
  change (q17 p
    (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) (Polynomial.C u)) : ℝ) = ‖u‖
  rw [q20, Polynomial.gaussNorm_C]
  rfl

noncomputable instance instRankOneK : Valuation.RankOne (Valued.v : Valuation (q18 p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨q19 p (p : PadicAlgCl p), ?_, ?_⟩
    · intro h0
      have h : ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) (q19 p (p : PadicAlgCl p)) : ℝ≥0) : ℝ) = 0 :=
        congrArg NNReal.toReal h0
      rw [q21, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
        PadicAlgCl.norm_extends, Padic.norm_p] at h
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (q2 p)
      linarith
    · intro h1
      have h : ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) (q19 p (p : PadicAlgCl p)) : ℝ≥0) : ℝ) = 1 :=
        congrArg NNReal.toReal h1
      rw [q21, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
        PadicAlgCl.norm_extends, Padic.norm_p] at h
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (q1 p)
      linarith

noncomputable abbrev q23 : NormedField (q18 p) :=
  Valued.toNormedField (q18 p) ℝ≥0

lemma q24 (x : q18 p) :
    (q23 p).norm x = ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ) := by
  change (Valued.v (R := q18 p) (Γ₀ := ℝ≥0)).norm x =
    ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ)
  rw [Valuation.norm_def]
  change ((MonoidWithZeroHom.ValueGroup₀.embedding
    ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0)).restrict x) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]

noncomputable instance q25 :
    NontriviallyNormedField (q18 p) :=
  { Valued.toNormedField (q18 p) ℝ≥0 with
    non_trivial := by
      refine ⟨(q19 p (p : PadicAlgCl p))⁻¹, ?_⟩
      change 1 < (q23 p).norm (q19 p (p : PadicAlgCl p))⁻¹
      rw [@norm_inv _ (q23 p).toNormedDivisionRing, q24, q21,
        ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p,
        inv_inv]
      exact q1 p }

noncomputable abbrev OK : ValuationSubring (q18 p) :=
  (NormedField.valuation (K := q18 p)).valuationSubring

lemma q27 (x : q18 p) :
    ‖x‖ = ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ) :=
  q24 p x

instance q28 : IsUltrametricDist (q18 p) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  rw [q27, q27, q27]
  exact_mod_cast (Valued.v (R := q18 p) (Γ₀ := ℝ≥0)).map_add_le_max' x y

lemma q29 : CompleteSpace (q18 p) :=
  UniformSpace.Completion.completeSpace (WithVal (q17 p))

noncomputable instance q30 : Algebra ℚ_[p] (q18 p) :=
  RingHom.toAlgebra ((q19 p).comp (algebraMap ℚ_[p] (PadicAlgCl p)))

lemma q31 (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (q18 p) x‖ = ‖x‖ := by
  rw [q27]
  change ((Valued.v (R := q18 p) (Γ₀ := ℝ≥0)
    (q19 p (algebraMap ℚ_[p] (PadicAlgCl p) x)) : ℝ≥0) : ℝ) = ‖x‖
  rw [q21, PadicAlgCl.norm_extends]

end Construction

section ValueGroupAndResidueField

variable (p : ℕ) [hp : Fact p.Prime]

lemma q32 {u : PadicAlgCl p} (hu : u ≠ 0) :
    ∃ q : ℚ, ‖u‖ = (p : ℝ) ^ (q : ℝ) := by
  have hspec : ‖u‖ = spectralNorm ℚ_[p] (PadicAlgCl p) u := rfl
  rw [hspec, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  set m := minpoly ℚ_[p] u
  have hm_irred : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral u)
  have ha0 : m.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ m := Polynomial.X_dvd_iff.mpr h0
    rcases hX with ⟨q, hq⟩
    rcases hm_irred.isUnit_or_isUnit hq with hunitX | hunitq
    · exact Polynomial.not_isUnit_X hunitX
    · have hzero : Polynomial.aeval u m = 0 := minpoly.aeval ℚ_[p] u
      rw [hq, map_mul, Polynomial.aeval_X] at hzero
      have hq_ne : Polynomial.aeval u q ≠ 0 :=
        (hunitq.map (Polynomial.aeval u).toRingHom).ne_zero
      exact hu (mul_eq_zero.mp hzero |>.resolve_right hq_ne)
  rw [Padic.norm_eq_zpow_neg_valuation ha0]
  refine ⟨(-(m.coeff 0).valuation : ℚ) / (m.natDegree : ℚ), ?_⟩
  rw [← Real.rpow_intCast (p : ℝ) (-(m.coeff 0).valuation),
    ← Real.rpow_mul (q2 p).le]
  congr 1
  push_cast
  ring

lemma q33 {x : RatFunc (PadicAlgCl p)} (hx : x ≠ 0) :
    ∃ (u : PadicAlgCl p) (m : ℤ), u ≠ 0 ∧ (q17 p x : ℝ) = ‖u‖ * q0 p ^ m := by
  have hf_ne : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hg_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨i₀, hi₀⟩ := Polynomial.exists_eq_gaussNorm (q7 p) (q0 p) x.num
  obtain ⟨j₀, hj₀⟩ := Polynomial.exists_eq_gaussNorm (q7 p) (q0 p) x.denom
  have hfi : x.num.coeff i₀ ≠ 0 := by
    intro h0
    have hpos : 0 < x.num.gaussNorm (q7 p) (q0 p) := q11 p hf_ne
    change x.num.gaussNorm (q7 p) (q0 p) =
        ‖x.num.coeff i₀‖ * q0 p ^ i₀ at hi₀
    rw [h0, norm_zero, zero_mul] at hi₀
    linarith
  have hgj : x.denom.coeff j₀ ≠ 0 := by
    intro h0
    have hpos : 0 < x.denom.gaussNorm (q7 p) (q0 p) := q11 p hg_ne
    change x.denom.gaussNorm (q7 p) (q0 p) =
        ‖x.denom.coeff j₀‖ * q0 p ^ j₀ at hj₀
    rw [h0, norm_zero, zero_mul] at hj₀
    linarith
  refine ⟨x.num.coeff i₀ / x.denom.coeff j₀, (i₀ : ℤ) - (j₀ : ℤ), div_ne_zero hfi hgj, ?_⟩
  have hrat : x = algebraMap _ _ x.num / algebraMap _ _ x.denom := (RatFunc.num_div_denom x).symm
  conv_lhs => rw [hrat]
  change (q14 p (algebraMap _ _ x.num / algebraMap _ _ x.denom) : ℝ) = _
  rw [q15 p x.num hg_ne, NNReal.coe_div]
  change (q8 p x.num : ℝ) / (q8 p x.denom : ℝ) = _
  rw [q10, q10, hi₀, hj₀, norm_div]
  change (‖x.num.coeff i₀‖ * q0 p ^ i₀) / (‖x.denom.coeff j₀‖ * q0 p ^ j₀) =
    (‖x.num.coeff i₀‖ / ‖x.denom.coeff j₀‖) * q0 p ^ ((i₀ : ℤ) - (j₀ : ℤ))
  rw [zpow_sub₀ (q4 p).ne', zpow_natCast, zpow_natCast]
  ring

lemma q34 (y : q18 p) {r : ℝ} (hr : 0 < r) :
    ∃ x : WithVal (q17 p), ‖(x : q18 p) - y‖ < r := by
  have hd : DenseRange ((↑) : WithVal (q17 p) → q18 p) :=
    UniformSpace.Completion.denseRange_coe
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hd y r hr
  exact ⟨x, by simpa [dist_eq_norm, norm_sub_rev] using hx⟩

lemma q35 {y : q18 p} (hy : y ≠ 0) :
    ∃ (u : PadicAlgCl p) (m : ℤ), u ≠ 0 ∧ ‖y‖ = ‖u‖ * q0 p ^ m := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨x, hx⟩ := q34 p y hy_pos
  have hx_ne_norm : ‖(x : q18 p)‖ = ‖y‖ := by
    have hneq : ‖(x : q18 p) - y‖ ≠ ‖y‖ := hx.ne
    have htri : ‖(x : q18 p)‖ = max ‖(x : q18 p) - y‖ ‖y‖ := by
      have hadd : (x : q18 p) = ((x : q18 p) - y) + y := by ring
      nth_rw 1 [hadd]
      exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq
    rw [htri, max_eq_right hx.le]
  have hx0 : x.ofVal ≠ 0 := by
    intro h0
    have h0' : x = 0 := (WithVal.equiv (q17 p)).injective h0
    rw [h0', UniformSpace.Completion.coe_zero, norm_zero] at hx_ne_norm
    linarith
  obtain ⟨u, m, hu, hval⟩ := q33 p hx0
  refine ⟨u, m, hu, ?_⟩
  rw [← hx_ne_norm, q27,
    Valued.valuedCompletion_apply (K := WithVal (q17 p)) (Γ₀ := ℝ≥0) x,
    ← WithVal.apply_ofVal (v := q17 p) x]
  exact hval

lemma q36 {y : q18 p} (hy : y ≠ 0) :
    ∃ (q : ℚ) (m : ℤ), ‖y‖ = (p : ℝ) ^ (q : ℝ) * q0 p ^ m := by
  obtain ⟨u, m, hu, hnorm⟩ := q35 p hy
  obtain ⟨q, hq⟩ := q32 p hu
  exact ⟨q, m, by rw [hnorm, hq]⟩

lemma q37 {q : ℚ} {m : ℤ}
    (h : (p : ℝ) ^ (q : ℝ) * q0 p ^ m = 1) : q = 0 ∧ m = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := q2 p
  have hp_gt : (1 : ℝ) < (p : ℝ) := q1 p
  have hpow : (p : ℝ) ^ ((q : ℝ) + (-Real.sqrt 2 / 2) * (m : ℝ)) = (p : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_intCast, Real.rpow_zero]
    exact h
  have hexp : (q : ℝ) + (-Real.sqrt 2 / 2) * (m : ℝ) = 0 :=
    (Real.rpow_right_inj hp_pos hp_gt.ne').mp hpow
  have hm0 : m = 0 := by
    by_contra hm
    have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hsqrt : Real.sqrt 2 = (((2 * q / m : ℚ) : ℝ)) := by
      push_cast
      field_simp [hm_real]
      linarith
    exact irrational_sqrt_two ⟨(2 * q / m : ℚ), hsqrt.symm⟩
  refine ⟨?_, hm0⟩
  rw [hm0, Int.cast_zero, mul_zero, add_zero, Rat.cast_eq_zero] at hexp
  exact hexp

lemma q38 {f : (PadicAlgCl p)[X]} (hf : f ≠ 0) :
    ∃ i₀ : ℕ,
      f.gaussNorm (q7 p) (q0 p) = ‖f.coeff i₀‖ * q0 p ^ i₀ ∧
      f.coeff i₀ ≠ 0 ∧
      ∀ i : ℕ, i ≠ i₀ →
        ‖f.coeff i‖ * q0 p ^ i < f.gaussNorm (q7 p) (q0 p) := by
  obtain ⟨i₀, hi₀⟩ := Polynomial.exists_eq_gaussNorm (q7 p) (q0 p) f
  have hpos : 0 < f.gaussNorm (q7 p) (q0 p) := q11 p hf
  have hfi0 : f.coeff i₀ ≠ 0 := by
    intro h0
    change f.gaussNorm (q7 p) (q0 p) = ‖f.coeff i₀‖ * q0 p ^ i₀ at hi₀
    rw [h0, norm_zero, zero_mul] at hi₀
    linarith
  refine ⟨i₀, hi₀, hfi0, fun i hi => ?_⟩
  have hle : ‖f.coeff i‖ * q0 p ^ i ≤ f.gaussNorm (q7 p) (q0 p) :=
    Polynomial.le_gaussNorm (q7 p) f (q4 p).le i
  refine lt_of_le_of_ne hle fun heq => hi ?_
  change f.gaussNorm (q7 p) (q0 p) = ‖f.coeff i₀‖ * q0 p ^ i₀ at hi₀
  have hfi : f.coeff i ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at heq
    linarith
  obtain ⟨qi, hqi⟩ := q32 p hfi
  obtain ⟨qi0, hqi0⟩ := q32 p hfi0
  have hrat : (p : ℝ) ^ ((qi - qi0 : ℚ) : ℝ) * q0 p ^ ((i : ℤ) - (i₀ : ℤ)) = 1 := by
    have heq' : ‖f.coeff i‖ * q0 p ^ i = ‖f.coeff i₀‖ * q0 p ^ i₀ := heq.trans hi₀
    rw [hqi, hqi0] at heq'
    push_cast
    rw [Real.rpow_sub (q2 p), zpow_sub₀ (q4 p).ne', zpow_natCast, zpow_natCast]
    have hc_ne : q0 p ^ i₀ ≠ 0 := (pow_pos (q4 p) i₀).ne'
    have hp_ne : (p : ℝ) ^ (qi0 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (q2 p) _).ne'
    calc
      (p : ℝ) ^ (qi : ℝ) / (p : ℝ) ^ (qi0 : ℝ) * (q0 p ^ i / q0 p ^ i₀)
        = ((p : ℝ) ^ (qi : ℝ) * q0 p ^ i) / ((p : ℝ) ^ (qi0 : ℝ) * q0 p ^ i₀) := by ring
      _ = 1 := by rw [heq', div_self (mul_ne_zero hp_ne hc_ne)]
  have hsplit := (q37 p hrat).2
  omega

lemma mem_maximalIdeal_iff
    (y : (NormedField.valuation (K := q18 p)).valuationSubring) :
    y ∈ IsLocalRing.maximalIdeal (NormedField.valuation (K := q18 p)).valuationSubring ↔
      ‖(y : q18 p)‖ < 1 := by
  let O_K : ValuationSubring (q18 p) := (NormedField.valuation (K := q18 p)).valuationSubring
  rw [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hnu
    have hle : ‖(y : q18 p)‖ ≤ 1 := by
      have hy := y.2
      change NormedField.valuation (y : q18 p) ≤ 1 at hy
      exact_mod_cast hy
    refine lt_of_le_of_ne hle fun heq => hnu ?_
    have hy_ne : (y : q18 p) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heq
      norm_num at heq
    have hinv_le : (y : q18 p)⁻¹ ∈ O_K := by
      change NormedField.valuation (y : q18 p)⁻¹ ≤ 1
      change (‖(y : q18 p)⁻¹‖₊ : ℝ≥0) ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, norm_inv, heq, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(y : q18 p)⁻¹, hinv_le⟩, ?_⟩
    ext
    exact mul_inv_cancel₀ hy_ne
  · intro hlt hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : ‖(y : q18 p)‖ * ‖(z : q18 p)‖ = 1 := by
      have := congrArg (fun t : O_K => ‖(t : q18 p)‖) hz
      simpa using this
    have hz_le : ‖(z : q18 p)‖ ≤ 1 := by
      have hzm := z.2
      change NormedField.valuation (z : q18 p) ≤ 1 at hzm
      exact_mod_cast hzm
    have hprod_lt : ‖(y : q18 p)‖ * ‖(z : q18 p)‖ < 1 := by
      calc
        ‖(y : q18 p)‖ * ‖(z : q18 p)‖ ≤ ‖(y : q18 p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
        _ < 1 * 1 := mul_lt_mul_of_pos_right hlt zero_lt_one
        _ = 1 := one_mul 1
    linarith

lemma q39 :
    (p : (NormedField.valuation (K := q18 p)).valuationSubring) ∈
      IsLocalRing.maximalIdeal (NormedField.valuation (K := q18 p)).valuationSubring := by
  rw [mem_maximalIdeal_iff]
  have hp_eq : ((p : (NormedField.valuation (K := q18 p)).valuationSubring) : q18 p) =
      algebraMap ℚ_[p] (q18 p) (p : ℚ_[p]) := by
    simp
  rw [hp_eq, q31, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (q1 p)

lemma q40 :
    CharP (IsLocalRing.ResidueField (NormedField.valuation (K := q18 p)).valuationSubring) p := by
  let O_K : ValuationSubring (q18 p) := (NormedField.valuation (K := q18 p)).valuationSubring
  refine (CharP.charP_iff_prime_eq_zero hp.1).mpr ?_
  have h0 : IsLocalRing.residue O_K (p : O_K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (q39 p)
  simpa using h0

lemma q41 :
    PerfectRing
      (IsLocalRing.ResidueField (NormedField.valuation (K := q18 p)).valuationSubring) p := by
  let O_K : ValuationSubring (q18 p) := (NormedField.valuation (K := q18 p)).valuationSubring
  have : CharP (IsLocalRing.ResidueField O_K) p := q40 p
  have : ExpChar (IsLocalRing.ResidueField O_K) p := expChar_prime (IsLocalRing.ResidueField O_K) p
  refine PerfectRing.ofSurjective (IsLocalRing.ResidueField O_K) p fun r => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  by_cases hy_lt : ‖(y : q18 p)‖ < 1
  · refine ⟨0, ?_⟩
    have hy0 : IsLocalRing.residue O_K y = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_maximalIdeal_iff p y).mpr hy_lt)
    change (0 : IsLocalRing.ResidueField O_K) ^ p = IsLocalRing.residue O_K y
    rw [zero_pow hp.1.ne_zero, hy0]
  · have hy_le : ‖(y : q18 p)‖ ≤ 1 := by
      have hym := y.2
      change NormedField.valuation (y : q18 p) ≤ 1 at hym
      exact_mod_cast hym
    have hy_one : ‖(y : q18 p)‖ = 1 := le_antisymm hy_le (not_lt.mp hy_lt)
    obtain ⟨x, hx_approx⟩ := q34 p (y : q18 p) zero_lt_one
    have hx_norm : ‖(x : q18 p)‖ = 1 := by
      have hneq : ‖(x : q18 p) - (y : q18 p)‖ ≠ ‖(y : q18 p)‖ := by
        rw [hy_one]
        exact hx_approx.ne
      have hadd : (x : q18 p) = ((x : q18 p) - (y : q18 p)) + (y : q18 p) := by ring
      rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq, hy_one, max_eq_right hx_approx.le]
    have hx_ne : x.ofVal ≠ 0 := by
      intro h0
      have h0' : x = 0 := (WithVal.equiv (q17 p)).injective h0
      rw [h0', UniformSpace.Completion.coe_zero, norm_zero] at hx_norm
      norm_num at hx_norm
    set f := x.ofVal.num
    set g := x.ofVal.denom
    have hf_ne : f ≠ 0 := RatFunc.num_ne_zero hx_ne
    have hg_ne : g ≠ 0 := RatFunc.denom_ne_zero x.ofVal
    have hval_fg : f.gaussNorm (q7 p) (q0 p) =
        g.gaussNorm (q7 p) (q0 p) := by
      have hdiv : f.gaussNorm (q7 p) (q0 p) /
          g.gaussNorm (q7 p) (q0 p) = 1 := by
        rw [← hx_norm, q27,
          Valued.valuedCompletion_apply (K := WithVal (q17 p)) (Γ₀ := ℝ≥0) x,
          ← WithVal.apply_ofVal (v := q17 p) x]
        have hrat : x.ofVal = algebraMap _ _ f / algebraMap _ _ g :=
          (RatFunc.num_div_denom x.ofVal).symm
        conv_rhs => rw [hrat]
        change _ = (q14 p (algebraMap _ _ f / algebraMap _ _ g) : ℝ)
        rw [q15 p f hg_ne, NNReal.coe_div]
        change _ = (q8 p f : ℝ) / (q8 p g : ℝ)
        rw [q10, q10]
      have hg_pos : 0 < g.gaussNorm (q7 p) (q0 p) := q11 p hg_ne
      exact (div_eq_one_iff_eq hg_pos.ne').mp hdiv
    obtain ⟨i₀, hi₀, hfi₀, hflt⟩ := q38 p hf_ne
    obtain ⟨j₀, hj₀, hgj₀, hglt⟩ := q38 p hg_ne
    obtain ⟨qf, hqf⟩ := q32 p hfi₀
    obtain ⟨qg, hqg⟩ := q32 p hgj₀
    have hsplit_fg : (p : ℝ) ^ ((qf - qg : ℚ) : ℝ) * q0 p ^ ((i₀ : ℤ) - (j₀ : ℤ)) = 1 := by
      have heq : ‖f.coeff i₀‖ * q0 p ^ i₀ = ‖g.coeff j₀‖ * q0 p ^ j₀ := by
        rw [← hi₀, ← hj₀, hval_fg]
      rw [hqf, hqg] at heq
      push_cast
      rw [Real.rpow_sub (q2 p), zpow_sub₀ (q4 p).ne', zpow_natCast, zpow_natCast]
      have hc_ne : q0 p ^ j₀ ≠ 0 := (pow_pos (q4 p) j₀).ne'
      have hp_ne : (p : ℝ) ^ (qg : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (q2 p) _).ne'
      calc
        (p : ℝ) ^ (qf : ℝ) / (p : ℝ) ^ (qg : ℝ) * (q0 p ^ i₀ / q0 p ^ j₀)
          = ((p : ℝ) ^ (qf : ℝ) * q0 p ^ i₀) / ((p : ℝ) ^ (qg : ℝ) * q0 p ^ j₀) := by ring
        _ = 1 := by rw [heq, div_self (mul_ne_zero hp_ne hc_ne)]
    have ⟨hq_eq, hij_eq⟩ := q37 p hsplit_fg
    have hij : i₀ = j₀ := by omega
    subst hij
    set u : PadicAlgCl p := f.coeff i₀ / g.coeff i₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, hqf, hqg, show qf = qg from sub_eq_zero.mp hq_eq, div_self
        (Real.rpow_pos_of_pos (q2 p) _).ne']
    have hxu_lt : ‖(x : q18 p) - q19 p u‖ < 1 := by
      have hdiff_rat : x.ofVal - algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u =
          algebraMap _ _ (f - Polynomial.C u * g) / algebraMap _ _ g := by
        have halg : algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u =
            algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) (Polynomial.C u) := rfl
        have hx_fg : x.ofVal = algebraMap _ _ f / algebraMap _ _ g :=
          (RatFunc.num_div_denom x.ofVal).symm
        rw [hx_fg, halg]
        field_simp [RatFunc.algebraMap_ne_zero hg_ne]
        rw [_root_.map_sub, _root_.map_mul]
        ring
      have hnorm_diff : ‖(x : q18 p) - q19 p u‖ =
          (f - Polynomial.C u * g).gaussNorm (q7 p) (q0 p) /
            g.gaussNorm (q7 p) (q0 p) := by
        have hcoe_diff : (x : q18 p) - q19 p u =
            ((WithVal.toVal (q17 p)
              (x.ofVal - algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : q18 p) := by
          change (x : q18 p) - ((WithVal.toVal (q17 p)
            (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : q18 p) = _
          rw [← UniformSpace.Completion.coe_sub, ← WithVal.toVal_sub, WithVal.toVal_ofVal]
        rw [hcoe_diff, q27, Valued.valuedCompletion_apply, WithVal.valued_toVal,
          hdiff_rat]
        change (q14 p (algebraMap _ _ (f - Polynomial.C u * g) /
            algebraMap _ _ g) : ℝ) = _
        rw [q15 p _ hg_ne, NNReal.coe_div]
        change (q8 p _ : ℝ) / (q8 p _ : ℝ) = _
        rw [q10, q10]
      rw [hnorm_diff, div_lt_one (q11 p hg_ne)]
      obtain ⟨k, hk⟩ :=
        Polynomial.exists_eq_gaussNorm (q7 p) (q0 p) (f - Polynomial.C u * g)
      change (f - Polynomial.C u * g).gaussNorm (q7 p) (q0 p) =
          ‖(f - Polynomial.C u * g).coeff k‖ * q0 p ^ k at hk
      rw [hk]
      by_cases hki : k = i₀
      · subst hki
        have hc0 : (f - Polynomial.C u * g).coeff k = 0 := by
          simp [u, div_mul_cancel₀ _ hgj₀]
        rw [hc0, norm_zero, zero_mul]
        exact q11 p hg_ne
      · have h1 : ‖f.coeff k‖ * q0 p ^ k < g.gaussNorm (q7 p) (q0 p) := by
          rw [← hval_fg]
          exact hflt k hki
        have h2 : ‖u * g.coeff k‖ * q0 p ^ k < g.gaussNorm (q7 p) (q0 p) := by
          rw [norm_mul, hu_norm, one_mul]
          exact hglt k hki
        have hna : ‖(f - Polynomial.C u * g).coeff k‖ ≤
            max ‖f.coeff k‖ ‖u * g.coeff k‖ := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_add_neg]
          simpa [norm_neg] using PadicAlgCl.isNonarchimedean p (f.coeff k) (-(u * g.coeff k))
        calc
          ‖(f - Polynomial.C u * g).coeff k‖ * q0 p ^ k
            ≤ max ‖f.coeff k‖ ‖u * g.coeff k‖ * q0 p ^ k :=
              mul_le_mul_of_nonneg_right hna (pow_nonneg (q4 p).le k)
          _ = max (‖f.coeff k‖ * q0 p ^ k) (‖u * g.coeff k‖ * q0 p ^ k) :=
              max_mul_of_nonneg _ _ (pow_nonneg (q4 p).le k)
          _ < g.gaussNorm (q7 p) (q0 p) := max_lt h1 h2
    have hyu_lt : ‖(y : q18 p) - q19 p u‖ < 1 := by
      have hsub : (y : q18 p) - q19 p u =
          ((x : q18 p) - q19 p u) - ((x : q18 p) - (y : q18 p)) := by ring
      rw [hsub]
      calc
        ‖((x : q18 p) - q19 p u) - ((x : q18 p) - (y : q18 p))‖
          ≤ max ‖(x : q18 p) - q19 p u‖ ‖(x : q18 p) - (y : q18 p)‖ := by
            rw [sub_eq_add_neg]
            have hna := IsUltrametricDist.norm_add_le_max
              ((x : q18 p) - q19 p u) (-((x : q18 p) - (y : q18 p)))
            rw [norm_neg] at hna
            exact hna
        _ < 1 := max_lt hxu_lt hx_approx
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u hp.1.pos
    have hw_norm : ‖w‖ = 1 := by
      have hpow : ‖w‖ ^ p = 1 := by
        rw [← norm_pow, hw, hu_norm]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖w‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg w) hlt hp.1.ne_zero
        linarith
      · have : 1 < ‖w‖ ^ p := one_lt_pow₀ hgt hp.1.ne_zero
        linarith
    have hw_mem : q19 p w ∈ O_K := by
      change NormedField.valuation (q19 p w) ≤ 1
      change ‖q19 p w‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, q27, q21, hw_norm]
    let w_O : O_K := ⟨q19 p w, hw_mem⟩
    refine ⟨IsLocalRing.residue O_K w_O, ?_⟩
    rw [frobenius_def, ← map_pow]
    have hdiff_mem : w_O ^ p - y ∈ IsLocalRing.maximalIdeal O_K := by
      rw [mem_maximalIdeal_iff]
      have hcoe : ((w_O ^ p - y : O_K) : q18 p) = q19 p u - (y : q18 p) := by
        change (q19 p w) ^ p - (y : q18 p) = q19 p u - (y : q18 p)
        rw [← map_pow, hw]
      rw [hcoe, ← norm_neg, neg_sub]
      exact hyu_lt
    exact (Ideal.Quotient.eq).mpr hdiff_mem

end ValueGroupAndResidueField

section CompletenessAndRoots

variable (p : ℕ) [hp : Fact p.Prime]

lemma q42 :
    let O_K : ValuationSubring (q18 p) := (NormedField.valuation (K := q18 p)).valuationSubring
    IsAdicComplete (Ideal.span {(p : O_K)}) O_K := by
  let O_K : ValuationSubring (q18 p) := (NormedField.valuation (K := q18 p)).valuationSubring
  let I : Ideal O_K := Ideal.span {(p : O_K)}
  have hp_norm : ‖(p : q18 p)‖ = (p : ℝ)⁻¹ := by
    have hp_eq : (p : q18 p) = algebraMap ℚ_[p] (q18 p) (p : ℚ_[p]) := by simp
    rw [hp_eq, q31, Padic.norm_p]
  have mem_I_pow : ∀ (n : ℕ) (z : O_K),
      z ∈ (I ^ n • (⊤ : Submodule O_K O_K)) ↔ ‖(z : q18 p)‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    intro n z
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu⟩
      have hcoe := congrArg (fun t : O_K => ‖(t : q18 p)‖) hu
      push_cast at hcoe
      rw [norm_mul, norm_pow, hp_norm] at hcoe
      have hu_le : ‖(u : q18 p)‖ ≤ 1 := by
        have hum := u.2
        change NormedField.valuation (u : q18 p) ≤ 1 at hum
        exact_mod_cast hum
      rw [hcoe]
      exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (q2 p).le) n) hu_le
    · intro hle
      have hp_ne : ((p : q18 p) ^ n) ≠ 0 := by
        apply pow_ne_zero
        intro h0
        rw [h0, norm_zero] at hp_norm
        have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (q2 p)
        linarith
      have hdiv_le : ‖(z : q18 p) / ((p : q18 p) ^ n)‖ ≤ 1 := by
        rw [norm_div, norm_pow, hp_norm, div_le_one (pow_pos (inv_pos.mpr (q2 p)) n)]
        exact hle
      have hdiv_mem : (z : q18 p) / ((p : q18 p) ^ n) ∈ O_K := by
        change NormedField.valuation _ ≤ 1
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact hdiv_le
      refine ⟨⟨_, hdiv_mem⟩, ?_⟩
      ext
      change (z : q18 p) = ((p : q18 p) ^ n) * ((z : q18 p) / ((p : q18 p) ^ n))
      field_simp [hp_ne]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hzero : ‖(x : q18 p)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (q2 p).le)
          (inv_lt_one_of_one_lt₀ (q1 p))) ?_
      filter_upwards with n
      exact (mem_I_pow n x).mp ((SModEq.zero).mp (hx n))
    ext
    exact norm_eq_zero.mp hzero
  · have hnorm_diff : ∀ {m n : ℕ}, m ≤ n →
        ‖((f m : O_K) : q18 p) - ((f n : O_K) : q18 p)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      intro m n hmn
      have hs := (SModEq.sub_mem).mp (hf hmn)
      exact (mem_I_pow m (f m - f n)).mp hs
    have hcauchy : CauchySeq (fun n => ((f n : O_K) : q18 p)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (q2 p).le)
          (inv_lt_one_of_one_lt₀ (q1 p))) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (q2 p).le) N)] at h1
      have hNm : ‖((f N : O_K) : q18 p) - ((f m : O_K) : q18 p)‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        hnorm_diff hm
      have hNn : ‖((f N : O_K) : q18 p) - ((f n : O_K) : q18 p)‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        hnorm_diff hn
      have hsub : ((f m : O_K) : q18 p) - ((f n : O_K) : q18 p) =
          (-(((f N : O_K) : q18 p) - ((f m : O_K) : q18 p))) +
          (((f N : O_K) : q18 p) - ((f n : O_K) : q18 p)) := by ring
      rw [hsub]
      calc
        ‖(-(((f N : O_K) : q18 p) - ((f m : O_K) : q18 p))) +
            (((f N : O_K) : q18 p) - ((f n : O_K) : q18 p))‖
          ≤ max ‖((f N : O_K) : q18 p) - ((f m : O_K) : q18 p)‖
              ‖((f N : O_K) : q18 p) - ((f n : O_K) : q18 p)‖ := by
            have hna := IsUltrametricDist.norm_add_le_max
              (-(((f N : O_K) : q18 p) - ((f m : O_K) : q18 p)))
              (((f N : O_K) : q18 p) - ((f n : O_K) : q18 p))
            rw [norm_neg] at hna
            exact hna
        _ ≤ ((p : ℝ)⁻¹) ^ N := max_le hNm hNn
        _ < ε := h1
    have : CompleteSpace (q18 p) := q29 p
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_le : ‖L‖ ≤ 1 := by
      refine le_of_tendsto (hL.norm) ?_
      filter_upwards with n
      have hfn := (f n).2
      change NormedField.valuation ((f n : O_K) : q18 p) ≤ 1 at hfn
      exact_mod_cast hfn
    have hL_mem : L ∈ O_K := by
      change NormedField.valuation L ≤ 1
      change ‖L‖₊ ≤ 1
      exact_mod_cast hL_le
    refine ⟨⟨L, hL_mem⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_I_pow]
    have htend : Filter.Tendsto (fun m => ‖((f n : O_K) : q18 p) - ((f m : O_K) : q18 p)‖)
        Filter.atTop (nhds ‖((f n : O_K) : q18 p) - L‖) :=
      (tendsto_const_nhds.sub hL).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hmn
    exact hnorm_diff hmn

lemma q43 (m : ℕ) :
    ∃ ζ : q18 p, IsPrimitiveRoot ζ (p ^ m) := by
  have hm_pos : 0 < p ^ m := pow_pos hp.1.pos m
  have : NeZero ((p ^ m : ℕ) : PadicAlgCl p) := by
    rw [neZero_iff, Nat.cast_ne_zero]
    exact hm_pos.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ m) (PadicAlgCl p))
    (Polynomial.degree_cyclotomic_pos (p ^ m) (PadicAlgCl p) hm_pos).ne'
  have hz_prim : IsPrimitiveRoot z (p ^ m) :=
    (Polynomial.isRoot_cyclotomic_iff.mp hz)
  refine ⟨q19 p z, hz_prim.map_of_injective (q19 p).injective⟩

noncomputable def q44 (p : ℕ) [hp : Fact p.Prime] : ℕ → PadicAlgCl p
  | 0 => (p : PadicAlgCl p)
  | m + 1 => (IsAlgClosed.exists_pow_nat_eq (q44 p m) hp.1.pos).choose

lemma q45 (m : ℕ) : (q44 p (m + 1)) ^ p = q44 p m :=
  (IsAlgClosed.exists_pow_nat_eq (q44 p m) hp.1.pos).choose_spec

lemma q46 (m : ℕ) : (q44 p m) ^ (p ^ m) = (p : PadicAlgCl p) := by
  induction m with
  | zero => simp [q44]
  | succ m ih =>
    rw [pow_succ', pow_mul, q45, ih]

lemma q47 (m : ℕ) :
    ‖q44 p m‖ = (p : ℝ) ^ (-1 / (p : ℝ) ^ m) := by
  have hpow : ‖q44 p m‖ ^ (p ^ m) = (p : ℝ)⁻¹ := by
    rw [← norm_pow, q46,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (q2 p) m
  have h1 : ((p : ℝ) ^ (-1 / (p : ℝ) ^ m)) ^ (p ^ m : ℕ) = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (q2 p).le]
    push_cast
    rw [div_mul_cancel₀ _ hpm_pos.ne', Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_pos_of_pos (q2 p) _).le
    (pow_ne_zero m hp.1.ne_zero)).mp (hpow.trans h1.symm)

lemma q48 :
    ∃ r : ℕ → q18 p, r 0 = (p : q18 p) ∧ ∀ m : ℕ, (r (m + 1)) ^ p = r m := by
  refine ⟨fun m => q19 p (q44 p m), ?_, fun m => ?_⟩
  · change q19 p (p : PadicAlgCl p) = (p : q18 p)
    exact map_natCast (q19 p) p
  · rw [← map_pow, q45]

end CompletenessAndRoots

section NotPerfectoid

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def xEl : q18 p :=
  ((WithVal.toVal (q17 p)
    (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X)) : q18 p)

lemma q50 : ‖xEl p‖ = q0 p := by
  have h1 : ‖xEl p‖ = ((Valued.v (xEl p) : ℝ≥0) : ℝ) := q27 p (xEl p)
  have h2 : ((Valued.v (xEl p) : ℝ≥0) : ℝ) =
      (q17 p (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X) : ℝ) := by
    have h2' : Valued.v (xEl p) =
        Valued.v (WithVal.toVal (q17 p)
          (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X)) :=
      Valued.valuedCompletion_apply _
    rw [h2', WithVal.valued_toVal]
  rw [h1, h2, q20]
  have hX : (Polynomial.X : (PadicAlgCl p)[X]) = Polynomial.monomial 1 1 := rfl
  rw [hX, Polynomial.gaussNorm_monomial]
  simp [q7]

lemma q51 {a z : q18 p} {q : ℚ}
    (ha : ‖a‖ = (p : ℝ) ^ (q : ℝ) * q0 p) : ‖a‖ ≤ ‖a - z ^ p‖ := by
  have hne : ‖a‖ ≠ ‖z ^ p‖ := by
    intro heq
    by_cases hz : z = 0
    · rw [hz, zero_pow hp.1.ne_zero, norm_zero, ha] at heq
      have hpos : 0 < (p : ℝ) ^ (q : ℝ) * q0 p :=
        mul_pos (Real.rpow_pos_of_pos (q2 p) _) (q4 p)
      linarith
    · obtain ⟨qz, mz, hzm⟩ := q36 p hz
      rw [ha, norm_pow, hzm, mul_pow] at heq
      have h1 : (p : ℝ) ^ ((q - (p : ℚ) * qz : ℚ) : ℝ) * q0 p ^ ((1 : ℤ) - (p : ℤ) * mz) = 1 := by
        have hzp_eq : ((p : ℝ) ^ (qz : ℝ)) ^ p * (q0 p ^ mz) ^ p =
            (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) * q0 p ^ ((p : ℤ) * mz) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (q2 p).le, ← zpow_natCast, ← zpow_mul]
          congr 2 <;> ring
        rw [hzp_eq] at heq
        have hsub_eq : (p : ℝ) ^ ((q - (p : ℚ) * qz : ℚ) : ℝ) =
            (p : ℝ) ^ (q : ℝ) / (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) := by
          push_cast
          rw [Real.rpow_sub (q2 p)]
        rw [hsub_eq, zpow_sub₀ (q4 p).ne', zpow_one]
        have hp_ne : (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (q2 p) _).ne'
        have hc_ne : q0 p ^ ((p : ℤ) * mz) ≠ 0 := (zpow_pos (q4 p) _).ne'
        calc
          (p : ℝ) ^ (q : ℝ) / (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) *
              (q0 p / q0 p ^ ((p : ℤ) * mz))
            = ((p : ℝ) ^ (q : ℝ) * q0 p) /
                ((p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) * q0 p ^ ((p : ℤ) * mz)) := by ring
          _ = 1 := by rw [heq, div_self (mul_ne_zero hp_ne hc_ne)]
      have hm1 : (1 : ℤ) - (p : ℤ) * mz = 0 := (q37 p h1).2
      have hdvd : (p : ℤ) ∣ 1 := ⟨mz, by linarith⟩
      exact hp.1.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
  have hadd : a - z ^ p = a + (-z ^ p) := sub_eq_add_neg _ _
  have hne' : ‖a‖ ≠ ‖-z ^ p‖ := by simpa [norm_neg] using hne
  rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne']
  exact le_max_left _ _

lemma frobenius_not_surj_mod_span
    {ϖ : OK p}
    (hϖ_pos : 0 < ‖(ϖ : q18 p)‖) (hϖ_lt : ‖(ϖ : q18 p)‖ < 1) :
    ¬ Function.Surjective (fun x : OK p ⧸ Ideal.span {ϖ} => x ^ p) := by
  have exists_target : ∃ (a : OK p) (q : ℚ),
      ‖(a : q18 p)‖ = (p : ℝ) ^ (q : ℝ) * q0 p ∧ ‖(ϖ : q18 p)‖ < ‖(a : q18 p)‖ := by
    by_cases hlt : ‖(ϖ : q18 p)‖ < q0 p
    · have hx_le : ‖xEl p‖ ≤ 1 := (q50 p).symm ▸ (q5 p).le
      have hx_mem : xEl p ∈ OK p := by
        change NormedField.valuation (xEl p) ≤ 1
        change ‖xEl p‖₊ ≤ 1
        exact_mod_cast hx_le
      refine ⟨⟨xEl p, hx_mem⟩, 0, ?_, ?_⟩
      · simp [q50 p]
      · simpa [q50 p] using hlt
    · have hge : q0 p ≤ ‖(ϖ : q18 p)‖ := not_lt.mp hlt
      have htend : Filter.Tendsto (fun m : ℕ => (p : ℝ) ^ (1 / (p : ℝ) ^ m))
          Filter.atTop (nhds 1) := by
        have hexp : Filter.Tendsto (fun m : ℕ => (1 / (p : ℝ) ^ m)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (q1 p))
        have hrp : Filter.Tendsto (fun t : ℝ => (p : ℝ) ^ t) (nhds 0) (nhds 1) := by
          simpa using (continuousAt_const.rpow (continuousAt_id (x := (0 : ℝ)))
            (Or.inl (q2 p).ne')).tendsto
        exact hrp.comp hexp
      have hinv_gt : 1 < (‖(ϖ : q18 p)‖)⁻¹ := one_lt_inv₀ hϖ_pos |>.mpr hϖ_lt
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop'.mp htend) _ (isOpen_Iio.mem_nhds hinv_gt)
      specialize hm m le_rfl
      set t : ℝ := (p : ℝ) ^ (1 / (p : ℝ) ^ m)
      have ht_gt : 1 < t := by
        rw [show t = (p : ℝ) ^ (1 / (p : ℝ) ^ m) from rfl]
        exact Real.one_lt_rpow (q1 p) (one_div_pos.mpr (pow_pos (q2 p) m))
      have ht_lt : t < (‖(ϖ : q18 p)‖)⁻¹ := hm
      have hpow_gt : ∃ k : ℕ, ‖(ϖ : q18 p)‖ < q0 p * t ^ k := by
        have harch : ∃ k : ℕ, ‖(ϖ : q18 p)‖ / q0 p < t ^ k :=
          pow_unbounded_of_one_lt _ ht_gt
        obtain ⟨k, hk⟩ := harch
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ (q4 p)] at hk
        linarith
      classical
      let k := Nat.find hpow_gt
      have hk_gt : ‖(ϖ : q18 p)‖ < q0 p * t ^ k := Nat.find_spec hpow_gt
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero, mul_one] at hk_gt
        linarith
      have hk_prev : q0 p * t ^ (k - 1) ≤ ‖(ϖ : q18 p)‖ := by
        by_contra hnot
        have hlt' : ‖(ϖ : q18 p)‖ < q0 p * t ^ (k - 1) := not_le.mp hnot
        exact Nat.find_min hpow_gt (Nat.sub_lt hk_pos zero_lt_one) hlt'
      have hk_lt_one : q0 p * t ^ k < 1 := by
        calc
          q0 p * t ^ k = (q0 p * t ^ (k - 1)) * t := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk_pos]
          _ ≤ ‖(ϖ : q18 p)‖ * t := mul_le_mul_of_nonneg_right hk_prev (by positivity)
          _ < ‖(ϖ : q18 p)‖ * (‖(ϖ : q18 p)‖)⁻¹ := mul_lt_mul_of_pos_left ht_lt hϖ_pos
          _ = 1 := mul_inv_cancel₀ hϖ_pos.ne'
      set uF : PadicAlgCl p := (q44 p m)⁻¹ ^ k
      have huF_norm : ‖uF‖ = t ^ k := by
        rw [norm_pow, norm_inv, q47]
        have h1 : ((p : ℝ) ^ (-1 / (p : ℝ) ^ m))⁻¹ = t := by
          rw [← Real.rpow_neg (q2 p).le]
          congr 1
          ring
        rw [h1]
      set aK : q18 p := q19 p uF * xEl p
      have haK_norm : ‖aK‖ = (p : ℝ) ^ (((k : ℚ) / (p ^ m : ℚ) : ℚ) : ℝ) * q0 p := by
        rw [norm_mul, q27, q21, huF_norm, q50]
        have htpow : t ^ k = (p : ℝ) ^ (((k : ℚ) / (p ^ m : ℚ) : ℚ) : ℝ) := by
          rw [show t = (p : ℝ) ^ (1 / (p : ℝ) ^ m) from rfl, ← Real.rpow_natCast,
            ← Real.rpow_mul (q2 p).le]
          congr 1
          push_cast
          ring
        rw [htpow]
      have haK_le : ‖aK‖ ≤ 1 := by
        rw [norm_mul, q27, q21, huF_norm, q50, mul_comm]
        exact hk_lt_one.le
      have haK_mem : aK ∈ OK p := by
        change NormedField.valuation aK ≤ 1
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact haK_le
      refine ⟨⟨aK, haK_mem⟩, (k : ℚ) / (p ^ m : ℚ), haK_norm, ?_⟩
      rw [norm_mul, q27 p (q19 p uF), q21, huF_norm, q50, mul_comm]
      exact hk_gt
  obtain ⟨a, q, hqa, hgt⟩ := exists_target
  intro hsurj
  obtain ⟨z_quot, hz_eq⟩ := hsurj (Ideal.Quotient.mk _ a)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z_quot
  dsimp only at hz_eq
  rw [← map_pow] at hz_eq
  have hmem : z ^ p - a ∈ Ideal.span {ϖ} := (Ideal.Quotient.eq).mp hz_eq
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hu_le : ‖(u : q18 p)‖ ≤ 1 := by
    have hum := u.2
    change NormedField.valuation (u : q18 p) ≤ 1 at hum
    exact_mod_cast hum
  have hdiff_le : ‖(a : q18 p) - (z : q18 p) ^ p‖ ≤ ‖(ϖ : q18 p)‖ := by
    have hcoe := congrArg (fun t : OK p => ‖(t : q18 p)‖) hu
    push_cast at hcoe
    rw [norm_mul] at hcoe
    rw [norm_sub_rev, hcoe]
    exact mul_le_of_le_one_right (norm_nonneg _) hu_le
  have hdiff_ge := q51 p (z := (z : q18 p)) hqa
  linarith

end NotPerfectoid

theorem proof_main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : Algebra ℚ_[p] K),
        let O_K : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring
        CompleteSpace K ∧
        (∀ x : ℚ_[p], ‖algebraMap ℚ_[p] K x‖ = ‖x‖) ∧
        IsAdicComplete (Ideal.span {(p : O_K)}) O_K ∧
        (∀ x : O_K, (p : O_K) * x = 0 → x = 0) ∧
        CharP (IsLocalRing.ResidueField O_K) p ∧
        PerfectRing (IsLocalRing.ResidueField O_K) p ∧
        (∀ m : ℕ, ∃ ζ : K, IsPrimitiveRoot ζ (p ^ m)) ∧
        (∃ r : ℕ → K, r 0 = (p : K) ∧ ∀ m : ℕ, (r (m + 1)) ^ p = r m) ∧
        ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {(p : O_K)} => x ^ p) ∧
        (∀ ϖ : O_K, 0 < ‖(ϖ : K)‖ → ‖(ϖ : K)‖ < 1 →
          (p : O_K) ∈ Ideal.span {ϖ ^ p} →
          ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {ϖ ^ p} => x ^ p)) := by
  intro p hp
  refine ⟨q18 p, q25 p, q28 p, q30 p, ?_⟩
  refine ⟨q29 p, q31 p, q42 p, ?_,
    q40 p, q41 p, q43 p, q48 p, ?_, ?_⟩
  · intro x hx
    have hpx : (p : q18 p) * (x : q18 p) = 0 := by
      have hval := congrArg (fun t : OK p => (t : q18 p)) hx
      simpa using hval
    have hp_ne : (p : q18 p) ≠ 0 := by
      have hnorm := q31 p (p : ℚ_[p])
      intro h0
      have hp_eq : (p : q18 p) = algebraMap ℚ_[p] (q18 p) (p : ℚ_[p]) := by simp
      rw [← hp_eq, h0, norm_zero, Padic.norm_p] at hnorm
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (q2 p)
      linarith
    ext
    exact mul_eq_zero.mp hpx |>.resolve_left hp_ne
  · have hp_pos : 0 < ‖((p : OK p) : q18 p)‖ := by
      have hp_eq : ((p : OK p) : q18 p) =
          algebraMap ℚ_[p] (q18 p) (p : ℚ_[p]) := by simp
      rw [hp_eq, q31, Padic.norm_p]
      exact inv_pos.mpr (q2 p)
    have hp_lt : ‖((p : OK p) : q18 p)‖ < 1 := by
      have hp_eq : ((p : OK p) : q18 p) =
          algebraMap ℚ_[p] (q18 p) (p : ℚ_[p]) := by simp
      rw [hp_eq, q31, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (q1 p)
    exact frobenius_not_surj_mod_span p hp_pos hp_lt
  · intro ϖ hϖ_pos hϖ_lt _
    have hpow_pos : 0 < ‖((ϖ ^ p : OK p) : q18 p)‖ := by
      rw [SubmonoidClass.coe_pow, norm_pow]
      exact pow_pos hϖ_pos p
    have hpow_lt : ‖((ϖ ^ p : OK p) : q18 p)‖ < 1 := by
      rw [SubmonoidClass.coe_pow, norm_pow]
      exact pow_lt_one₀ hϖ_pos.le hϖ_lt hp.1.ne_zero
    exact frobenius_not_surj_mod_span p hpow_pos hpow_lt

end OMA.P300009

theorem OMA.solution : type_of% @OMA.S_mo_300009.main := OMA.P300009.proof_main
