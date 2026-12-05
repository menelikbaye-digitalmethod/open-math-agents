import OMAStatements.S_mo_384392

namespace Mo384392

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

universe v

private abbrev Coin := ULift.{v} Bool

private abbrev CoinSpace := ℕ → Coin.{v}

private instance : MeasurableSingletonClass Coin.{v} where
  measurableSet_singleton b := by
    have h : ({b} : Set Coin.{v}) = ULift.down ⁻¹' {b.down} := by
      ext x
      cases x
      cases b
      simp
    rw [h]
    exact measurable_down (measurableSet_singleton _)

private noncomputable def half : unitInterval :=
  ⟨1 / 2, by norm_num [Set.mem_Icc]⟩

private noncomputable def fair : Measure Coin.{v} :=
  bernoulliMeasure (ULift.up true) (ULift.up false) half

private instance : IsProbabilityMeasure fair.{v} := by
  unfold fair
  infer_instance

private noncomputable def coinProduct : Measure CoinSpace.{v} :=
  Measure.infinitePi (fun _ : ℕ => fair.{v})

private instance : IsProbabilityMeasure coinProduct.{v} := by
  unfold coinProduct
  infer_instance

private noncomputable abbrev H (𝕜 : Type) [RCLike 𝕜] := Lp 𝕜 2 coinProduct.{v}

variable {𝕜 : Type} [RCLike 𝕜]

private def coinSign (b : Bool) : 𝕜 := if b then 1 else -1

private def signValue (n : ℕ) (x : CoinSpace.{v}) : 𝕜 := coinSign (x n).down

private lemma measurableSign (n : ℕ) : Measurable (signValue (𝕜 := 𝕜) n) :=
  (measurable_of_countable (coinSign (𝕜 := 𝕜))).comp (measurable_down.comp (measurable_pi_apply n))

private lemma normSign (n : ℕ) (x : CoinSpace.{v}) : ‖signValue (𝕜 := 𝕜) n x‖ = 1 := by
  cases h : (x n).down <;> simp [signValue, coinSign, h]

private lemma conjSign (n : ℕ) (x : CoinSpace.{v}) :
    conj (signValue (𝕜 := 𝕜) n x) = signValue n x := by
  cases h : (x n).down <;> simp [signValue, coinSign, h]

private lemma signSquared (n : ℕ) (x : CoinSpace.{v}) :
    signValue (𝕜 := 𝕜) n x * signValue n x = 1 := by
  cases h : (x n).down <;> simp [signValue, coinSign, h]

private lemma memSign (n : ℕ) : MemLp (signValue (𝕜 := 𝕜) n) 2 coinProduct.{v} :=
  MemLp.of_bound (measurableSign (𝕜 := 𝕜) n).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (normSign (𝕜 := 𝕜) n x).le)

private noncomputable def signLp (n : ℕ) : H.{v} 𝕜 := (memSign n).toLp (signValue n)

private lemma aeSign (n : ℕ) : ⇑(signLp (𝕜 := 𝕜) n) =ᵐ[coinProduct.{v}] signValue n :=
  (memSign n).coeFn_toLp

private noncomputable def unitLp : H.{v} 𝕜 :=
  (memLp_const (1 : 𝕜)).toLp (fun _ => 1)

private lemma aeUnit : ⇑(unitLp (𝕜 := 𝕜)) =ᵐ[coinProduct.{v}] fun _ => 1 :=
  (memLp_const (1 : 𝕜)).coeFn_toLp

private lemma integralSign (n : ℕ) : ∫ x, signValue (𝕜 := 𝕜) n x ∂coinProduct.{v} = 0 := by
  have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => fair.{v}) n
  calc
    ∫ x, signValue (𝕜 := 𝕜) n x ∂coinProduct.{v} = ∫ b : Coin.{v}, coinSign b.down ∂fair.{v} := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
        (measurable_of_countable (fun b : Coin.{v} => coinSign (𝕜 := 𝕜) b.down)).aestronglyMeasurable]
      rfl
    _ = 0 := by
      rw [fair, integral_bernoulliMeasure]
      change (1 / 2 : ℝ) • (1 : 𝕜) + (1 - (1 / 2 : ℝ)) • (-1 : 𝕜) = 0
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, smul_neg, add_neg_cancel]

private lemma aeInnerUnit (f : H.{v} 𝕜) :
    (fun x => ⟪unitLp (𝕜 := 𝕜) x, f x⟫_𝕜) =ᵐ[coinProduct.{v}] fun x => f x := by
  filter_upwards [aeUnit (𝕜 := 𝕜)] with x hx
  simp [hx, RCLike.inner_apply]

private lemma aeInnerSign (n : ℕ) (f : H.{v} 𝕜) :
    (fun x => ⟪signLp n x, f x⟫_𝕜) =ᵐ[coinProduct.{v}] fun x => signValue n x * f x := by
  filter_upwards [aeSign (𝕜 := 𝕜) n] with x hx
  simp [hx, conjSign, mul_comm]

private lemma innerUnit (f : H.{v} 𝕜) : ⟪unitLp, f⟫_𝕜 = ∫ x, f x ∂coinProduct.{v} :=
  integral_congr_ae (aeInnerUnit f)

private lemma innerSign (n : ℕ) (f : H.{v} 𝕜) :
    ⟪signLp n, f⟫_𝕜 = ∫ x, signValue n x * f x ∂coinProduct.{v} :=
  integral_congr_ae (aeInnerSign n f)

private lemma innerUnitUnit : ⟪unitLp.{v} (𝕜 := 𝕜), unitLp⟫_𝕜 = 1 := by
  rw [innerUnit, integral_congr_ae (aeUnit (𝕜 := 𝕜))]
  simp

private lemma innerUnitSign (n : ℕ) : ⟪unitLp.{v} (𝕜 := 𝕜), signLp n⟫_𝕜 = 0 := by
  rw [innerUnit, integral_congr_ae (aeSign (𝕜 := 𝕜) n), integralSign]

private lemma signsOrthonormal : Orthonormal 𝕜 (signLp.{v} (𝕜 := 𝕜)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [innerSign, integral_congr_ae (show
    (fun x => signValue (𝕜 := 𝕜) i x * signLp j x) =ᵐ[coinProduct.{v}]
      (fun x => signValue i x * signValue j x) by
    filter_upwards [aeSign (𝕜 := 𝕜) j] with x hx
    rw [hx])]
  split_ifs with hij
  · subst j
    simp [signSquared]
  · have hind : iIndepFun (signValue (𝕜 := 𝕜)) coinProduct.{v} :=
      iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Coin.{v}) => coinSign (𝕜 := 𝕜) b.down)
        (fun _ => measurable_of_countable _)
    rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurableSign (𝕜 := 𝕜) i).aestronglyMeasurable
      (measurableSign (𝕜 := 𝕜) j).aestronglyMeasurable, integralSign, zero_mul]

private lemma signCoeff (f : H.{v} 𝕜) : Tendsto (fun n => ⟪signLp n, f⟫_𝕜) atTop (𝓝 0) := by
  -- Bessel's inequality gives square-summable coefficients.
  have hs := (signsOrthonormal (𝕜 := 𝕜)).inner_products_summable (x := f)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs.tendsto_atTop_zero.sqrt

private noncomputable def limitOperator : H.{v} 𝕜 →L[𝕜] H.{v} 𝕜 := rankOne 𝕜 unitLp unitLp

private noncomputable def firstOperator (n : ℕ) : H.{v} 𝕜 →L[𝕜] H.{v} 𝕜 :=
  limitOperator + rankOne 𝕜 (signLp n) (signLp n)

private noncomputable def secondOperator (n : ℕ) : H.{v} 𝕜 →L[𝕜] H.{v} 𝕜 :=
  rankOne 𝕜 (signLp n) unitLp

private lemma firstStrong (f : H.{v} 𝕜) :
    Tendsto (fun n => firstOperator n f) atTop (𝓝 (limitOperator f)) := by
  have hn : Tendsto (fun n => ⟪signLp n, f⟫_𝕜 • signLp n) atTop (𝓝 (0 : H.{v} 𝕜)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_smul, signsOrthonormal.norm_eq_one, mul_one, norm_zero] using
      (signCoeff f).norm
  simpa only [firstOperator, add_apply, rankOne_apply, add_zero] using
    (tendsto_const_nhds (x := limitOperator f)).add hn

private lemma secondWeak (f g : H.{v} 𝕜) :
    Tendsto (fun n => ⟪g, secondOperator n f⟫_𝕜) atTop (𝓝 ⟪g, (0 : H.{v} 𝕜 →L[𝕜] H.{v} 𝕜) f⟫_𝕜) := by
  have hn : Tendsto (fun n => ⟪g, signLp n⟫_𝕜) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inner_symm g (signLp _), norm_zero] using (signCoeff g).norm
  simpa only [secondOperator, rankOne_apply, inner_smul_right, zero_apply,
    inner_zero_right, mul_zero] using hn.const_mul ⟪unitLp, f⟫_𝕜

private def kernel (n : ℕ) (z : CoinSpace.{v} × CoinSpace.{v}) : ℝ≥0 :=
  if (z.1 n).down = (z.2 n).down then 2 else 0

private lemma measurableKernel (n : ℕ) : Measurable (kernel.{v} n) := by
  have h : Measurable (fun z : CoinSpace.{v} × CoinSpace.{v} =>
      ((z.1 n).down, (z.2 n).down)) :=
    (measurable_down.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
      (measurable_down.comp ((measurable_pi_apply n).comp measurable_snd))
  exact (measurable_of_countable
    (fun b : Bool × Bool => if b.1 = b.2 then (2 : ℝ≥0) else 0)).comp h

private lemma kernelBound (n : ℕ) :
    essSup (fun z => (kernel n z : ℝ≥0∞)) (coinProduct.{v}.prod coinProduct) < (3 : ℝ≥0∞) := by
  refine lt_of_le_of_lt (essSup_le_of_ae_le 2 (Eventually.of_forall fun z => ?_)) (by norm_num)
  change (kernel n z : ℝ≥0∞) ≤ 2
  by_cases h : (z.1 n).down = (z.2 n).down <;> simp [kernel, h]

private lemma kernelFormula (n : ℕ) (x y : CoinSpace.{v}) :
    ((kernel n (x, y) : ℝ) : 𝕜) = 1 + signValue n x * signValue n y := by
  cases hx : (x n).down <;> cases hy : (y n).down <;>
    norm_num [kernel, signValue, coinSign, hx, hy, RCLike.ofReal_ofNat]

private lemma firstKernel (n : ℕ) (f : H.{v} 𝕜) : ∀ᵐ x ∂coinProduct.{v},
    firstOperator n f x = ∫ y, ((kernel n (x, y) : ℝ) : 𝕜) * f y ∂coinProduct.{v} := by
  have hf : Integrable (fun y => f y) coinProduct.{v} :=
    (L2.integrable_inner (𝕜 := 𝕜) unitLp f).congr (aeInnerUnit f)
  have hr : Integrable (fun y => signValue n y * f y) coinProduct.{v} :=
    (L2.integrable_inner (𝕜 := 𝕜) (signLp n) f).congr (aeInnerSign n f)
  simp only [firstOperator, limitOperator, add_apply, rankOne_apply]
  filter_upwards [Lp.coeFn_add (⟪unitLp, f⟫_𝕜 • (unitLp (𝕜 := 𝕜)))
      (⟪signLp n, f⟫_𝕜 • signLp (𝕜 := 𝕜) n),
    Lp.coeFn_smul ⟪unitLp, f⟫_𝕜 (unitLp (𝕜 := 𝕜)),
    Lp.coeFn_smul ⟪signLp n, f⟫_𝕜 (signLp (𝕜 := 𝕜) n),
    aeUnit (𝕜 := 𝕜), aeSign (𝕜 := 𝕜) n] with x hadd hsmul₁ hsmul₂ hunit hsign
  calc
    (⟪unitLp, f⟫_𝕜 • (unitLp (𝕜 := 𝕜)) + ⟪signLp n, f⟫_𝕜 • signLp (𝕜 := 𝕜) n) x =
        (∫ y, f y ∂coinProduct.{v}) + signValue n x * (∫ y, signValue n y * f y ∂coinProduct.{v}) := by
      rw [hadd, Pi.add_apply, hsmul₁, hsmul₂]
      simp only [Pi.smul_apply, hunit, hsign, smul_eq_mul, mul_one, innerUnit, innerSign]
      rw [mul_comm (signValue n x)]
    _ = ∫ y, ((kernel n (x, y) : ℝ) : 𝕜) * f y ∂coinProduct.{v} := by
      simp only [kernelFormula, add_mul, one_mul, mul_assoc]
      rw [integral_add hf (hr.const_mul (signValue n x)), integral_const_mul]

private lemma secondUnit (n : ℕ) : secondOperator n (unitLp.{v} (𝕜 := 𝕜)) = signLp n := by
  rw [secondOperator, rankOne_apply, innerUnitUnit, one_smul]

private lemma productUnit (n : ℕ) :
    firstOperator n (secondOperator n (unitLp.{v} (𝕜 := 𝕜))) = signLp n := by
  simp [secondUnit, firstOperator, limitOperator, innerUnitSign, inner_self_eq_norm_sq_to_K,
    signsOrthonormal.norm_eq_one]

private lemma squaredError (n : ℕ) :
    (∫ x, ‖firstOperator n (secondOperator n (unitLp.{v} (𝕜 := 𝕜))) x -
        limitOperator ((0 : H.{v} 𝕜 →L[𝕜] H.{v} 𝕜) unitLp) x‖ ^ 2 ∂coinProduct.{v}) = 1 := by
  simp only [productUnit, zero_apply, map_zero]
  calc
    _ = ∫ _ : CoinSpace.{v}, (1 : ℝ) ∂coinProduct.{v} := by
      apply integral_congr_ae
      filter_upwards [aeSign (𝕜 := 𝕜) n] with x hx
      simp [hx, normSign]
    _ = 1 := by simp

private lemma witnessKernel :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ p : ℕ → CoinSpace.{v} × CoinSpace.{v} → ℝ≥0,
      ∀ n, Measurable (p n) ∧
        essSup (fun z => (p n z : ℝ≥0∞)) (coinProduct.{v}.prod coinProduct) < (C : ℝ≥0∞) ∧
        ∀ f : H.{v} 𝕜, ∀ᵐ x ∂coinProduct.{v},
          firstOperator n f x = ∫ y, ((p n (x, y) : ℝ) : 𝕜) * f y ∂coinProduct.{v} :=
  ⟨3, by norm_num, kernel, fun n => ⟨measurableKernel n, kernelBound n, firstKernel n⟩⟩

private lemma witnessUnit : ∃ B : ℝ, ∀ᵐ x ∂coinProduct.{v}, ‖unitLp (𝕜 := 𝕜) x‖ ≤ B := by
  refine ⟨1, ?_⟩
  filter_upwards [aeUnit (𝕜 := 𝕜)] with x hx
  simp [hx]

private lemma witnessOrbit :
    ∃ B : ℝ, ∀ᵐ x ∂coinProduct.{v}, ∀ n, ‖secondOperator n (unitLp (𝕜 := 𝕜)) x‖ ≤ B := by
  refine ⟨1, ae_all_iff.2 fun n => ?_⟩
  rw [secondUnit]
  filter_upwards [aeSign (𝕜 := 𝕜) n] with x hx
  simp [hx, normSign]

end Mo384392

open MeasureTheory Filter
open scoped Topology

open Mo384392 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384392.main) := by
  intro h
  have hLimit := h ℝ CoinSpace coinProduct firstOperator secondOperator limitOperator 0
    firstStrong secondWeak witnessKernel unitLp witnessUnit witnessOrbit
  simp only [squaredError] at hLimit
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hLimit)
