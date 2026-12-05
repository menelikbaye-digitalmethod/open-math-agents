import Mathlib

/-!
# Is the bicommutant of ZL¹(G) amenable?

Onur Oktay, https://mathoverflow.net/questions/513616
Credit: @evnsnclr

For every nonabelian connected compact group G, is the subalgebra of L¹(G)
that commutes with V(Z(L¹(G))) amenable?

* The sentence introducing G and A uses compact Hausdorff topological groups and
  the complex group algebra. We use normalized regular Borel Haar measure and the
  convolution integral of f(y) g(y⁻¹x), extended by continuity from continuous
  functions to L¹. The sentence defining B uses the convolution center.
* In the sentence defining π, the tensor product is the completed projective tensor
  product. Its continuous dual is the space of bounded complex bilinear forms.
  We represent the bidual as the continuous dual of that space. The transpose of
  π sends φ to the form (x,y) ↦ φ(xy), so testing π** against every φ defines
  its kernel.
* In the displays defining V(B) and B′, the left action multiplies the first
  tensor factor on the left and the right action multiplies the second tensor
  factor on the right. On the bidual these act by precomposition on bilinear
  forms. The bicommutant is equipped with the inherited norm and multiplication.
* In the closing question, Banach algebra amenability is expressed by existence
  of a virtual diagonal D with aD = Da and aπ**(D) = a for every a in B′,
  using the product map of B′ and the canonical embedding in its bidual.

Controls used exact rational arithmetic on the trivial group and S₃ with
normalized counting measure. Convolution on normalized point masses agreed with
group multiplication. The dimensions of V(B) were 0 and 12, respectively, and
in both cases B′ was the span of conjugacy-class sums, of dimensions 1 and 3.
-/

namespace OMA.S_mo_513616

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

universe u

section GroupAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

noncomputable abbrev normalizedHaar : Measure G :=
  MeasureTheory.Measure.haarMeasure
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts G)

noncomputable abbrev GroupL1 (μ : Measure G) := Lp ℂ 1 μ

noncomputable def continuousConvolution (μ : Measure G) [IsFiniteMeasure μ]
    (f g : C(G, ℂ)) : C(G, ℂ) where
  toFun x := ∫ y, f y * g (y⁻¹ * x) ∂μ
  continuous_toFun := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    · exact (show Continuous (fun p : G × G => f p.2 * g (p.2⁻¹ * p.1)) by fun_prop).continuousOn
    · simp

noncomputable def continuousConvolutionLinear (μ : Measure G) [IsFiniteMeasure μ] :
    C(G, ℂ) →ₗ[ℂ] C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun f :=
    { toFun := continuousConvolution μ f
      map_add' := by
        intro g h
        ext x
        change (∫ y, f y * (g (y⁻¹ * x) + h (y⁻¹ * x)) ∂μ) = _
        simp only [mul_add]
        rw [integral_add]
        · rfl
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
      map_smul' := by
        intro c g
        ext x
        change (∫ y, f y * (c * g (y⁻¹ * x)) ∂μ) = c * ∫ y, f y * g (y⁻¹ * x) ∂μ
        simp only [mul_left_comm (f _) c, integral_const_mul] }
  map_add' := by
    intro f g
    ext h x
    change (∫ y, (f y + g y) * h (y⁻¹ * x) ∂μ) = _
    simp only [add_mul]
    rw [integral_add]
    · rfl
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  map_smul' := by
    intro c f
    ext g x
    change (∫ y, (c * f y) * g (y⁻¹ * x) ∂μ) = c * ∫ y, f y * g (y⁻¹ * x) ∂μ
    simp only [mul_assoc, integral_const_mul]

noncomputable def groupConvolution (μ : Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [μ.WeaklyRegular] :
    {mul : GroupL1 μ →L[ℂ] GroupL1 μ →L[ℂ] GroupL1 μ //
      ∀ f g : C(G, ℂ),
        mul (ContinuousMap.toLp 1 μ ℂ f) (ContinuousMap.toLp 1 μ ℂ g) =
          ContinuousMap.toLp 1 μ ℂ (continuousConvolution μ f g)} := by
  let e : C(G, ℂ) →L[ℂ] GroupL1 μ := ContinuousMap.toLp 1 μ ℂ
  have he : DenseRange e := ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  let mul (f : C(G, ℂ)) : C(G, ℂ) →ₗ[ℂ] GroupL1 μ :=
    e.toLinearMap.comp (continuousConvolutionLinear μ f)
  have hmul (f g : C(G, ℂ)) : ‖mul f g‖ ≤ ‖e f‖ * ‖e g‖ := by
    change ‖e (continuousConvolution μ f g)‖ ≤ ‖e f‖ * ‖e g‖
    have norm_toL1 (h : C(G, ℂ)) :
        ‖e h‖ = ∫ x, ‖h x‖ ∂μ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℂ) h] with x hx
      exact congrArg norm hx
    let k (x y : G) := ‖f y * g (y⁻¹ * x)‖
    have hk : Continuous (Function.uncurry k) := by
      change Continuous (fun p : G × G => ‖f p.2 * g (p.2⁻¹ * p.1)‖)
      fun_prop
    rw [norm_toL1, norm_toL1, norm_toL1]
    calc
      (∫ x, ‖continuousConvolution μ f g x‖ ∂μ) ≤ ∫ x, (∫ y, k x y ∂μ) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          apply continuousOn_univ.mp
          exact continuousOn_integral_of_compact_support isCompact_univ hk.continuousOn (by simp)
        · exact Filter.Eventually.of_forall fun _ => norm_integral_le_integral_norm _
      _ = ∫ y, (∫ x, k x y ∂μ) ∂μ :=
        integral_integral_swap_of_hasCompactSupport hk (HasCompactSupport.of_compactSpace _)
      _ = (∫ y, ‖f y‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
        simp_rw [k, norm_mul, integral_const_mul, integral_mul_left_eq_self (fun x => ‖g x‖),
          integral_mul_const]
  let extendRight (f : C(G, ℂ)) := (mul f).extendOfNorm e.toLinearMap
  have heval (f g : C(G, ℂ)) : extendRight f (e g) = mul f g :=
    LinearMap.extendOfNorm_eq he ⟨‖e f‖, hmul f⟩ g
  let extendRightLinear : C(G, ℂ) →ₗ[ℂ] GroupL1 μ →L[ℂ] GroupL1 μ :=
    { toFun := extendRight
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro z
        refine he.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
        intro h
        change extendRight (f + g) (e h) = extendRight f (e h) + extendRight g (e h)
        simp only [heval, mul, LinearMap.comp_apply, map_add, LinearMap.add_apply,
          ContinuousLinearMap.coe_coe]
      map_smul' := by
        intro c f
        apply ContinuousLinearMap.ext
        intro z
        refine he.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
        intro g
        change extendRight (c • f) (e g) = c • extendRight f (e g)
        simp only [heval, mul, LinearMap.comp_apply, map_smul, LinearMap.smul_apply,
          ContinuousLinearMap.coe_coe] }
  have hExtendRight (f : C(G, ℂ)) : ‖extendRightLinear f‖ ≤ 1 * ‖e f‖ := by
    rw [one_mul]
    exact LinearMap.opNorm_extendOfNorm_le he (norm_nonneg _) (hmul f)
  refine ⟨extendRightLinear.extendOfNorm e.toLinearMap, ?_⟩
  intro f g
  change (extendRightLinear.extendOfNorm e.toLinearMap) (e f) (e g) = mul f g
  exact (congrArg (fun F : GroupL1 μ →L[ℂ] GroupL1 μ => F (e g))
    (LinearMap.extendOfNorm_eq (f := extendRightLinear) he ⟨1, hExtendRight⟩ f)).trans
      (heval f g)

end GroupAlgebra

section BanachAlgebra

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]

abbrev BilinearForms (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] :=
  A →L[ℂ] A →L[ℂ] ℂ

abbrev ProjectiveTensorBidual (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] :=
  StrongDual ℂ (BilinearForms A)

variable (mul : A →L[ℂ] A →L[ℂ] A)

noncomputable def productDual (φ : StrongDual ℂ A) : BilinearForms A :=
  (ContinuousLinearMap.compL ℂ A A ℂ φ).comp mul

noncomputable def commutatorPairing (M : ProjectiveTensorBidual A) (F : BilinearForms A) :
    A →L[ℂ] ℂ :=
  let flipForm := (ContinuousLinearMap.flipₗᵢ ℂ A A ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  M.comp ((flipForm.comp (F.precompL A)).comp mul - (F.precompR A).flip.comp mul.flip)

def commuteWith (a : A) (M : ProjectiveTensorBidual A) : Prop :=
  ∀ F : BilinearForms A, commutatorPairing mul M F a = 0

def center : Set A := {b | ∀ a, mul b a = mul a b}

def centralProductKernel : Set (ProjectiveTensorBidual A) :=
  {M | (∀ φ : StrongDual ℂ A, M (productDual mul φ) = 0) ∧
    ∀ b ∈ center mul, commuteWith mul b M}

def bicommutant : Submodule ℂ A where
  carrier := {a | ∀ M ∈ centralProductKernel mul, commuteWith mul a M}
  zero_mem' := by
    intro M _ F
    exact map_zero (commutatorPairing mul M F)
  add_mem' := by
    intro a b ha hb M hM F
    change commutatorPairing mul M F (a + b) = 0
    rw [map_add, ha M hM F, hb M hM F, add_zero]
  smul_mem' := by
    intro c a ha M hM F
    change commutatorPairing mul M F (c • a) = 0
    rw [map_smul, ha M hM F, smul_zero]

def hasVirtualDiagonal : Prop :=
  ∃ D : ProjectiveTensorBidual A, ∀ a : A, commuteWith mul a D ∧
    ∀ φ : StrongDual ℂ A, D (productDual mul (φ.comp (mul a))) = φ a

def amenableSubalgebra (S : Submodule ℂ A) : Prop :=
  ∃ mulS : S →L[ℂ] S →L[ℂ] S,
    (∀ x y : S, (mulS x y : A) = mul (x : A) (y : A)) ∧ hasVirtualDiagonal mulS

end BanachAlgebra

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G],
    (∃ x y : G, x * y ≠ y * x) →
    let μ : Measure G := normalizedHaar
    letI : IsFiniteMeasure μ := by
      exact ⟨isCompact_univ.measure_lt_top⟩
    let mul := (groupConvolution μ).val
    amenableSubalgebra mul (bicommutant mul) := by
  sorry

end OMA.S_mo_513616
