import OMAStatements.S_mo_513616

/- Crux. Let H be the group of unit real quaternions with its norm topology,
and let G = ℕ → H with its product topology and normalized Haar measure μ.
Write m for convolution on A = L¹(G, μ; ℂ). There exists a real c > 1 such
that for every n : ℕ there exist p : A and φ : A →L[ℂ] ℂ with:
  p ∈ center m, ‖p‖ ≥ c ^ n, ‖φ‖ ≤ 1, φ p = 1,
  and for every a ∈ bicommutant m, m a p = φ a • p.
The intended p at n + 1 is 4 ^ (n + 1) times the product of the real
coordinates of the first n + 1 quaternion entries. The tensor tests use
p and translates of p within the same Fourier block. -/

open MeasureTheory Set TopologicalSpace
open OMA.S_mo_513616
open scoped ENNReal Quaternion

noncomputable section Work

namespace OMA.Mo513616

universe u

section Algebra

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
variable (m : A →L[ℂ] A →L[ℂ] A)

private theorem pairing_eq (D : (A →L[ℂ] A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (F : BilinearForms A) (a : A) :
    commutatorPairing m D F a =
      D (F.bilinearComp (m a) (ContinuousLinearMap.id ℂ A)) -
      D (F.bilinearComp (ContinuousLinearMap.id ℂ A) (m.flip a)) := by
  exact map_sub D _ _

private theorem center_mem {p : A} (hp : p ∈ center m) : p ∈ bicommutant m :=
  fun _ hM => hM.2 p hp

private theorem virtualDiagonal_norm_bound
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (D : (A →L[ℂ] A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (hD : ∀ a : A, commuteWith m a D ∧
      ∀ φ : StrongDual ℂ A, D (productDual m (φ.comp (m a))) = φ a)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ F : BilinearForms A, ‖D F‖ ≤ C * ‖F‖)
    (p : A) (φ : StrongDual ℂ A) (hφ : ‖φ‖ ≤ 1) (hp : φ p = 1)
    (heig : ∀ a, m a p = φ a • p) : ‖p‖ ≤ C := by
  have hmul (a b : A) : φ (m a b) = φ a * φ b := by
    have h := congrArg φ (hassoc a b p)
    change φ (m (m a b) p) = φ (m a (m b p)) at h
    simp only [heig (m a b), heig b, map_smul, heig a, hp, smul_eq_mul, mul_one] at h
    exact h.trans (mul_comm _ _)
  obtain ⟨ψ, hψ, hψp⟩ := exists_dual_vector'' ℂ p
  have hprod : productDual m (φ.comp (m p)) = φ.smulRight φ := by
    ext x y
    change φ (m p (m x y)) = φ x * φ y
    rw [hmul, hmul, hp, one_mul]
  have hdiag : D (φ.smulRight φ) = 1 := by
    rw [← hprod, (hD p).2 φ, hp]
  let F : BilinearForms A := φ.smulRight ψ
  have hleft : F.bilinearComp (m p) (ContinuousLinearMap.id ℂ A) = F := by
    ext x y
    change φ (m p x) * ψ y = φ x * ψ y
    rw [hmul, hp, one_mul]
  have hright :
      F.bilinearComp (ContinuousLinearMap.id ℂ A) (m.flip p) =
        ψ p • φ.smulRight φ := by
    ext x y
    change φ x * ψ (m y p) = ψ p * (φ x * φ y)
    rw [heig y, map_smul]
    change φ x * (φ y * ψ p) = _
    ring
  have h := (hD p).1 F
  change commutatorPairing m D F p = 0 at h
  rw [pairing_eq, hleft, hright, map_smul, hdiag] at h
  have hDF : D F = ψ p := by simpa using sub_eq_zero.mp h
  have hF : ‖F‖ ≤ 1 := by
    change ‖φ.smulRight ψ‖ ≤ 1
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_one₀ hφ (norm_nonneg _) hψ
  have hb := hbound F
  rw [hDF, hψp, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg p)] at hb
  exact hb.trans (mul_le_of_le_one_right hC.le hF)

private theorem tensorDual_bound (D : ProjectiveTensorBidual A) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : BilinearForms A, ‖D F‖ ≤ C * ‖F‖ := by
  letI : SeminormedAddCommGroup (StrongDual ℂ A) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (StrongDual ℂ A) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (BilinearForms A) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (BilinearForms A) := ContinuousLinearMap.toNormedSpace
  exact SemilinearMapClass.bound_of_continuous (σ₁₂ := RingHom.id ℂ) D.toLinearMap D.continuous

private theorem obstruction
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hunbounded : ∀ R : ℝ, ∃ (p : A) (φ : StrongDual ℂ A),
      p ∈ center m ∧ R < ‖p‖ ∧ ‖φ‖ ≤ 1 ∧ φ p = 1 ∧
      ∀ a ∈ bicommutant m, m a p = φ a • p) :
    ¬ amenableSubalgebra m (bicommutant m) := by
  rintro ⟨mulS, hmulS, D₀, hD⟩
  let S := bicommutant m
  let D : (S →L[ℂ] S →L[ℂ] ℂ) →L[ℂ] ℂ := D₀
  obtain ⟨C, hC, hbound⟩ := tensorDual_bound D₀
  obtain ⟨p, φ, hp, hbig, hφ, hφp, heig⟩ := hunbounded C
  let pS : S := ⟨p, center_mem m hp⟩
  let φS : StrongDual ℂ S := φ.comp S.subtypeL
  have hφS : ‖φS‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖φ (x : A)‖ ≤ 1 * ‖(x : A)‖
    exact (φ.le_opNorm (x : A)).trans (mul_le_mul_of_nonneg_right hφ (norm_nonneg _))
  have hSassoc (x y z : S) : mulS (mulS x y) z = mulS x (mulS y z) := by
    apply Subtype.ext
    simp only [hmulS, hassoc]
  have hSeig (a : S) : mulS a pS = φS a • pS := by
    apply Subtype.ext
    rw [hmulS]
    exact heig a a.property
  exact (not_le_of_gt hbig)
    (virtualDiagonal_norm_bound mulS hSassoc D hD hC hbound pS φS hφS hφp hSeig)

private def elementaryTensor (x y : A) : (A →L[ℂ] A →L[ℂ] ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ y).comp (ContinuousLinearMap.apply ℂ (StrongDual ℂ A) x)

private theorem center_block_eigen
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (p q : A) (φ : StrongDual ℂ A) (hp : p ∈ center m)
    (hpq : m p q = q) (hqq : m q q = -p)
    (hφp : φ p = 1) (hφq : φ q = 0)
    (hscalar : ∀ b ∈ center m, m b p = φ b • p)
    (hproj : ∀ a, φ (m a p) = φ a)
    (htrace : ∀ a b, φ (m a b) = φ (m b a))
    (a : A) (ha : a ∈ bicommutant m) : m a p = φ a • p := by
  letI : SeminormedAddCommGroup (StrongDual ℂ A) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (StrongDual ℂ A) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (BilinearForms A) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (BilinearForms A) := ContinuousLinearMap.toNormedSpace
  let M : ProjectiveTensorBidual A := elementaryTensor q p - elementaryTensor p q
  have hpc (b : A) : m p b = m b p := hp b
  have hM : M ∈ centralProductKernel m := by
    constructor
    · intro ψ
      change ψ (m q p) - ψ (m p q) = 0
      rw [← hpc q, sub_self]
    · intro b hb F
      have hbq : m b q = φ b • q := by
        calc
          m b q = m b (m p q) := congrArg (m b) hpq.symm
          _ = m (m b p) q := (hassoc b p q).symm
          _ = φ b • q := by
            simp only [hscalar b hb, map_smul, ContinuousLinearMap.smul_apply, hpq]
      change commutatorPairing m M F b = 0
      rw [pairing_eq]
      change F (m b q) p - F (m b p) q - (F q (m p b) - F p (m q b)) = 0
      have hbc (x : A) : m b x = m x b := hb x
      rw [hpc, ← hbc q, hbq, hscalar b hb]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  have hpair (ψ : StrongDual ℂ A) :
      ψ (m a q) = ψ (φ a • q - φ (m q a) • p) := by
    have h := ha M hM (ψ.smulRight φ)
    change commutatorPairing m M (ψ.smulRight φ) a = 0 at h
    rw [pairing_eq] at h
    change (ψ (m a q) * φ p - ψ (m a p) * φ q) -
      (ψ q * φ (m p a) - ψ p * φ (m q a)) = 0 at h
    rw [hφp, hφq, mul_one, mul_zero, sub_zero, hpc, hproj] at h
    rw [map_sub, map_smul, map_smul]
    linear_combination h
  have heq : m a q = φ a • q - φ (m q a) • p := by
    obtain ⟨ψ, _, hψ⟩ := exists_dual_vector'' ℂ (m a q - (φ a • q - φ (m q a) • p))
    rw [map_sub, hpair ψ, sub_self] at hψ
    have hnorm := congrArg Complex.re hψ
    change 0 = ‖m a q - (φ a • q - φ (m q a) • p)‖ at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  have hz := congrArg φ heq
  change φ (m a q) = φ (φ a • q - φ (m q a) • p) at hz
  rw [map_sub, map_smul, map_smul, hφq, hφp, smul_eq_mul, smul_eq_mul,
    mul_zero, mul_one, zero_sub, htrace a q] at hz
  have hz' : φ (m q a) = 0 := by linear_combination hz / 2
  rw [hz', zero_smul, sub_zero] at heq
  have h := congrArg (fun x => m x q) heq
  change m (m a q) q = m (φ a • q) q at h
  rw [hassoc, map_smul, ContinuousLinearMap.smul_apply, hqq, map_neg, smul_neg,
    neg_inj] at h
  exact h

end Algebra

section Convolution

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

private abbrev toL : C(K, ℂ) →L[ℂ] GroupL1 μ := ContinuousMap.toLp 1 μ ℂ
private abbrev conv := (groupConvolution μ).val

private theorem conv_toL (f g : C(K, ℂ)) :
    conv μ (toL μ f) (toL μ g) = toL μ (continuousConvolution μ f g) :=
  (groupConvolution μ).property f g

private theorem integrate_convolution (f g k : C(K, ℂ)) :
    (∫ x, continuousConvolution μ f g x * k x ∂μ) =
      ∫ y, (∫ z, f y * g z * k (y * z) ∂μ) ∂μ := by
  calc
    _ = ∫ x, (∫ y, f y * g (y⁻¹ * x) * k x ∂μ) ∂μ := by
      simp only [continuousConvolution, ContinuousMap.coe_mk, integral_mul_const]
    _ = ∫ y, (∫ x, f y * g (y⁻¹ * x) * k x ∂μ) ∂μ := by
      apply integral_integral_swap_of_hasCompactSupport
      · change Continuous (fun p : K × K => f p.2 * g (p.2⁻¹ * p.1) * k p.1)
        fun_prop
      · exact HasCompactSupport.of_compactSpace _
    _ = _ := by
      congr 1
      funext y
      rw [← integral_mul_left_eq_self (fun x => f y * g (y⁻¹ * x) * k x) y]
      simp only [inv_mul_cancel_left]

private theorem continuous_conv_assoc (f g h : C(K, ℂ)) :
    continuousConvolution μ (continuousConvolution μ f g) h =
      continuousConvolution μ f (continuousConvolution μ g h) := by
  ext x
  let k : C(K, ℂ) := ⟨fun y => h (y⁻¹ * x), by fun_prop⟩
  change (∫ y, continuousConvolution μ f g y * k y ∂μ) =
    ∫ y, f y * (∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ) ∂μ
  rw [integrate_convolution μ]
  simp only [← integral_const_mul, k, ContinuousMap.coe_mk, mul_inv_rev, mul_assoc]

private theorem conv_assoc (a b c : GroupL1 μ) :
    conv μ (conv μ a b) c = conv μ a (conv μ b c) := by
  have hd : DenseRange (toL μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  refine hd.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) (fun g => ?_)
  refine hd.induction_on c (isClosed_eq (by fun_prop) (by fun_prop)) (fun h => ?_)
  simp only [conv_toL, continuous_conv_assoc]

private theorem norm_toL (f : C(K, ℂ)) : ‖toL μ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℂ) f] with x hx
  exact congrArg norm hx

private def weightedIntegral (k : C(K, ℂ)) (hk : ∀ x, ‖k x‖ ≤ 1) :
    {φ : StrongDual ℂ (GroupL1 μ) //
      ‖φ‖ ≤ 1 ∧ ∀ f : C(K, ℂ), φ (toL μ f) = ∫ x, f x * k x ∂μ} := by
  let L : C(K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x * k x ∂μ
      map_add' := by
        intro f g
        change (∫ x, (f x + g x) * k x ∂μ) = _
        simp only [add_mul]
        rw [integral_add]
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
      map_smul' := by
        intro c f
        change (∫ x, (c * f x) * k x ∂μ) = c * ∫ x, f x * k x ∂μ
        simp only [mul_assoc, integral_const_mul] }
  have hL (f : C(K, ℂ)) : ‖L f‖ ≤ 1 * ‖toL μ f‖ := by
    rw [one_mul, norm_toL]
    change ‖∫ x, f x * k x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    · exact Filter.Eventually.of_forall fun x => by
        change ‖f x * k x‖ ≤ ‖f x‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hk x)
  have hd : DenseRange (toL μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  exact ⟨L.extendOfNorm (toL μ).toLinearMap,
    LinearMap.opNorm_extendOfNorm_le hd zero_le_one hL,
    fun f => LinearMap.extendOfNorm_eq hd ⟨1, hL⟩ f⟩

private theorem weighted_trace (k : C(K, ℂ)) (hk : ∀ x y, k (x * y) = k (y * x))
    (φ : StrongDual ℂ (GroupL1 μ))
    (hφ : ∀ f : C(K, ℂ), φ (toL μ f) = ∫ x, f x * k x ∂μ)
    (a b : GroupL1 μ) : φ (conv μ a b) = φ (conv μ b a) := by
  have hd : DenseRange (toL μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  refine hd.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) (fun g => ?_)
  simp only [conv_toL, hφ, integrate_convolution]
  calc
    _ = ∫ z, (∫ y, f y * g z * k (y * z) ∂μ) ∂μ := by
      apply integral_integral_swap_of_hasCompactSupport
      · change Continuous (fun p : K × K => f p.1 * g p.2 * k (p.1 * p.2))
        fun_prop
      · exact HasCompactSupport.of_compactSpace _
    _ = _ := by simp only [mul_comm (f _) (g _), hk]

private theorem cyclic_continuous_comm [μ.IsInvInvariant] (k : C(K, ℂ))
    (hk : ∀ x y, k (x * y) = k (y * x)) (f : C(K, ℂ)) :
    continuousConvolution μ k f = continuousConvolution μ f k := by
  ext x
  change (∫ y, k y * f (y⁻¹ * x) ∂μ) = ∫ y, f y * k (y⁻¹ * x) ∂μ
  calc
    _ = ∫ y, k (x * y) * f ((x * y)⁻¹ * x) ∂μ :=
      (integral_mul_left_eq_self _ x).symm
    _ = ∫ y, k (x * y⁻¹) * f ((x * y⁻¹)⁻¹ * x) ∂μ :=
      (integral_inv_eq_self _ μ).symm
    _ = _ := by simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right, hk x, mul_comm]

private theorem cyclic_center [μ.IsInvInvariant] (k : C(K, ℂ))
    (hk : ∀ x y, k (x * y) = k (y * x)) : toL μ k ∈ center (conv μ) := by
  intro a
  have hd : DenseRange (toL μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [conv_toL, conv_toL, cyclic_continuous_comm μ k hk]

end Convolution

private theorem normalized_prob {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    IsProbabilityMeasure (normalizedHaar : Measure K) := ⟨Measure.haarMeasure_self⟩

private abbrev H := unitary ℍ

private theorem unitary_eq_sphere : (unitary ℍ : Set ℍ) = Metric.sphere 0 1 := by
  ext x
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · exact CStarRing.norm_of_mem_unitary
  · intro hx
    have hn : Quaternion.normSq x = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
    simp [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]

local instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (unitary_eq_sphere ▸ isCompact_sphere 0 1)

local instance : ConnectedSpace H := by
  apply isConnected_iff_connectedSpace.mp
  rw [unitary_eq_sphere]
  apply isConnected_sphere _ _ zero_le_one
  rw [Quaternion.rank_eq_four]
  norm_num

local instance : MeasurableSpace H := borel H
local instance : BorelSpace H := ⟨rfl⟩

private abbrev Q := ULift.{u} ℕ → H

private theorem mem_unitary_of_normSq_one {x : ℍ} (h : Quaternion.normSq x = 1) :
    x ∈ unitary ℍ := by
  simp [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]

private def qiVal : ℍ := ⟨0, 1, 0, 0⟩
private def qjVal : ℍ := ⟨0, 0, 1, 0⟩
private def qkVal : ℍ := ⟨0, 0, 0, 1⟩

private def qi : H := ⟨qiVal, mem_unitary_of_normSq_one (by
  rw [Quaternion.normSq_def']
  exact (show (0 : ℝ)^2 + 1^2 + 0^2 + 0^2 = 1 by norm_num))⟩

private def qj : H := ⟨qjVal, mem_unitary_of_normSq_one (by
  rw [Quaternion.normSq_def']
  exact (show (0 : ℝ)^2 + 0^2 + 1^2 + 0^2 = 1 by norm_num))⟩

private def qk : H := ⟨qkVal, mem_unitary_of_normSq_one (by
  rw [Quaternion.normSq_def']
  exact (show (0 : ℝ)^2 + 0^2 + 0^2 + 1^2 = 1 by norm_num))⟩

private theorem Q_noncomm : ∃ x y : Q.{u}, x * y ≠ y * x := by
  refine ⟨fun _ => qi, fun _ => qj, ?_⟩
  intro h
  have hk := congrArg (fun g : Q.{u} => ((g ⟨0⟩ : H) : ℍ).imK) h
  change ((qi : ℍ) * (qj : ℍ)).imK = ((qj : ℍ) * (qi : ℍ)).imK at hk
  simp only [Quaternion.imK_mul] at hk
  change (0 : ℝ)*0 + 1*1 - 0*0 + 0*0 = 0*0 + 0*0 - 1*1 + 0*0 at hk
  norm_num at hk

local instance : IsProbabilityMeasure (normalizedHaar : Measure Q.{u}) := normalized_prob
local instance : IsProbabilityMeasure (normalizedHaar : Measure H) := normalized_prob

private abbrev μQ : Measure Q.{u} := normalizedHaar
private abbrev μH : Measure H := normalizedHaar

private def fullCompact : PositiveCompacts Q.{u} := ⟨⟨univ, isCompact_univ⟩, by simp⟩

local instance : (μQ.{u}).IsMulRightInvariant := by
  constructor
  intro g
  let ν := Measure.map (· * g) μQ
  haveI : ν.IsMulLeftInvariant := inferInstanceAs (Measure.map (· * g) μQ).IsMulLeftInvariant
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact ((Measure.haarMeasure_eq_iff fullCompact ν).mpr measure_univ).symm

local instance : (μQ.{u}).IsInvInvariant := by
  constructor
  haveI : IsProbabilityMeasure μQ.{u}.inv :=
    Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ((Measure.haarMeasure_eq_iff fullCompact μQ.{u}.inv).mpr measure_univ).symm

private def firstCoords (n : ℕ) : Q.{u} →* (Fin n → H) where
  toFun x i := x ⟨i.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem firstCoords_continuous (n : ℕ) : Continuous (firstCoords.{u} n) := by
  apply continuous_pi
  intro i
  exact continuous_apply (⟨i.val⟩ : ULift.{u} ℕ)

private theorem firstCoords_surjective (n : ℕ) : Function.Surjective (firstCoords.{u} n) := by
  intro x
  refine ⟨fun i => if h : i.down < n then x ⟨i.down, h⟩ else 1, ?_⟩
  funext i
  change (if h : i.val < n then x ⟨i.val, h⟩ else 1) = x i
  rw [dif_pos i.isLt]

private theorem firstCoords_measurePreserving (n : ℕ) :
    MeasurePreserving (firstCoords.{u} n) μQ (Measure.pi (fun _ => μH)) := by
  have hm := (firstCoords_continuous n).measurable
  refine ⟨hm, ?_⟩
  let ν := Measure.map (firstCoords.{u} n) μQ
  letI : ν.IsMulLeftInvariant :=
    isMulLeftInvariant_map (firstCoords n).toMulHom hm (firstCoords_surjective n)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  let K : PositiveCompacts (Fin n → H) := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have hν : Measure.haarMeasure K = ν :=
    (Measure.haarMeasure_eq_iff K ν).mpr measure_univ
  have hprod : Measure.haarMeasure K = Measure.pi (fun _ => μH) :=
    (Measure.haarMeasure_eq_iff K _).mpr measure_univ
  exact hν.symm.trans hprod

private def qb : Fin 4 → H := ![1, qi, qj, qk]

private def reH (x : H) : ℝ := (x : ℍ).re

private theorem continuous_reH : Continuous reH :=
  Quaternion.continuous_re.comp continuous_subtype_val

private theorem reH_cyclic (a b : H) : reH (a * b) = reH (b * a) := by
  change ((a : ℍ) * (b : ℍ)).re = ((b : ℍ) * (a : ℍ)).re
  simp only [Quaternion.re_mul]
  ring

private theorem reH_inv (a : H) : reH a⁻¹ = reH a :=
  Quaternion.re_star (a : ℍ)

private theorem reH_one : reH 1 = 1 :=
  Quaternion.re_one

private theorem reH_qi : reH qi = 0 := rfl

private theorem qb_coordinate_identity (a b : H) :
    ∑ i : Fin 4, reH (a * qb i) * reH ((qb i)⁻¹ * b) = reH (a * b) := by
  rw [Fin.sum_univ_four]
  change reH (a * 1) * reH (1⁻¹ * b) +
    reH (a * qi) * reH (qi⁻¹ * b) + reH (a * qj) * reH (qj⁻¹ * b) +
    reH (a * qk) * reH (qk⁻¹ * b) = reH (a * b)
  simp only [mul_one, inv_one, one_mul]
  change (a : ℍ).re * (b : ℍ).re +
    ((a : ℍ) * qiVal).re * (star qiVal * (b : ℍ)).re +
    ((a : ℍ) * qjVal).re * (star qjVal * (b : ℍ)).re +
    ((a : ℍ) * qkVal).re * (star qkVal * (b : ℍ)).re =
    ((a : ℍ) * (b : ℍ)).re
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  change (a : ℍ).re * (b : ℍ).re +
    ((a : ℍ).re * 0 - (a : ℍ).imI * 1 - (a : ℍ).imJ * 0 - (a : ℍ).imK * 0) *
      (0 * (b : ℍ).re - (-1) * (b : ℍ).imI - (-0) * (b : ℍ).imJ - (-0) * (b : ℍ).imK) +
    ((a : ℍ).re * 0 - (a : ℍ).imI * 0 - (a : ℍ).imJ * 1 - (a : ℍ).imK * 0) *
      (0 * (b : ℍ).re - (-0) * (b : ℍ).imI - (-1) * (b : ℍ).imJ - (-0) * (b : ℍ).imK) +
    ((a : ℍ).re * 0 - (a : ℍ).imI * 0 - (a : ℍ).imJ * 0 - (a : ℍ).imK * 1) *
      (0 * (b : ℍ).re - (-0) * (b : ℍ).imI - (-0) * (b : ℍ).imJ - (-1) * (b : ℍ).imK) = _
  ring

set_option maxHeartbeats 650000 in
private theorem reH_orthogonality (a b : H) :
    (∫ y, reH (a * y) * reH (y⁻¹ * b) ∂μH) = reH (a * b) / 4 := by
  let f (y : H) := reH (a * y) * reH (y⁻¹ * b)
  have hc : Continuous reH := continuous_reH
  have hi (i : Fin 4) : Integrable (fun y => f (qb i * y)) μH := by
    have hf : Continuous f := (hc.comp (continuous_const.mul continuous_id)).mul
      (hc.comp (continuous_inv.mul continuous_const))
    exact (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum (y : H) : ∑ i : Fin 4, f (qb i * y) = reH (a * b) := by
    calc
      _ = ∑ i : Fin 4, reH ((y * a) * qb i) * reH ((qb i)⁻¹ * (b * y⁻¹)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [f]
        have h₁ : reH (a * (qb i * y)) = reH ((y * a) * qb i) := by
          rw [← mul_assoc, reH_cyclic (a * qb i) y, mul_assoc]
        have h₂ : reH ((qb i * y)⁻¹ * b) = reH ((qb i)⁻¹ * (b * y⁻¹)) := by
          rw [mul_inv_rev, mul_assoc, reH_cyclic y⁻¹, mul_assoc]
        rw [h₁, h₂]
      _ = reH ((y * a) * (b * y⁻¹)) := qb_coordinate_identity _ _
      _ = reH (a * b) := by
        rw [mul_assoc, ← mul_assoc a, reH_cyclic y, mul_assoc, inv_mul_cancel, mul_one]
  have heq : 4 * (∫ y, f y ∂μH) = reH (a * b) := by
    calc
      _ = ∑ i : Fin 4, (∫ y, f (qb i * y) ∂μH) := by
        simp_rw [integral_mul_left_eq_self f]
        simp only [Fin.sum_univ_four]
        ring
      _ = ∫ y, (∑ i : Fin 4, f (qb i * y)) ∂μH := (integral_finsetSum _ fun i _ => hi i).symm
      _ = reH (a * b) := by simp only [hsum, integral_const, probReal_univ, one_smul]
  apply (eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)).2
  linarith

private theorem reH_abs_le (x : H) : |reH x| ≤ 1 := by
  have hn : ‖(x : ℍ)‖ = 1 := CStarRing.norm_of_mem_unitary x.property
  have hs : Quaternion.normSq (x : ℍ) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  rw [Quaternion.normSq_def'] at hs
  change |(x : ℍ).re| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x : ℍ).imI, sq_nonneg (x : ℍ).imJ,
    sq_nonneg (x : ℍ).imK]

private def normGrowth : ℝ := 4 * ∫ y, |reH y| ∂μH

set_option maxHeartbeats 650000 in
private theorem one_lt_normGrowth : 1 < normGrowth := by
  let zVal : ℍ := ⟨3 / 5, 4 / 5, 0, 0⟩
  let z : H := ⟨zVal, mem_unitary_of_normSq_one (by
    rw [Quaternion.normSq_def']
    exact (show (3 / 5 : ℝ)^2 + (4 / 5)^2 + 0^2 + 0^2 = 1 by norm_num))⟩
  have hc := continuous_reH
  have hs := reH_orthogonality 1 1
  simp only [one_mul, mul_one, reH_inv, reH_one] at hs
  have ha : Continuous fun x => |reH x| := hc.abs
  have hm : Continuous fun x => reH x * reH x := hc.mul hc
  have hint (f : H → ℝ) (hf : Continuous f) : Integrable f μH :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : 0 < ∫ x, (|reH x| - reH x * reH x) ∂μH := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := z) (ha.sub hm) (hint _ (ha.sub hm))
    · intro x
      change 0 ≤ |reH x| - reH x * reH x
      rw [sub_nonneg, ← sq, ← sq_abs, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) (reH_abs_le x)
    · change |(3 / 5 : ℝ)| - 3 / 5 * (3 / 5) ≠ 0
      norm_num
  rw [integral_sub (hint _ ha) (hint _ hm), hs] at hpos
  unfold normGrowth
  linarith

private theorem integral_coords_prod (n : ℕ) (f : Fin n → H → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ x : Q.{u}, ∏ i : Fin n, f i (x ⟨i.val⟩) ∂μQ) = ∏ i, ∫ y, f i y ∂μH := by
  let g (z : Fin n → H) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
  have hm := firstCoords_measurePreserving.{u} n
  calc
    _ = ∫ z, g z ∂Measure.pi (fun _ => μH) := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]
      rfl
    _ = _ := integral_fintype_prod_eq_prod f

private def kernelR (n : ℕ) (x : Q.{u}) : ℝ := ∏ i : Fin n, reH (x ⟨i.val⟩)

private theorem kernelR_continuous (n : ℕ) : Continuous (kernelR.{u} n) :=
  continuous_finsetProd _ fun i _ =>
    continuous_reH.comp (continuous_apply (⟨i.val⟩ : ULift.{u} ℕ))

private theorem kernelR_cyclic (n : ℕ) (x y : Q.{u}) :
    kernelR n (x * y) = kernelR n (y * x) := by
  apply Finset.prod_congr rfl
  intro i _
  exact reH_cyclic (x ⟨i.val⟩) (y ⟨i.val⟩)

private theorem kernelR_inv (n : ℕ) (x : Q.{u}) : kernelR n x⁻¹ = kernelR n x := by
  apply Finset.prod_congr rfl
  intro i _
  exact reH_inv (x ⟨i.val⟩)

private theorem kernelR_one (n : ℕ) : kernelR n (1 : Q.{u}) = 1 := by
  change ∏ _i : Fin n, reH 1 = 1
  simp [reH_one]

private def kernel (n : ℕ) : C(Q.{u}, ℂ) :=
  ⟨fun x => (kernelR n x : ℂ), Complex.continuous_ofReal.comp (kernelR_continuous n)⟩

private def projection (n : ℕ) : C(Q.{u}, ℂ) := (4 : ℂ)^n • kernel n

private theorem kernel_bound (n : ℕ) (x : Q.{u}) : ‖kernel n x‖ ≤ 1 := by
  change ‖(kernelR n x : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, kernelR, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => reH_abs_le _)

private theorem kernel_orthogonality (n : ℕ) (a b : Q.{u}) :
    (∫ y, kernel n (a * y) * kernel n (y⁻¹ * b) ∂μQ) = kernel n (a * b) / (4 : ℂ)^n := by
  have hr : (∫ y, kernelR n (a * y) * kernelR n (y⁻¹ * b) ∂μQ) =
      kernelR n (a * b) / (4 : ℝ)^n := by
    let f (i : Fin n) (y : H) := reH (a ⟨i.val⟩ * y) * reH (y⁻¹ * b ⟨i.val⟩)
    have hf (i : Fin n) : Continuous (f i) :=
      (continuous_reH.comp (continuous_const.mul continuous_id)).mul
        (continuous_reH.comp (continuous_inv.mul continuous_const))
    calc
      _ = ∫ y : Q.{u}, ∏ i : Fin n, f i (y ⟨i.val⟩) ∂μQ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => (Finset.prod_mul_distrib).symm
      _ = ∏ i, ∫ y, f i y ∂μH := integral_coords_prod n f hf
      _ = _ := by
        simp only [f, reH_orthogonality, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
  change (∫ y, (kernelR n (a * y) : ℂ) * (kernelR n (y⁻¹ * b) : ℂ) ∂μQ) = _
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, hr, Complex.ofReal_div, Complex.ofReal_pow]
  rfl

private theorem projection_norm (n : ℕ) : ‖toL μQ.{u} (projection n)‖ = normGrowth ^ n := by
  rw [norm_toL]
  calc
    _ = (4 : ℝ)^n * ∫ y : Q.{u}, |kernelR n y| ∂μQ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change ‖(4 : ℂ)^n * (kernelR n x : ℂ)‖ = (4 : ℝ)^n * |kernelR n x|
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    _ = _ := by
      simp only [kernelR, Finset.abs_prod]
      rw [integral_coords_prod n (fun _ x => |reH x|) (fun _ => continuous_reH.abs)]
      simp [normGrowth, Finset.prod_const, mul_pow]

private theorem kernel_cyclic (n : ℕ) (x y : Q.{u}) :
    kernel n (x * y) = kernel n (y * x) :=
  congrArg Complex.ofReal (kernelR_cyclic n x y)

private theorem kernel_inv (n : ℕ) (x : Q.{u}) : kernel n x⁻¹ = kernel n x :=
  congrArg Complex.ofReal (kernelR_inv n x)

private theorem kernel_one (n : ℕ) : kernel n (1 : Q.{u}) = 1 := by
  change (kernelR n (1 : Q.{u}) : ℂ) = 1
  simp [kernelR_one]

private def translate (n : ℕ) (g : Q.{u}) : C(Q.{u}, ℂ) :=
  ⟨fun x => projection n (g⁻¹ * x), (projection n).continuous.comp
    (continuous_const.mul continuous_id)⟩

private theorem translate_one (n : ℕ) : translate n (1 : Q.{u}) = projection n := by
  ext x
  change projection n (1⁻¹ * x) = projection n x
  rw [inv_one, one_mul]

private theorem projection_center (n : ℕ) :
    toL μQ.{u} (projection n) ∈ center (conv μQ) := by
  apply cyclic_center
  intro x y
  exact congrArg (fun z : ℂ => (4 : ℂ)^n * z) (kernel_cyclic n x y)

private theorem projection_cyclic (n : ℕ) (x y : Q.{u}) :
    projection n (x * y) = projection n (y * x) :=
  congrArg (fun z : ℂ => (4 : ℂ)^n * z) (kernel_cyclic n x y)

set_option maxHeartbeats 650000 in
private theorem translate_mul (n : ℕ) (g h : Q.{u}) :
    continuousConvolution μQ (translate n g) (translate n h) = translate n (g * h) := by
  ext x
  let d := (4 : ℂ)^n
  let k : C(Q.{u}, ℂ) := kernel n
  change (∫ y, (d * k (g⁻¹ * y)) * (d * k (h⁻¹ * (y⁻¹ * x))) ∂μQ) =
    d * k ((g * h)⁻¹ * x)
  rw [← integral_mul_left_eq_self (fun y => (d * k (g⁻¹ * y)) * (d * k (h⁻¹ * (y⁻¹ * x)))) g]
  have hd : d ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = d * d * (∫ y, k y * k (y⁻¹ * (g⁻¹ * x * h⁻¹)) ∂μQ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change d * k (g⁻¹ * (g * y)) * (d * k (h⁻¹ * ((g * y)⁻¹ * x))) = _
      dsimp only [k]
      rw [inv_mul_cancel_left, mul_inv_rev, kernel_cyclic n h⁻¹]
      simp only [mul_assoc]
      ring
    _ = _ := by
      have ho : (∫ y, k y * k (y⁻¹ * (g⁻¹ * x * h⁻¹)) ∂μQ) =
          k (g⁻¹ * x * h⁻¹) / d := by
        simpa only [one_mul] using kernel_orthogonality n 1 (g⁻¹ * x * h⁻¹)
      rw [ho, kernel_cyclic n (g⁻¹ * x), mul_inv_rev, mul_assoc h⁻¹]
      field_simp
      rfl

private theorem weighted_projection (n : ℕ) (φ : StrongDual ℂ (GroupL1 μQ.{u}))
    (hφ : ∀ f : C(Q.{u}, ℂ), φ (toL μQ f) = ∫ x, f x * kernel n x ∂μQ)
    (a : GroupL1 μQ.{u}) : φ (conv μQ a (toL μQ (projection n))) = φ a := by
  have hd : DenseRange (toL μQ.{u}) :=
    ContinuousMap.toLp_denseRange ℂ μQ ℂ ENNReal.one_ne_top
  refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  rw [conv_toL, hφ, hφ, integrate_convolution]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change (∫ z, f y * ((4 : ℂ)^n * kernel n z) * kernel n (y * z) ∂μQ) = _
  have ho : (∫ z, kernel n z * kernel n (y * z) ∂μQ) = kernel n y / (4 : ℂ)^n := by
    have h := kernel_orthogonality n y 1
    simp only [mul_one, kernel_inv] at h
    simpa only [mul_comm (kernel n (y * _))] using h
  simp only [mul_assoc, integral_const_mul, ho]
  field_simp

set_option maxHeartbeats 650000 in
private theorem weighted_translate (n : ℕ) (φ : StrongDual ℂ (GroupL1 μQ.{u}))
    (hφ : ∀ f : C(Q.{u}, ℂ), φ (toL μQ f) = ∫ x, f x * kernel n x ∂μQ)
    (g : Q.{u}) : φ (toL μQ (translate n g)) = kernel n g := by
  rw [hφ]
  change (∫ y, ((4 : ℂ)^n * kernel n (g⁻¹ * y)) * kernel n y ∂μQ) = _
  have ho : (∫ y, kernel n (g⁻¹ * y) * kernel n y ∂μQ) = kernel n g / (4 : ℂ)^n := by
    simpa only [mul_one, kernel_inv] using kernel_orthogonality n g⁻¹ 1
  simp only [mul_assoc, integral_const_mul, ho]
  field_simp

private theorem translate_mul_toL (n : ℕ) (g h : Q.{u}) :
    conv μQ (toL μQ (translate n g)) (toL μQ (translate n h)) =
      toL μQ (translate n (g * h)) := by
  rw [conv_toL, translate_mul]

private theorem translate_left (n : ℕ) (g x : Q.{u}) (f : C(Q.{u}, ℂ)) :
    continuousConvolution μQ (translate n g) f x =
      continuousConvolution μQ (projection n) f (g⁻¹ * x) := by
  change (∫ y, projection n (g⁻¹ * y) * f (y⁻¹ * x) ∂μQ) =
    ∫ y, projection n y * f (y⁻¹ * (g⁻¹ * x)) ∂μQ
  rw [← integral_mul_left_eq_self (fun y => projection n (g⁻¹ * y) * f (y⁻¹ * x)) g]
  simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

private theorem translate_conjugation (n : ℕ) (g x : Q.{u}) (f : C(Q.{u}, ℂ)) :
    continuousConvolution μQ (continuousConvolution μQ (translate n g) f)
        (translate n g⁻¹) x =
      ∫ y, f y * projection n (y⁻¹ * (g⁻¹ * x * g)) ∂μQ := by
  have hid : continuousConvolution μQ (translate n g⁻¹) (projection n) = translate n g⁻¹ := by
    rw [← translate_one, translate_mul, mul_one]
  rw [continuous_conv_assoc, translate_left, cyclic_continuous_comm μQ _ (projection_cyclic n),
    continuous_conv_assoc, hid]
  change (∫ y, f y * projection n ((g⁻¹)⁻¹ * (y⁻¹ * (g⁻¹ * x))) ∂μQ) = _
  simp only [inv_inv, projection_cyclic n g, mul_assoc]

set_option maxHeartbeats 650000 in
private theorem qb_conjugation (a b : H) :
    ∑ i : Fin 4, reH (a * ((qb i)⁻¹ * b * qb i)) = 4 * reH a * reH b := by
  rw [Fin.sum_univ_four]
  change reH (a * ((1 : H)⁻¹ * b * 1)) + reH (a * (qi⁻¹ * b * qi)) +
    reH (a * (qj⁻¹ * b * qj)) + reH (a * (qk⁻¹ * b * qk)) = _
  simp only [inv_one, one_mul, mul_one]
  change ((a : ℍ) * (b : ℍ)).re +
    ((a : ℍ) * (star qiVal * (b : ℍ) * qiVal)).re +
    ((a : ℍ) * (star qjVal * (b : ℍ) * qjVal)).re +
    ((a : ℍ) * (star qkVal * (b : ℍ) * qkVal)).re = 4 * (a : ℍ).re * (b : ℍ).re
  simp only [one_mul, mul_one, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  dsimp only [qiVal, qjVal, qkVal]
  ring

private def embedBasis (n : ℕ) (σ : Fin n → Fin 4) : Q.{u} :=
  fun i => if h : i.down < n then qb (σ ⟨i.down, h⟩) else 1

private theorem embedBasis_apply {n : ℕ} (σ : Fin n → Fin 4) (i : Fin n) :
    embedBasis.{u} n σ ⟨i.val⟩ = qb (σ i) := dif_pos i.isLt

private theorem kernelR_conjugation (n : ℕ) (a b : Q.{u}) :
    ∑ σ : Fin n → Fin 4, kernelR n (a * ((embedBasis n σ)⁻¹ * b * embedBasis n σ)) =
      (4 : ℝ)^n * kernelR n a * kernelR n b := by
  let f (i : Fin n) (j : Fin 4) := reH (a ⟨i.val⟩ * ((qb j)⁻¹ * b ⟨i.val⟩ * qb j))
  calc
    _ = ∑ σ : Fin n → Fin 4, ∏ i : Fin n, f i (σ i) := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.prod_congr rfl
      intro i _
      change reH (a ⟨i.val⟩ * ((embedBasis n σ ⟨i.val⟩)⁻¹ * b ⟨i.val⟩ *
        embedBasis n σ ⟨i.val⟩)) = f i (σ i)
      rw [embedBasis_apply]
    _ = ∏ i : Fin n, ∑ j : Fin 4, f i j := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [f, qb_conjugation, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, kernelR]

private theorem kernel_conjugation (n : ℕ) (a b : Q.{u}) :
    ∑ σ : Fin n → Fin 4, kernel n (a * ((embedBasis n σ)⁻¹ * b * embedBasis n σ)) =
      (4 : ℂ)^n * kernel n a * kernel n b := by
  let z (σ : Fin n → Fin 4) := a * ((embedBasis n σ)⁻¹ * b * embedBasis n σ)
  change ∑ σ : Fin n → Fin 4, (kernelR n (z σ) : ℂ) =
    (4 : ℂ)^n * (kernelR n a : ℂ) * (kernelR n b : ℂ)
  exact_mod_cast kernelR_conjugation n a b

set_option maxHeartbeats 650000 in
private theorem continuous_basis_average (n : ℕ) (f : C(Q.{u}, ℂ)) :
    (∑ σ : Fin n → Fin 4, continuousConvolution μQ
      (continuousConvolution μQ (translate n (embedBasis n σ)) f)
      (translate n (embedBasis n σ)⁻¹)) =
      (4 : ℂ)^n • ((∫ y, f y * kernel n y ∂μQ) • projection n) := by
  ext x
  change ContinuousMap.evalCLM (R := ℂ) x (∑ σ : Fin n → Fin 4, _) = _
  rw [map_sum]
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    translate_conjugation]
  have hint (σ : Fin n → Fin 4) : Integrable (fun y : Q.{u} => f y * projection n
      (y⁻¹ * ((embedBasis n σ)⁻¹ * x * embedBasis n σ))) μQ :=
    (f.continuous.mul ((projection n).continuous.comp
      (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ (fun σ _ => hint σ)]
  calc
    _ = ∫ y, (4 : ℂ)^n * ((f y * kernel n y) * projection n x) ∂μQ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change (∑ σ : Fin n → Fin 4, f y * projection n
        (y⁻¹ * ((embedBasis n σ)⁻¹ * x * embedBasis n σ))) = _
      simp only [projection, ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, kernel_conjugation, kernel_inv]
      ring
    _ = _ := by simp only [integral_const_mul, integral_mul_const]

set_option maxHeartbeats 800000 in
private theorem basis_average (n : ℕ) (φ : StrongDual ℂ (GroupL1 μQ.{u}))
    (hφ : ∀ f : C(Q.{u}, ℂ), φ (toL μQ f) = ∫ x, f x * kernel n x ∂μQ)
    (a : GroupL1 μQ.{u}) :
    (∑ σ : Fin n → Fin 4, conv μQ (conv μQ (toL μQ (translate n (embedBasis n σ))) a)
      (toL μQ (translate n (embedBasis n σ)⁻¹))) =
      (4 : ℂ)^n • (φ a • toL μQ (projection n)) := by
  have hd : DenseRange (toL μQ.{u}) :=
    ContinuousMap.toLp_denseRange ℂ μQ ℂ ENNReal.one_ne_top
  refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  rw [hφ]
  simp only [conv_toL, ← map_sum, continuous_basis_average, map_smul]

private theorem center_projection (n : ℕ) (φ : StrongDual ℂ (GroupL1 μQ.{u}))
    (hφ : ∀ f : C(Q.{u}, ℂ), φ (toL μQ f) = ∫ x, f x * kernel n x ∂μQ)
    (b : GroupL1 μQ.{u}) (hb : b ∈ center (conv μQ)) :
    conv μQ b (toL μQ (projection n)) = φ b • toL μQ (projection n) := by
  let p := toL μQ.{u} (projection n)
  have havg := basis_average n φ hφ b
  have ht (σ : Fin n → Fin 4) : conv μQ
      (conv μQ (toL μQ (translate n (embedBasis n σ))) b)
        (toL μQ (translate n (embedBasis n σ)⁻¹)) = conv μQ b p := by
    rw [← hb (toL μQ (translate n (embedBasis n σ))), conv_assoc, translate_mul_toL,
      mul_inv_cancel, translate_one]
  simp_rw [ht] at havg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat] at havg
  have hd : (4 : ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  have he := congrArg (fun z : GroupL1 μQ.{u} => ((4 : ℂ)^n)⁻¹ • z) havg
  simpa only [smul_smul, ← mul_assoc ((4 : ℂ)^n)⁻¹, inv_mul_cancel₀ hd, one_mul, one_smul] using he

private def spike : Q.{u} := fun i => if i.down = 0 then qi else 1

private theorem qi_square_inv_re (x : H) : reH ((qi * qi)⁻¹ * x) = -reH x := by
  have h : qiVal * qiVal = (-1 : ℍ) := by
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
      dsimp only [qiVal] <;> norm_num
  change (star (qiVal * qiVal) * (x : ℍ)).re = -(x : ℍ).re
  rw [h, star_neg, star_one, neg_one_mul, Quaternion.re_neg]

private theorem kernel_spike (n : ℕ) : kernel (n + 1) (spike : Q.{u}) = 0 := by
  change (kernelR (n + 1) (spike : Q.{u}) : ℂ) = 0
  rw [kernelR, Fin.prod_univ_succ]
  change ((reH qi * ∏ i : Fin n, reH (spike.{u} ⟨i.succ.val⟩) : ℝ) : ℂ) = 0
  simp [reH_qi]

private theorem translate_spike_square (n : ℕ) :
    translate (n + 1) (spike.{u} * spike) = -projection (n + 1) := by
  ext x
  have hr : kernelR (n + 1) ((spike * spike)⁻¹ * x) = -kernelR (n + 1) x := by
    simp only [kernelR, Fin.prod_univ_succ]
    change reH ((qi * qi)⁻¹ * x ⟨0⟩) *
        (∏ i : Fin n, reH ((spike ⟨i.succ.val⟩ * spike ⟨i.succ.val⟩)⁻¹ * x ⟨i.succ.val⟩)) =
      -(reH (x ⟨0⟩) * ∏ i : Fin n, reH (x ⟨i.succ.val⟩))
    simp only [qi_square_inv_re, spike, Fin.val_succ, Nat.succ_ne_zero, if_false,
      mul_one, inv_one, one_mul, neg_mul]
  change (4 : ℂ)^(n + 1) * (kernelR (n + 1) ((spike * spike)⁻¹ * x) : ℂ) =
    -((4 : ℂ)^(n + 1) * (kernelR (n + 1) x : ℂ))
  rw [hr, Complex.ofReal_neg, mul_neg]

set_option maxHeartbeats 800000 in
private theorem quaternion_block_family :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, ∃ (p : GroupL1 μQ.{u}) (φ : StrongDual ℂ (GroupL1 μQ.{u})),
      p ∈ center (conv μQ) ∧ c ^ n ≤ ‖p‖ ∧ ‖φ‖ ≤ 1 ∧ φ p = 1 ∧
      ∀ a ∈ bicommutant (conv μQ), conv μQ a p = φ a • p := by
  refine ⟨normGrowth, one_lt_normGrowth, fun n => ?_⟩
  let p := toL μQ.{u} (projection (n + 1))
  let q := toL μQ.{u} (translate (n + 1) spike)
  obtain ⟨φ, hφnorm, hφ⟩ := weightedIntegral μQ.{u} (kernel (n + 1)) (kernel_bound (n + 1))
  have hp : p ∈ center (conv μQ) := projection_center (n + 1)
  have hφp : φ p = 1 := by
    simpa only [translate_one, kernel_one] using weighted_translate (n + 1) φ hφ 1
  have hφq : φ q = 0 := (weighted_translate (n + 1) φ hφ spike).trans (kernel_spike n)
  have hpq : conv μQ p q = q := by
    dsimp only [p, q]
    rw [← translate_one, translate_mul_toL, one_mul]
  have hqq : conv μQ q q = -p := by
    dsimp only [p, q]
    rw [translate_mul_toL, translate_spike_square, map_neg]
  refine ⟨p, φ, hp, ?_, hφnorm, hφp, ?_⟩
  · change normGrowth ^ n ≤ ‖toL μQ.{u} (projection (n + 1))‖
    rw [projection_norm, pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans one_lt_normGrowth.le) n)
      one_lt_normGrowth.le
  · exact center_block_eigen (conv μQ) (conv_assoc μQ) p q φ hp hpq hqq hφp hφq
      (center_projection (n + 1) φ hφ) (weighted_projection (n + 1) φ hφ)
      (weighted_trace μQ _ (kernel_cyclic (n + 1)) φ hφ)

private theorem quaternion_obstruction :
    ¬ amenableSubalgebra (conv μQ.{u}) (bicommutant (conv μQ.{u})) := by
  apply obstruction _ (conv_assoc μQ)
  intro R
  obtain ⟨c, hc, hfamily⟩ := quaternion_block_family
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hc
  obtain ⟨p, φ, hp, hnorm, hφ, hφp, heig⟩ := hfamily n
  exact ⟨p, φ, hp, hn.trans_le hnorm, hφ, hφp, heig⟩

private theorem counterexample : ¬ (type_of% @OMA.S_mo_513616.main) := by
  intro h
  exact quaternion_obstruction (h Q Q_noncomm)

end OMA.Mo513616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513616.main) := OMA.Mo513616.counterexample

end Work
