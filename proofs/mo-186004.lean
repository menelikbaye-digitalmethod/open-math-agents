import OMAStatements.S_mo_186004

/-! A trace bound on the orthogonal complement, followed by invariant averaging and Markov’s inequality. -/

section
namespace FelixProj
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Distance of the affine translate x+L to the kernel K, or equivalently the
 distance of its orthogonal image in Kᗮ from the origin. -/
def distVal (L K : Submodule ℝ E) (x : E) : ℝ := ‖(L ⊔ K)ᗮ.orthogonalProjectionOnto x‖

end
end FelixProj
end

section
namespace FelixProj
open MeasureTheory
noncomputable section

/-- The usual gap topology, induced by the operator norm on orthogonal projectors. -/
def planeTop (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    TopologicalSpace (Submodule ℝ E) :=
  TopologicalSpace.induced (fun K : Submodule ℝ E => (K.starProjection : E →L[ℝ] E)) inferInstance

/-- Borel sets of the space of subspaces. -/
def planeSigma (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSpace (Submodule ℝ E) := @borel _ (planeTop E)

end
end FelixProj
end

section
namespace FelixProj
open scoped InnerProductSpace RealInnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of projected squared lengths of a full orthonormal basis of the
larger subspace gives the dimension of the nested subspace. -/
lemma sum_dist_sq (L K : Submodule ℝ E) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ Lᗮ) :
    ∑ i, distVal L K (b i : E)^2 = (finrank ℝ (L ⊔ K)ᗮ : ℝ) := by
  let W := (L ⊔ K)ᗮ
  let c := stdOrthonormalBasis ℝ W
  have hW : W ≤ Lᗮ := Submodule.orthogonal_le le_sup_left
  have h (j : Fin (finrank ℝ W)) : ∑ i, ⟪(c j : E), (b i : E)⟫_ℝ^2 = 1 := by
    let v : Lᗮ := ⟨c j,hW (c j).property⟩
    change ∑ i, ⟪v,b i⟫_ℝ^2 = 1
    rw [b.sum_sq_inner_left]
    change ‖c j‖^2 = 1
    rw [c.norm_eq_one, one_pow]
  change ∑ i, ‖W.orthogonalProjectionOnto (b i : E)‖^2 = (finrank ℝ W : ℝ)
  simp_rw [← c.sum_sq_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [Finset.sum_comm]
  simp_rw [h]
  simp

lemma sum_loss_le (L K : Submodule ℝ E) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ Lᗮ) :
    ∑ i, (1 - distVal L K (b i : E)^2) ≤ (finrank ℝ K : ℝ) := by
  have hm : finrank ℝ Lᗮ = m := by simpa using finrank_eq_card_basis b.toBasis
  have hL := L.finrank_add_finrank_orthogonal
  have hLK := (L ⊔ K).finrank_add_finrank_orthogonal
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L K
  rw [Finset.sum_sub_distrib, sum_dist_sq L K b]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  rw [sub_le_iff_le_add]
  exact_mod_cast (show m ≤ finrank ℝ K + finrank ℝ (L ⊔ K)ᗮ by omega)

end FelixProj
end

section
namespace FelixProj
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma distVal_map (g : E ≃ₗᵢ[ℝ] E) (L K : Submodule ℝ E) (x : E) :
    distVal (L.map g.toLinearEquiv.toLinearMap) (K.map g.toLinearEquiv.toLinearMap) (g x) =
      distVal L K x := by
  change ‖((L.map _ ⊔ K.map _)ᗮ).starProjection (g x)‖ = ‖(L ⊔ K)ᗮ.starProjection x‖
  have hs : (L.map g.toLinearEquiv.toLinearMap ⊔ K.map g.toLinearEquiv.toLinearMap)ᗮ =
      (L ⊔ K)ᗮ.map g.toLinearEquiv.toLinearMap := by
    rw [← Submodule.map_sup, Submodule.map_orthogonal_equiv]
  exact (congrArg (fun P : Submodule ℝ E => ‖P.starProjection (g x)‖) hs).trans <|
    (congrArg norm ((g.toLinearIsometry.map_starProjection (L ⊔ K)ᗮ x).symm)).trans (g.norm_map _)

omit [FiniteDimensional ℝ E] in
lemma exists_isometry_fix (L : Submodule ℝ E) (x y : Lᗮ) (h : ‖x‖ = ‖y‖) :
    ∃ g : E ≃ₗᵢ[ℝ] E, L.map g.toLinearEquiv.toLinearMap = L ∧ g (x : E) = (y : E) := by
  let g := (ℝ ∙ ((x : E) - (y : E)))ᗮ.reflection
  have hfix (v : E) (hv : v ∈ L) : g v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact Lᗮ.sub_mem x.property y.property v hv
  refine ⟨g, le_antisymm ?_ ?_, Submodule.reflection_sub h⟩
  · rintro v ⟨u,hu,rfl⟩
    change g u ∈ L
    rwa [hfix u hu]
  · intro v hv
    exact ⟨v,hv,hfix v hv⟩

end FelixProj
end

section
namespace FelixProj
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projected_affine_isLeast (L K : Submodule ℝ E) (x : E) :
    IsLeast (Set.range (fun l : L => ‖Kᗮ.orthogonalProjectionOnto (x + (l : E))‖))
      (distVal L K x) := by
  let W := L ⊔ K
  have hLK : L ≤ W := le_sup_left
  have hK : K ≤ W := le_sup_right
  have hperp : Wᗮ ≤ Kᗮ := Submodule.orthogonal_le hK
  constructor
  · obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp
      (W.starProjection_apply_mem x : W.starProjection x ∈ L ⊔ K)
    refine ⟨⟨-a,L.neg_mem ha⟩,?_⟩
    have hsum : x + -a = b + Wᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, ← hab]
      abel
    change ‖Kᗮ.orthogonalProjectionOnto (x + -a)‖ = ‖Wᗮ.orthogonalProjectionOnto x‖
    rw [hsum,map_add,Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hb,zero_add]
    exact Kᗮ.norm_orthogonalProjectionOnto_apply (hperp (Wᗮ.starProjection_apply_mem x))
  · rintro _ ⟨l,rfl⟩
    have hzero : Wᗮ.orthogonalProjectionOnto (l:E) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (hLK l.prop)
    have hnorm := Wᗮ.norm_orthogonalProjectionOnto_apply_le (Kᗮ.starProjection (x+(l:E)))
    rw [Submodule.orthogonalProjectionOnto_starProjection_of_le hperp, map_add, hzero,add_zero] at hnorm
    exact hnorm

theorem projected_affine_inf (L K : Submodule ℝ E) (x : E) :
    sInf (Set.range (fun l : L => ‖Kᗮ.orthogonalProjectionOnto (x + (l : E))‖)) =
      distVal L K x :=
  (projected_affine_isLeast L K x).csInf_eq

end
end FelixProj
end

section
namespace FelixProj
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : TopologicalSpace (Submodule ℝ E) := planeTop E
local instance : MeasurableSpace (Submodule ℝ E) := planeSigma E
local instance : BorelSpace (Submodule ℝ E) := ⟨rfl⟩

theorem projected_norm_continuous (v : E) :
    Continuous (fun K : Submodule ℝ E => ‖Kᗮ.orthogonalProjectionOnto v‖) := by
  have h : Continuous (fun K : Submodule ℝ E => K.starProjection) :=
    continuous_induced_dom
  have h' : Continuous (fun K : Submodule ℝ E => ‖v - K.starProjection v‖) :=
    (continuous_const.sub (h.clm_apply continuous_const)).norm
  convert h' using 1
  funext K
  change ‖Kᗮ.starProjection v‖ = ‖v - K.starProjection v‖
  rw [Submodule.starProjection_orthogonal_val]

theorem dist_upperSemicontinuous (L : Submodule ℝ E) (x : E) :
    UpperSemicontinuous (fun K : Submodule ℝ E => distVal L K x) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  have hopen (l : L) : IsOpen {K : Submodule ℝ E | ‖Kᗮ.orthogonalProjectionOnto (x+(l:E))‖ < r} :=
    isOpen_lt (projected_norm_continuous _) continuous_const
  convert isOpen_iUnion hopen using 1
  ext K
  change distVal L K x < r ↔ K ∈ ⋃ l : L, {V : Submodule ℝ E | ‖Vᗮ.orthogonalProjectionOnto (x+(l:E))‖ < r}
  rw [Set.mem_iUnion]
  have hm := projected_affine_isLeast L K x
  constructor
  · intro h
    obtain ⟨l,hl⟩ := hm.1
    refine ⟨l, ?_⟩
    exact hl.trans_lt h
  · rintro ⟨l,hl⟩
    exact (hm.2 ⟨l,rfl⟩).trans_lt hl

theorem dist_measurable (L : Submodule ℝ E) (x : E) :
    Measurable (fun K : Submodule ℝ E => distVal L K x) :=
  (dist_upperSemicontinuous L x).measurable

end
end FelixProj
end

section
namespace FelixProj
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : TopologicalSpace (Submodule ℝ E) := planeTop E
local instance : MeasurableSpace (Submodule ℝ E) := planeSigma E
local instance : BorelSpace (Submodule ℝ E) := ⟨rfl⟩

theorem rotate_continuous (g : E ≃ₗᵢ[ℝ] E) :
    Continuous (fun K : Submodule ℝ E => K.map g.toLinearEquiv.toLinearMap) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun K : Submodule ℝ E => K.starProjection) :=
    continuous_induced_dom
  have hc : Continuous (fun K : Submodule ℝ E =>
      g.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (K.starProjection.comp g.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :=
    continuous_const.clm_comp (h.clm_comp continuous_const)
  convert hc using 1
  funext K
  ext v
  exact Submodule.starProjection_map_apply g K v

theorem rotate_measurable (g : E ≃ₗᵢ[ℝ] E) :
    Measurable (fun K : Submodule ℝ E => K.map g.toLinearEquiv.toLinearMap) :=
  (rotate_continuous g).measurable

end
end FelixProj
end

section
namespace FelixProj
open MeasureTheory Module Filter
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance : MeasurableSpace (Submodule ℝ E) := planeSigma E

/-- Integrating the deterministic trace bound over a rotationally invariant law. -/
theorem probability_bound (L : Submodule ℝ E) (x : Lᗮ) (hx : ‖x‖ = 1)
    (μ : Measure (Submodule ℝ E)) [IsProbabilityMeasure μ]
    (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, MeasurePreserving (fun K : Submodule ℝ E => K.map g.toLinearEquiv.toLinearMap) μ μ)
    (hMeas : ∀ y : E, Measurable (fun K : Submodule ℝ E => distVal L K y))
    {k : ℕ} (hk : ∀ᵐ (K : Submodule ℝ E) ∂μ, finrank ℝ K ≤ k) {ε : ℝ} (he : 0≤ε) (he' : ε<1) :
    μ.real {K | distVal L K (x:E) ≤ ε} ≤ k / ((finrank ℝ Lᗮ : ℝ) * (1-ε^2)) := by
  let b := stdOrthonormalBasis ℝ Lᗮ
  let loss (v : Lᗮ) (K : Submodule ℝ E) : ℝ := 1-distVal L K (v:E)^2
  have hlen (K : Submodule ℝ E) (v : Lᗮ) (hv : ‖v‖=1) : 0≤loss v K := by
    have hle := (L ⊔ K)ᗮ.norm_orthogonalProjectionOnto_apply_le (v:E)
    change distVal L K (v:E) ≤ ‖v‖ at hle
    have hnn : 0≤distVal L K (v:E) := norm_nonneg _
    dsimp only [loss]
    nlinarith
  have hmes (v : Lᗮ) : Measurable (loss v) := measurable_const.sub ((hMeas v).pow_const 2)
  have hint (v : Lᗮ) (hv : ‖v‖=1) : Integrable (loss v) μ := by
    apply Integrable.of_bound (hmes v).aestronglyMeasurable 1
    filter_upwards with K
    rw [Real.norm_eq_abs,abs_of_nonneg (hlen K v hv)]
    dsimp [loss]
    nlinarith [sq_nonneg (distVal L K (v:E))]
  have hsame (v : Lᗮ) (hv : ‖v‖=1) : ∫ K, loss v K ∂μ = ∫ K, loss x K ∂μ := by
    obtain ⟨g,hL,hgx⟩ := exists_isometry_fix L x v (hx.trans hv.symm)
    let T := fun K : Submodule ℝ E => K.map g.toLinearEquiv.toLinearMap
    have hg : MeasurePreserving T μ μ := hinv g
    calc
      ∫ K, loss v K ∂μ = ∫ K, loss v K ∂(Measure.map T μ) := by rw [hg.map_eq]
      _ = ∫ K, loss v (T K) ∂μ := integral_map hg.measurable.aemeasurable (hmes v).aestronglyMeasurable
      _ = ∫ K, loss x K ∂μ := by
        apply integral_congr_ae
        filter_upwards with K
        have h := distVal_map g L K (x:E)
        rw [hL,hgx] at h
        exact congrArg (fun u : ℝ => 1-u^2) h
  have htrace : (finrank ℝ Lᗮ : ℝ) * (∫ K, loss x K ∂μ) ≤ k := by
    calc
      _ = ∑ i, ∫ K, loss (b i) K ∂μ := by simp [hsame _ (b.norm_eq_one _)]
      _ = ∫ K, ∑ i, loss (b i) K ∂μ := (integral_finsetSum _ fun i _ => hint _ (b.norm_eq_one i)).symm
      _ ≤ ∫ _ : Submodule ℝ E, (k:ℝ) ∂μ := by
        apply integral_mono_ae (integrable_finsetSum _ fun i _ => hint _ (b.norm_eq_one i)) (integrable_const _)
        filter_upwards [hk] with K hK
        exact (sum_loss_le L K b).trans (by exact_mod_cast hK)
      _ = k := by simp
  have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun K => hlen K x hx) (hint x hx) (1-ε^2)
  have hset : {K | 1-ε^2≤loss x K} = {K | distVal L K (x:E)≤ε} := by
    ext K
    change (1-ε^2≤1-distVal L K (x:E)^2) ↔ _
    have hd : 0≤distVal L K (x:E) := norm_nonneg _
    constructor <;> intro h
    · change distVal L K (x:E)≤ε
      nlinarith [sq_nonneg (ε-distVal L K (x:E))]
    · change distVal L K (x:E)≤ε at h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg he hd)]
  rw [hset] at hM
  have hn : 0 < finrank ℝ Lᗮ := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨x,fun h => by simp [h] at hx⟩
  have hm : 0<(finrank ℝ Lᗮ : ℝ) := by exact_mod_cast hn
  have he2 : 0<1-ε^2 := by nlinarith [mul_pos (sub_pos.mpr he') (by linarith : 0<1+ε)]
  apply (le_div_iff₀ (mul_pos hm he2)).mpr
  calc
    _ = (finrank ℝ Lᗮ:ℝ)*((1-ε^2)*μ.real {K | distVal L K (x:E)≤ε}) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hM hm.le).trans htrace

end
end FelixProj
end

section
namespace FelixProj
open Filter Topology

lemma decay_of_dimension_bound {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (d k : ℕ → ℕ) (p : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, (d n : ℝ) ≤ C * Real.sqrt n)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ C * Real.sqrt n)
    (hp : ∀ᶠ n in atTop, p n ≤ (k n : ℝ) /
      (((n : ℝ) - (d n : ℝ)) * (1-((n : ℝ)^(-c))^2))) :
    ∀ᶠ n in atTop, p n ≤ 4*C / Real.sqrt n := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)^(-c))^2) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2
  filter_upwards [hd,hk,hp,hs.eventually_ge_atTop (2*C), ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (1:ℕ)] with n hd hk hp hlarge hsmall hn
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 hN
  have hsq := Real.sq_sqrt hN.le
  have hd' : (n:ℝ)/2 ≤ (n:ℝ)-d n := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge hr.le]
  have hden : (n:ℝ)/4 ≤ ((n:ℝ)-d n) * (1-((n:ℝ)^(-c))^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ 1-((n:ℝ)^(-c))^2 by linarith),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-((n:ℝ)^(-c))^2 by linarith) (show 0 ≤ (n:ℝ)/2 by positivity)]
  refine hp.trans ((div_le_div_iff₀ (by linarith : 0<((n:ℝ)-d n)*(1-((n:ℝ)^(-c))^2)) hr).2 ?_)
  calc
    (k n : ℝ)*Real.sqrt n ≤ (C*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_right hk hr.le
    _ = C*(n:ℝ) := by rw [mul_assoc, ← sq, hsq]
    _ ≤ 4*C*(((n:ℝ)-d n)*(1-((n:ℝ)^(-c))^2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hden hC]

end FelixProj
end

section
namespace FelixProj
open MeasureTheory Module Filter
open scoped InnerProductSpace Topology
noncomputable section
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
local instance {n : ℕ} : MeasurableSpace (Submodule ℝ (Ambient n)) := planeSigma (Ambient n)

/-- Actual distance from zero to the image of the affine plane x+L under
orthogonal projection onto the complement of K. K is the kernel. -/
def projectedDist {n : ℕ} (L K : Submodule ℝ (Ambient n)) (x : Ambient n) : ℝ :=
  sInf (Set.range (fun l : L => ‖Kᗮ.orthogonalProjectionOnto (x + (l : Ambient n))‖))

/-- Haar-uniformity on the Grassmannian of k-planes: fixed dimension and
invariance in law under every ambient real orthogonal transformation. -/
def uniformKernel {n : ℕ} (μ : Measure (Submodule ℝ (Ambient n))) (k : ℕ) : Prop :=
  (∀ᵐ (K : Submodule ℝ (Ambient n)) ∂μ, finrank ℝ K = k) ∧
  ∀ g : Ambient n ≃ₗᵢ[ℝ] Ambient n,
    Measure.map (fun K : Submodule ℝ (Ambient n) => K.map g.toLinearEquiv.toLinearMap) μ = μ

def tail {n : ℕ} (μ : Measure (Submodule ℝ (Ambient n))) (L : Submodule ℝ (Ambient n))
    (x : Ambient n) (t : ℝ) : ℝ := μ.real {K | projectedDist L K x ≤ t}

/-- All affine dimensions and codimensions, followed by the polynomial tail
asked for when both dimensions are O(sqrt n). -/
def fullAnswer : Prop :=
  (∀ (n : ℕ) (L : Submodule ℝ (Ambient n)) (x : Lᗮ), ‖x‖=1 →
    ∀ (μ : Measure (Submodule ℝ (Ambient n))), IsProbabilityMeasure μ →
    ∀ (k : ℕ), uniformKernel μ k → ∀ ε : ℝ, 0≤ε → ε<1 →
      tail μ L x ε ≤ k / (((n:ℝ) - (finrank ℝ L : ℝ))*(1-ε^2))) ∧
  (∀ (L : (n : ℕ) → Submodule ℝ (Ambient n)) (x : (n : ℕ) → (L n)ᗮ)
     (μ : (n : ℕ) → Measure (Submodule ℝ (Ambient n))) (k : ℕ → ℕ) (C c : ℝ),
    0≤C → 0<c → (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, uniformKernel (μ n) (k n)) →
    (∀ᶠ n in atTop, ‖x n‖=1) →
    (∀ᶠ n in atTop, (finrank ℝ (L n) : ℝ) ≤ C*Real.sqrt n) →
    (∀ᶠ n in atTop, (k n : ℝ) ≤ C*Real.sqrt n) →
    ∀ᶠ n : ℕ in atTop, tail (μ n) (L n) (x n) ((n:ℝ)^(-c)) ≤ (n:ℝ)^(-(1/3:ℝ)))

end
end FelixProj
end

section
namespace FelixProj
open Filter MeasureTheory Module
open scoped InnerProductSpace Topology
noncomputable section
local instance {n : ℕ} : MeasurableSpace (Submodule ℝ (Ambient n)) := planeSigma (Ambient n)

private theorem finite_bound (n : ℕ) (L : Submodule ℝ (Ambient n)) (x : Lᗮ) (hx : ‖x‖=1)
    (μ : Measure (Submodule ℝ (Ambient n))) [IsProbabilityMeasure μ] (k : ℕ) (hu : uniformKernel μ k)
    {t:ℝ} (ht : 0≤t) (ht' : t<1) :
    tail μ L x t ≤ k / (((n:ℝ)-(finrank ℝ L:ℝ))*(1-t^2)) := by
  have h := probability_bound L x hx μ (fun g => ⟨rotate_measurable g, hu.2 g⟩)
    (dist_measurable L) (hu.1.mono fun K hK => hK.le) ht ht'
  have hn : finrank ℝ (Ambient n)=n := by simp [Ambient]
  have hd : (finrank ℝ Lᗮ:ℝ)=(n:ℝ)-(finrank ℝ L:ℝ) := by
    have htot := L.finrank_add_finrank_orthogonal
    rw [hn] at htot
    exact eq_sub_of_add_eq' (by exact_mod_cast htot)
  simpa only [tail,projectedDist,projected_affine_inf,hd] using h

theorem answer : fullAnswer := by
  constructor
  · intro n L x hx μ hprob k hu t ht ht'
    let := hprob
    exact finite_bound n L x hx μ k hu ht ht'
  · intro L x μ k C c hC hc hprob hu hx hd hk
    let (n : ℕ) := hprob n
    let p := fun n : ℕ => tail (μ n) (L n) (x n) ((n:ℝ)^(-c))
    have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-c)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hp : ∀ᶠ n : ℕ in atTop, p n ≤ (k n : ℝ) /
      (((n:ℝ)-(finrank ℝ (L n):ℝ))*(1-((n:ℝ)^(-c))^2)) := by
      filter_upwards [hx,ht.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n h1 h2
      exact finite_bound n (L n) (x n) h1 (μ n) (k n) (hu n) (by positivity) h2
    have hdec := decay_of_dimension_bound hC hc (fun n => finrank ℝ (L n)) k p hd hk hp
    have hlarge : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [hdec,hlarge.eventually_ge_atTop (4*C),eventually_gt_atTop (0:ℕ)] with n h hl hn
    refine h.trans ((div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))).mpr ?_)
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (by exact_mod_cast hn : 0<(n:ℝ))]
    convert hl using 1
    norm_num

end
end FelixProj
end

theorem OMA.solution : type_of% @OMA.S_mo_186004.main := FelixProj.answer
