import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2
import Mathlib

/-!
# Sturm bounds and integer tests for the degree-one theta estimate

The norm to level one gives the characteristic-zero Sturm bound for weight-two
cusp forms of level Gamma0(N). Their dimension is at most the index divided by
six, minus one, with natural subtraction. At a proper level the quotient of the norm
by the original cusp form tends to zero at infinity, providing the extra order.
From a rational spanning set, select a basis. If the Euler coefficients
violate a Fourier relation, an integer relation witnesses the failure on at
most one more index than the dimension. All but one index may be taken in
the initial Sturm interval. This is a bounded-support test for an infinite
sequence and the exceptional index can be arbitrarily large.

The three analytic lemmas following the finite-dimensional reconstruction adapt
the cusp-to-theta argument of PR 146857 to any number field. The classical
arithmetic background is the modularity theorem of Breuil, Conrad, Diamond and
Taylor (JAMS 14, 2001, Theorem A).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2

open Filter Asymptotics Complex UpperHalfPlane Finset Set
open scoped MatrixGroups ModularForm Topology

/-- The anchor observations depend only on the functionals and work for every target vector. -/
theorem exists_anchors {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ℓ : I → V →ₗ[K] K) :
    ∃ s : Finset I, s.card ≤ Module.finrank K V ∧
      ∀ v w : V, (∀ i ∈ s, ℓ i v = ℓ i w) → ∀ i, ℓ i v = ℓ i w := by
  classical
  obtain ⟨T, ht, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range ℓ)
  choose j hj using (fun x : ↥T => ht x.property)
  let s := Finset.univ.image j
  refine ⟨s, ?_, ?_⟩
  · calc s.card ≤ Fintype.card ↥T := by simpa [s] using (Finset.card_image_le (f := j) (s := univ))
         _ = Module.finrank K (Submodule.span K (Set.range ℓ)) := by simpa using hcard
         _ ≤ Module.finrank K V := by
           simpa [Module.finrank_linearMap] using (Submodule.finrank_le (Submodule.span K (Set.range ℓ)))
  · intro v w hs i
    let E : (V →ₗ[K] K) →ₗ[K] K := LinearMap.applyₗ (R := K) (v-w)
    have hsub : Submodule.span K (Set.range ℓ) ≤ LinearMap.ker E := by
      rw [← hspan, Submodule.span_le]
      intro x hx
      let y : ↥T := ⟨x,hx⟩
      have he : ℓ (j y) v = ℓ (j y) w := hs (j y) (mem_image.mpr ⟨y, mem_univ _, rfl⟩)
      change x (v-w) = 0
      have hj' : ℓ (j y) = x := hj y
      rw [← hj', map_sub, he, sub_self]
    have hi := hsub (Submodule.subset_span (Set.mem_range_self i))
    change ℓ i (v - w) = 0 at hi
    exact sub_eq_zero.mp (by simpa only [map_sub] using hi)

theorem sample_from_relations {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ℓ : I → V →ₗ[K] K) (a : I → K) (s : Finset I)
    (h : ∀ c : ↥s → K, (∀ v : V, ∑ i, c i * ℓ i.val v = 0) →
      ∑ i, c i * a i.val = 0) : ∃ v : V, ∀ i ∈ s, ℓ i v = a i := by
  classical
  let E : V →ₗ[K] (↥s → K) := LinearMap.pi (fun i => ℓ i.val)
  let t : ↥s → K := fun i => a i
  suffices ht : t ∈ LinearMap.range E by
    obtain ⟨v, hv⟩ := ht
    exact ⟨v, fun i hi => congrFun hv ⟨i,hi⟩⟩
  by_contra hn
  let W := LinearMap.range E
  have hnt : W.mkQ t ≠ 0 := by
    intro hz
    have hk : t ∈ LinearMap.ker W.mkQ := hz
    rw [Submodule.ker_mkQ] at hk
    exact hn hk
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hnt
  let L := φ.comp W.mkQ
  let c : ↥s → K := fun i => L (Pi.single i 1)
  have he (z : ↥s → K) : L z = ∑ i, c i * z i := by
    calc L z = L (∑ i, Pi.single i (z i)) := congrArg L (Finset.univ_sum_single z).symm
         _ = _ := by
           rw [map_sum]
           apply Finset.sum_congr rfl
           intro i _
           have hi : Pi.single i (z i) = z i • Pi.single i (1:K) := by
             ext j
             by_cases h : j = i <;> simp [h]
           rw [hi, map_smul]
           exact mul_comm _ _
  have hzero := h c (fun v => by
    change ∑ i, c i * E v i = 0
    rw [← he]
    change φ (W.mkQ (E v)) = 0
    have hm : E v ∈ LinearMap.ker W.mkQ := by
      rw [Submodule.ker_mkQ]
      exact ⟨v,rfl⟩
    rw [show W.mkQ (E v) = 0 from hm, map_zero])
  change ∑ i, c i * t i = 0 at hzero
  rw [← he] at hzero
  exact one_ne_zero (hφ.symm.trans hzero)

/-- When a distinguished set already determines every observation, each integer
relation needs at most one index outside it. -/
theorem match_from_anchored_relations {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq I] [Nonempty I] (ℓ : I → V →ₗ[K] K) (a : I → K) (P : Set I)
    (hP : ∀ v w : V, (∀ i ∈ P, ℓ i v = ℓ i w) → ∀ i, ℓ i v = ℓ i w)
    (h : ∀ T : Finset I, (∀ i ∈ T, i ∈ P) → T.card ≤ Module.finrank K V →
      ∀ i : I, ∀ c : ↥(insert i T) → K,
        (∀ v : V, ∑ j, c j * ℓ j.val v = 0) → ∑ j, c j * a j.val = 0) :
    ∃ v : V, ∀ i, ℓ i v = a i := by
  classical
  obtain ⟨U, hU, hdet⟩ := exists_anchors (fun i : ↥P => ℓ i.val)
  let T := U.map (Function.Embedding.subtype P)
  have hmem : ∀ i ∈ T, i ∈ P := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hsize : T.card ≤ Module.finrank K V := by simpa [T] using hU
  have hex (i : I) := sample_from_relations ℓ a (insert i T) (h T hmem hsize i)
  obtain ⟨v, hv⟩ := hex (Classical.choice ‹Nonempty I›)
  refine ⟨v, fun i => ?_⟩
  obtain ⟨w, hw⟩ := hex i
  have hmatch : ∀ j ∈ P, ℓ j v = ℓ j w := by
    intro j hj
    apply hdet v w _ ⟨j,hj⟩
    intro j hj
    have hT : j.val ∈ T := Finset.mem_map.mpr ⟨j, hj, rfl⟩
    exact (hv _ (Finset.mem_insert_of_mem hT)).trans (hw _ (Finset.mem_insert_of_mem hT)).symm
  exact (hP v w hmatch i).trans (hw i (Finset.mem_insert_self ..))

open scoped ModularForm MatrixGroups in
theorem fourier_functional {N : ℕ} [NeZero N] (n : ℕ) :
    ∃ ℓ : CuspForm (CongruenceSubgroup.Gamma0 N) 2 →ₗ[ℂ] ℂ,
      ∀ f, ℓ f = (UpperHalfPlane.qExpansion 1 f).coeff n := by
  have hp : (1:ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  refine ⟨{ toFun := fun f => (UpperHalfPlane.qExpansion 1 f).coeff n
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    change (UpperHalfPlane.qExpansion 1 (⇑f + ⇑g)).coeff n = _
    rw [ModularForm.qExpansion_add one_pos hp f g, map_add]
  · intro a f
    change (UpperHalfPlane.qExpansion 1 (a • ⇑f)).coeff n = _
    rw [ModularForm.qExpansion_smul one_pos hp a f, map_smul]
    rfl


private theorem common_denominator {J : Type*} [Fintype J] (c : J → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : J → ℤ, ∀ j, (z j : ℚ) = D * c j := by
  classical
  let D := ∏ j, (c j).den
  refine ⟨D, Finset.prod_pos (fun j _ => (c j).den_pos), fun j => (c j).num * (D/(c j).den : ℕ), ?_⟩
  intro j
  have hd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨b, hb⟩ := hd
  change (((c j).num * (D / (c j).den : ℕ) : ℤ) : ℚ) = D * c j
  rw [hb, Nat.mul_div_cancel_left _ (c j).den_pos]
  have hnum : (c j).num = (c j) * (c j).den :=
    (div_eq_iff (by exact_mod_cast (c j).den_ne_zero)).mp (c j).num_div_den
  push_cast
  rw [hnum]
  ring

/-- In a space with a rational Fourier basis and integral target coefficients,
it suffices to test integral relations on at most d+1 indices. The reconstructed
vector can itself be taken to be a rational combination of the given basis. -/
theorem rational_match_from_integer_relations {I V : Type*} [DecidableEq I] [Nonempty I] [AddCommGroup V] [Module ℂ V]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ V) (ℓ : I → V →ₗ[ℂ] ℂ) (a : I → ℤ)
    (q : Fin d → I → ℚ) (hq : ∀ j i, ℓ i (B j) = (q j i : ℂ))
    (P : Set I) (hP : ∀ v w : V, (∀ i ∈ P, ℓ i v = ℓ i w) → ∀ i, ℓ i v = ℓ i w)
    (h : ∀ T : Finset I, (∀ i ∈ T, i ∈ P) → T.card ≤ d → ∀ k : I,
      ∀ c : ↥(insert k T) → ℤ,
      (∀ v : V, ∑ i, (c i : ℂ) * ℓ i.val v = 0) →
      ∑ i, c i * a i.val = 0) :
    ∃ w : Fin d → ℚ, ∀ i, ℓ i (∑ j, (w j : ℂ) • B j) = (a i : ℂ) := by
  classical
  let A (i : I) : (Fin d → ℚ) →ₗ[ℚ] ℚ := ∑ j, q j i • LinearMap.proj j
  have hA (i : I) (x : Fin d → ℚ) : A i x = ∑ j, q j i * x j := by
    simp [A]
  have hsingle (i : I) (j : Fin d) : A i (Pi.single j 1) = q j i := by
    rw [hA]
    simp [Pi.single_apply, mul_ite]
  let lift (x : Fin d → ℚ) := ∑ j, (x j : ℂ) • B j
  have hlift (x : Fin d → ℚ) (i : I) : ℓ i (lift x) = (A i x : ℂ) := by
    simp [lift, hA, hq, mul_comm]
  have hAP (x y : Fin d → ℚ) (he : ∀ i ∈ P, A i x = A i y) : ∀ i, A i x = A i y := by
    have he' := hP (lift x) (lift y) (fun i hi => by rw [hlift, hlift, he i hi])
    intro i
    exact_mod_cast (hlift x i).symm.trans ((he' i).trans (hlift y i))
  obtain ⟨w, hw⟩ := match_from_anchored_relations A (fun i => (a i : ℚ)) P hAP (by
    intro T hTP hs k c hzero
    let s := insert k T
    have hsd : T.card ≤ d := by simpa using hs
    obtain ⟨D, hD, z, hz⟩ := common_denominator c
    have hzq (j : Fin d) : ∑ i : ↥s, (z i : ℚ) * q j i.val = 0 := by
      simp_rw [hz, mul_assoc, ← Finset.mul_sum]
      have hh := hzero (Pi.single j 1)
      simp_rw [hsingle] at hh
      rw [hh, mul_zero]
    let F : V →ₗ[ℂ] ℂ := ∑ i : ↥s, (z i : ℂ) • ℓ i.val
    have hT : F = 0 := by
      apply B.ext
      intro j
      change F (B j) = 0
      simpa [F, LinearMap.sum_apply, hq] using (show ∑ i : ↥s, (z i : ℂ) * (q j i.val : ℂ) = 0 by exact_mod_cast hzq j)
    have hzint := h T hTP hsd k z (by
      intro v
      have hv := congrArg (fun F : V →ₗ[ℂ] ℂ => F v) hT
      change ∑ i : ↥s, (z i : ℂ) * ℓ i.val v = 0
      simpa [F, LinearMap.sum_apply] using hv)
    have hr : ∑ i : ↥s, (z i : ℚ) * (a i.val : ℚ) = 0 := by exact_mod_cast hzint
    simp_rw [hz, mul_assoc, ← Finset.mul_sum] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by exact_mod_cast hD.ne'))
  refine ⟨w, fun i => ?_⟩
  have hi := hw i
  rw [hA] at hi
  have hi' : ∑ j, (q j i : ℂ) * (w j : ℂ) = (a i : ℂ) := by exact_mod_cast hi
  simpa [map_sum, hq, mul_comm] using hi'




theorem qExpansion_order {h : ℝ} (f : ℍ → ℂ) (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    (qExpansion h f).order = analyticOrderAt (cuspFunction h f) 0 := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  constructor
  · intro hn i hi
    have hz := PowerSeries.coeff_of_lt_order (φ := qExpansion h f) i ((by exact_mod_cast hi : (i : ℕ∞) < n).trans_le hn)
    simpa [qExpansion_coeff, Nat.factorial_ne_zero] using hz
  · intro hzero
    apply PowerSeries.nat_le_order
    intro i hi
    simp [qExpansion_coeff, hzero i hi]

/-- Every translated cusp form vanishes at infinity. If the index exceeds one,
at least one translated factor remains after factoring out the identity coset. -/
theorem norm_div_tendsto_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (hidx : 1 < Γ.relIndex 𝒮ℒ) :
    Tendsto (fun z : ℍ => ModularForm.norm 𝒮ℒ f z / f z) atImInfty (𝓝 0) := by
  classical
  let Q := 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ
  let _ := Fintype.ofFinite Q
  let e : Q := ⟦(1:𝒮ℒ)⟧
  let u (i : Q) := SlashInvariantForm.quotientFunc f i
  have hu (i : Q) : Tendsto (u i) atImInfty (𝓝 0) := by
    induction i using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ,hγ⟩ := r.property
      change IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] r.val⁻¹)
      rw [← hγ, ← map_inv]
      simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using CuspFormClass.zero_at_infty_slash f γ⁻¹
  let S := (univ : Finset Q).erase e
  have hsize : 1 < Fintype.card Q := by rwa [← Nat.card_eq_fintype_card]
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (mem_univ e), card_univ]
    omega
  have hp : Tendsto (fun z => ∏ i ∈ S, u i z) atImInfty (𝓝 0) := by
    obtain ⟨j, hj⟩ := hne
    have hzero : (∏ _ ∈ S, (0:ℂ)) = 0 := Finset.prod_eq_zero hj rfl
    simpa only [hzero] using (tendsto_finsetProd S (fun i _ => hu i))
  apply squeeze_zero_norm' (a := fun z => ‖∏ i ∈ S, u i z‖) _ (by simpa only [norm_zero] using hp.norm)
  filter_upwards with z
  have hs : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = (f : ℍ → ℂ) * ∏ i ∈ S, u i := by
    rw [ModularForm.coe_norm]
    change (∏ i : Q, u i) = _
    rw [← Finset.mul_prod_erase univ u (mem_univ e)]
    congr 1
    simp [u, e]
  have hv := congrFun hs z
  simp only [Pi.mul_apply, Finset.prod_apply] at hv
  rw [hv]
  by_cases hz : f z = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact norm_nonneg _
  · simp [hz]

theorem cusp_order_strict {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (hidx : 1 < Γ.relIndex 𝒮ℒ) (hp : (1:ℝ) ∈ Γ.strictPeriods)
    (hf : (qExpansion 1 f).order ≠ ⊤) :
    (qExpansion 1 f).order < (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
  let G := ModularForm.norm 𝒮ℒ f
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f one_pos hp
  have hG := ModularFormClass.analyticAt_cuspFunction_zero G one_pos one_mem_strictPeriods_SL
  have ht := tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto (by norm_num : (0:ℝ) < 1))
  have hr : Tendsto (cuspFunction 1 G / cuspFunction 1 f) (𝓝[≠] 0) (𝓝 0) := by
    apply ((norm_div_tendsto_zero f hidx).comp ht).congr'
    filter_upwards [self_mem_nhdsWithin (s := ({0}:Set ℂ)ᶜ)] with z hz
    have hne : z ≠ 0 := hz
    simp only [Pi.div_apply, cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hne, Function.comp_apply]
    rfl
  have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hG.meromorphicAt.div ha.meromorphicAt)).mp hr
  rw [meromorphicOrderAt_div hG.meromorphicAt ha.meromorphicAt, ha.meromorphicOrderAt_eq,
    hG.meromorphicOrderAt_eq] at hpos
  rw [qExpansion_order _ ha] at hf ⊢
  change analyticOrderAt (cuspFunction 1 f) 0 < (qExpansion 1 G).order
  rw [qExpansion_order _ hG]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hf
  cases h : analyticOrderAt (cuspFunction 1 G) 0 with
  | top => exact lt_top_iff_ne_top.mpr hf
  | coe n =>
    rw [← hm, h] at hpos
    rw [← hm]
    have hi : (0:ℤ) < (n:ℤ) - m := WithTop.coe_lt_coe.mp hpos
    exact_mod_cast (show m < n by omega)


/-- Every positive-index level has a Sturm interval of length at most the
level-one norm bound minus one, using that every other cusp factor vanishes. -/
theorem level_sturm {N : ℕ} [NeZero N] (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hc : ∀ i : ℕ, i < (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1 →
      (qExpansion 1 f).coeff (i+1) = 0) : f = 0 := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := CongruenceSubgroup.Gamma0 N
  let m := Γ.relIndex 𝒮ℒ
  have hp : (1:ℝ) ∈ Γ.strictPeriods := by
    change (1:ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let G := ModularForm.norm 𝒮ℒ f
  suffices hG : G = 0 from DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hG)
  by_cases hm : 1 < m
  · by_cases hf : (qExpansion 1 f).order = ⊤
    · apply (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mpr
      have hz := (ModularForm.qExpansion_eq_zero_iff one_pos hp (CuspForm.toModularFormₗ f)).mp (PowerSeries.order_eq_top.mp hf)
      exact congrArg (fun A : ModularForm Γ 2 => (A : ℍ → ℂ)) hz
    have hvan : ((m/6:ℕ):ℕ∞) ≤ (qExpansion 1 f).order := by
      apply PowerSeries.nat_le_order
      intro i hi
      cases i with
      | zero => exact CuspFormClass.qExpansion_coeff_zero f one_pos hp
      | succ j => exact hc j (by change j < m / 6 - 1; omega)
    apply ModularForm.sturm_bound_levelOne
    have hh := hvan.trans_lt (cusp_order_strict f hm hp hf)
    change (((2 * (m:ℤ)).toNat / 12 : ℕ) : ℕ∞) < _
    rw [show (2 * (m:ℤ)).toNat / 12 = m / 6 by omega]
    exact hh
  · have hpos : 0 < m := Nat.pos_of_ne_zero Γ.relIndex_ne_zero
    have hm1 : m = 1 := by omega
    have hlow (j : ℤ) (hj : j = 2) : Module.rank ℂ (ModularForm 𝒮ℒ j) = 0 := by
      subst j
      exact ModularForm.levelOne_weight_two_rank_zero
    exact rank_zero_iff_forall_zero.mp (hlow (2 * (m:ℤ)) (by omega)) G


/-- Truncating at the Sturm bound embeds the cusp space into a finite tuple. -/
theorem level_space_finite (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) ∧
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) ≤
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1 := by
  let m := (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1
  choose ℓ hℓ using (fun i : Fin m => fourier_functional (N := N) (i.val+1))
  let e := LinearMap.pi ℓ
  have he : Function.Injective e := by
    intro f g hfg
    apply sub_eq_zero.mp
    apply level_sturm
    intro i hi
    let j : Fin m := ⟨i, hi⟩
    rw [← hℓ j (f-g), map_sub, sub_eq_zero]
    exact congrFun hfg j
  exact ⟨FiniteDimensional.of_injective e he, by simpa using LinearMap.finrank_le_finrank_of_injective he⟩

theorem rational_basis_of_span {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Set V) (hS : Submodule.span ℂ S = ⊤) :
    ∃ B : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V, ∀ j, B j ∈ S := by
  have hdim : Module.finrank ℂ (Submodule.span ℂ S) = Module.finrank ℂ V := by
    rw [hS, finrank_top]
  obtain ⟨u, hu, huSpan, huInd⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Module.Basis.mk huInd (by rw [huSpan, hS])
  let e := finCongr hdim
  refine ⟨b.reindex e, fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  simpa [b] using hu (e.symm j)

lemma theta_axis_from_cusp {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ)) =
      f (UpperHalfPlane.ofComplex (Complex.I * ↑(x / (2 * Real.pi)))) := by
  let z := UpperHalfPlane.ofComplex (Complex.I * ↑(x / (2 * Real.pi)))
  have hden : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hip : 0 < (Complex.I * ↑(x / (2 * Real.pi)) : ℂ).im := by
    simpa only [I_mul_im, ofReal_re] using div_pos hx hden
  have hpar : Function.Periodic.qParam 1 (z : ℂ) = ↑(Real.exp (-x)) := by
    rw [Function.Periodic.qParam, ofReal_exp]
    congr 1
    simp only [z, UpperHalfPlane.ofComplex_apply_of_im_pos hip, ofReal_one, div_one,
      ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_neg]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    simp [I_sq]
  have hp : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have hq := ModularForm.hasSum_qExpansion f one_pos hp z
  rw [← hq.tsum_eq]
  apply tsum_congr
  intro n
  rw [hpar, ← ofReal_pow, ← Real.exp_nat_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [CuspFormClass.qExpansion_coeff_zero f one_pos hp]
    simp
  · rw [ha n hn, mul_neg]

lemma rescale_zero {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c) {r : ℝ}
    (h : g =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r)) :
    (fun x : ℝ ↦ g (x / c)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have hT : Tendsto (fun x : ℝ ↦ x / c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun x : ℝ ↦ x / c) 0 := by fun_prop
      simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact div_pos hx hc
  obtain ⟨C, hC⟩ := (h.comp_tendsto hT).bound
  refine IsBigO.of_bound (C * c ^ (-r)) ?_
  filter_upwards [hC, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hbound hx
  change 0 < x at hx
  change ‖g (x / c)‖ ≤ C * ‖(x / c) ^ r‖ at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hx hc).le _), Real.div_rpow hx.le hc.le] at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hc.le]
  convert hbound using 1
  ring

lemma theta_flat_from_cusp {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have he := (CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f).hf_zero r
  change (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * t))) =O[𝓝[>] 0] (fun t ↦ t ^ r) at he
  apply (rescale_zero (mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos) he).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  exact (theta_axis_from_cusp E f ha hx).symm

/-- Weight-two cusp forms with rational positive Fourier coefficients span over the
complex numbers at levels of index at least twelve. Smaller indices are settled
by the unconditional dimension bound. -/
def H1 : Prop := ∀ (N : ℕ) [NeZero N],
  12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ →
  Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
    ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i+1) = (q : ℂ)} = ⊤

/-- For each degree-one curve choose one level. A test uses at most the dimension
many indices in the initial Sturm interval and one further arbitrary index.
The variables index the positive coefficients by adding one. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    ∃ N : ℕ, ∃ _ : NeZero N, ∀ T : Finset ℕ,
      (∀ i ∈ T, i < (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1) →
      T.card ≤ Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) →
      ∀ k : ℕ, ∀ c : ↥(insert k T) → ℤ,
        (∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          ∑ i, (c i : ℂ) * (qExpansion 1 f).coeff (i.val+1) = 0) →
        ∑ i, c i * E.LFunction (i.val+1) = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H1 := by
  intro hb hr K _ _ _ E _ hd r
  obtain ⟨N, hN, hrel⟩ := hr K E hd
  let _ : NeZero N := hN
  let _ : FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) := (level_space_finite N).1
  let S := {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
    ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i+1) = (q : ℂ)}
  have hS : Submodule.span ℂ S = ⊤ := by
    by_cases hi : 12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ
    · exact hb N hi
    · have hdim := (level_space_finite N).2
      have hz : Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) = 0 := by omega
      apply top_unique
      intro f _
      rw [finrank_zero_iff_forall_zero.mp hz f]
      exact Submodule.zero_mem _
  obtain ⟨B, hB⟩ := rational_basis_of_span S hS
  choose q hq using (show ∀ j (i : ℕ), ∃ q : ℚ, (qExpansion 1 (B j)).coeff (i+1) = (q : ℂ) from hB)
  choose ℓ hℓ using (fun i : ℕ => fourier_functional (N := N) (i+1))
  let P := {i : ℕ | i < (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1}
  have hP (f g : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (he : ∀ i ∈ P, ℓ i f = ℓ i g) :
      ∀ i, ℓ i f = ℓ i g := by
    have hz : f - g = 0 := by
      apply level_sturm
      intro i hi
      rw [← hℓ i, map_sub, he i hi, sub_self]
    rw [sub_eq_zero.mp hz]
    exact fun _ => rfl
  obtain ⟨w, hw⟩ := rational_match_from_integer_relations B ℓ (fun i => E.LFunction (i+1)) q
    (fun j i => (hℓ i (B j)).trans (hq j i)) P hP (by
      intro T hTP hs k c hc
      apply hrel T hTP hs k c
      intro f
      simpa only [hℓ] using hc f)
  apply theta_flat_from_cusp E (∑ j, (w j : ℂ) • B j) _ r
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (hℓ i _).symm.trans (hw i)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2
