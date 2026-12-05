import OMAStatements.S_mo_439942

open scoped InnerProduct Topology

namespace OMA.P_mo_439942

private lemma norm_sum_smul_sq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (kx : X → H) (s : Finset X) (c : X → ℝ) :
    ‖∑ x ∈ s, c x • kx x‖ ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx x) (kx y) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

private lemma kernel_psd_of_map {X E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (u : X → E) (v : X → F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ‖T‖ ≤ C) (huv : ∀ x : X, T (u x) = v x) :
    OMA.S_mo_439942.IsKernelPSD
      (fun x y => C ^ 2 * inner ℝ (u x) (u y) - inner ℝ (v x) (v y)) := by
  intro s c
  let w : E := ∑ x ∈ s, c x • u x
  have hTw : T w = ∑ x ∈ s, c x • v x := by
    simp only [w, map_sum, map_smul, huv]
  have hnorm : ‖T w‖ ≤ C * ‖w‖ :=
    (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg w))
  have hsq : ‖T w‖ ^ 2 ≤ C ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖T w‖ ^ 2 ≤ (C * ‖w‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) |>.mpr hnorm
      _ = C ^ 2 * ‖w‖ ^ 2 := mul_pow C ‖w‖ 2
  have hdiff : 0 ≤ C ^ 2 * ‖w‖ ^ 2 - ‖T w‖ ^ 2 := sub_nonneg.mpr hsq
  have hw_sq : ‖w‖ ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (u x) (u y) :=
    norm_sum_smul_sq u s c
  have hTw_sq : ‖T w‖ ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (v x) (v y) := by
    rw [hTw]
    exact norm_sum_smul_sq v s c
  rw [hw_sq, hTw_sq] at hdiff
  have hexpand :
      C ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (u x) (u y)) -
          ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (v x) (v y) =
        ∑ x ∈ s, ∑ y ∈ s, c x * c y * (C ^ 2 * inner ℝ (u x) (u y) - inner ℝ (v x) (v y)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rwa [hexpand] at hdiff

private lemma incl_exists {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₁ : H₁ →ₗ[ℝ] (X → ℝ))
    (kx₁ : X → H₁) (hrep₁ : ∀ (x : X) (f : H₁), inner ℝ f (kx₁ x) = eval₁ f x)
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ)) (hinj₂ : Function.Injective eval₂)
    (kx₂ : X → H₂) (hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x)
    (hsub : ∀ f : H₁, ∃ g : H₂, eval₂ g = eval₁ f) :
    ∃ ιC : H₁ →L[ℝ] H₂, ∀ f : H₁, eval₂ (ιC f) = eval₁ f := by
  classical
  let ιFun : H₁ → H₂ := fun f => Classical.choose (hsub f)
  have hιFun : ∀ f : H₁, eval₂ (ιFun f) = eval₁ f :=
    fun f => Classical.choose_spec (hsub f)
  let ι : H₁ →ₗ[ℝ] H₂ :=
    { toFun := ιFun
      map_add' := fun f₁ f₂ => hinj₂ <| by
        rw [hιFun, map_add, map_add, hιFun, hιFun]
      map_smul' := fun r f => hinj₂ <| by
        rw [RingHom.id_apply, hιFun, map_smul, map_smul, hιFun] }
  have hcont : Continuous ι := by
    refine ι.continuous_of_seq_closed_graph fun u f g huf hug => ?_
    refine hinj₂ (funext fun x => ?_)
    have h1 : Filter.Tendsto (fun n => eval₁ (u n) x) Filter.atTop (𝓝 (eval₁ f x)) := by
      have ht : Filter.Tendsto (fun v : H₁ => inner ℝ v (kx₁ x)) (𝓝 f) (𝓝 (inner ℝ f (kx₁ x))) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto
      simpa only [Function.comp_def, hrep₁] using ht.comp huf
    have h2 : Filter.Tendsto (fun n => eval₂ (ι (u n)) x) Filter.atTop (𝓝 (eval₂ g x)) := by
      have ht : Filter.Tendsto (fun w : H₂ => inner ℝ w (kx₂ x)) (𝓝 g) (𝓝 (inner ℝ g (kx₂ x))) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto
      simpa only [Function.comp_def, hrep₂] using ht.comp hug
    have h12 : (fun n => eval₂ (ι (u n)) x) = (fun n => eval₁ (u n) x) := by
      funext n
      exact congrFun (hιFun (u n)) x
    rw [h12] at h2
    change eval₂ g x = eval₂ (ιFun f) x
    rw [congrFun (hιFun f) x]
    exact tendsto_nhds_unique h2 h1
  exact ⟨⟨ι, hcont⟩, hιFun⟩

private lemma closed_range_iff_bound {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₁ : H₁ →ₗ[ℝ] (X → ℝ)) (hinj₁ : Function.Injective eval₁)
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ))
    (ιC : H₁ →L[ℝ] H₂) (hι : ∀ f : H₁, eval₂ (ιC f) = eval₁ f) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ↔ IsClosed (Set.range ιC) := by
  have hι_inj : Function.Injective ιC := fun f₁ f₂ hf => by
    apply hinj₁
    rw [← hι f₁, ← hι f₂, hf]
  constructor
  · rintro ⟨C, hC, hbd⟩
    refine IsSeqClosed.isClosed fun u y hu hy => ?_
    choose f hf using hu
    have hcauchy_u : CauchySeq u := hy.cauchySeq
    have hcauchy_f : CauchySeq f := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_u (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist : dist (u m) (u n) < ε / C := hN m hm n hn
      rw [dist_eq_norm, ← hf m, ← hf n, ← map_sub] at hdist
      rw [dist_eq_norm]
      calc
        ‖f m - f n‖ ≤ C * ‖ιC (f m - f n)‖ := hbd (f m - f n)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcauchy_f
    have hy' : Filter.Tendsto u Filter.atTop (𝓝 (ιC f₀)) := by
      have hcomp := (ιC.continuous.tendsto f₀).comp hf₀
      simpa only [Function.comp_def, hf] using hcomp
    exact ⟨f₀, (tendsto_nhds_unique hy hy').symm⟩
  · intro hclosed
    let R : Submodule ℝ H₂ := LinearMap.range ιC.toLinearMap
    have hR_set : (R : Set H₂) = Set.range ιC := rfl
    have : CompleteSpace R := (hR_set ▸ hclosed).completeSpace_coe
    let ιR : H₁ →L[ℝ] R := ιC.codRestrict R fun f => ⟨f, rfl⟩
    have hker : LinearMap.ker ιR.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro f₁ f₂ h12
      exact hι_inj (congrArg Subtype.val h12)
    have hsurj : LinearMap.range ιR.toLinearMap = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨y, f, rfl⟩
      exact ⟨f, rfl⟩
    let e : H₁ ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective ιR hker hsurj
    refine ⟨max ‖(e.symm : R →L[ℝ] H₁)‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f => ?_⟩
    have hsymm : e.symm (ιR f) = f := ContinuousLinearEquiv.ofBijective_symm_apply_apply ιR hker hsurj f
    calc
      ‖f‖ = ‖(e.symm : R →L[ℝ] H₁) (ιR f)‖ := by nth_rw 1 [← hsymm]; rfl
      _ ≤ ‖(e.symm : R →L[ℝ] H₁)‖ * ‖ιR f‖ := (e.symm : R →L[ℝ] H₁).le_opNorm (ιR f)
      _ ≤ max ‖(e.symm : R →L[ℝ] H₁)‖ 1 * ‖ιC f‖ := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (ιC f))

private lemma denseRange_linearCombination_kx {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (eval : H →ₗ[ℝ] (X → ℝ)) (hinj : Function.Injective eval)
    (kx : X → H) (hrep : ∀ (x : X) (f : H), inner ℝ f (kx x) = eval f x) :
    DenseRange (Finsupp.linearCombination ℝ kx) := by
  let eL : (X →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ kx
  let S : Submodule ℝ H := LinearMap.range eL
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply hinj
    rw [map_zero]
    funext x
    have hkx : kx x ∈ S := ⟨Finsupp.single x 1, by simp [eL]⟩
    rw [Pi.zero_apply, ← hrep x u]
    exact (Submodule.mem_orthogonal' S u).mp hu (kx x) hkx
  have hS_top : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hS_orth
  have hS_dense : Dense (S : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_top
  rw [DenseRange]
  simpa only [S, LinearMap.coe_range] using hS_dense

private lemma kernel_psd_sufficient {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₁ : H₁ →ₗ[ℝ] (X → ℝ)) (hinj₁ : Function.Injective eval₁)
    (kx₁ : X → H₁) (hrep₁ : ∀ (x : X) (f : H₁), inner ℝ f (kx₁ x) = eval₁ f x)
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ))
    (kx₂ : X → H₂) (hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x)
    (hsub : ∀ f : H₁, ∃ g : H₂, eval₂ g = eval₁ f)
    (ιC : H₁ →L[ℝ] H₂) (hι : ∀ f : H₁, eval₂ (ιC f) = eval₁ f)
    (C : ℝ) (hC : 0 ≤ C)
    (hpsd : OMA.S_mo_439942.IsKernelPSD
      (fun x y => C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y)) :
    Set.range eval₂ = Set.range eval₁ ∧ ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖ := by
  let eL : (X →₀ ℝ) →ₗ[ℝ] H₁ := Finsupp.linearCombination ℝ kx₁
  let fL : (X →₀ ℝ) →ₗ[ℝ] H₂ := Finsupp.linearCombination ℝ kx₂
  have hdense : DenseRange eL := denseRange_linearCombination_kx eval₁ hinj₁ kx₁ hrep₁
  have hnorm : ∀ c : X →₀ ℝ, ‖fL c‖ ≤ C * ‖eL c‖ := by
    intro c
    have hec : eL c = ∑ x ∈ c.support, c x • kx₁ x := Finsupp.linearCombination_apply ℝ c
    have hfc : fL c = ∑ x ∈ c.support, c x • kx₂ x := Finsupp.linearCombination_apply ℝ c
    have hpsdc := hpsd c.support c
    have he_sq : ‖eL c‖ ^ 2 = ∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * eval₁ (kx₁ x) y := by
      rw [hec, norm_sum_smul_sq]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hrep₁ y (kx₁ x)]
    have hf_sq : ‖fL c‖ ^ 2 = ∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * eval₂ (kx₂ x) y := by
      rw [hfc, norm_sum_smul_sq]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hrep₂ y (kx₂ x)]
    have hdiff : 0 ≤ C ^ 2 * ‖eL c‖ ^ 2 - ‖fL c‖ ^ 2 := by
      rw [he_sq, hf_sq]
      have hexpand :
          C ^ 2 * (∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * eval₁ (kx₁ x) y) -
              ∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * eval₂ (kx₂ x) y =
            ∑ x ∈ c.support, ∑ y ∈ c.support,
              c x * c y * (C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rwa [hexpand]
    have hsq : ‖fL c‖ ^ 2 ≤ (C * ‖eL c‖) ^ 2 := by
      rw [mul_pow]
      exact sub_nonneg.mp hdiff
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq
  let T : H₁ →L[ℝ] H₂ := fL.extendOfNorm eL
  have hTkx : ∀ x : X, T (kx₁ x) = kx₂ x := fun x => by
    have hx1 : eL (Finsupp.single x 1) = kx₁ x := by simp [eL]
    have hx2 : fL (Finsupp.single x 1) = kx₂ x := by simp [fL]
    rw [← hx1, LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩, hx2]
  have hTnorm : ‖T‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hdense hC hnorm
  have hTadj_eval : ∀ g : H₂, eval₁ ((T†) g) = eval₂ g := fun g => by
    funext x
    rw [← hrep₁ x ((T†) g), ContinuousLinearMap.adjoint_inner_left, hTkx x, hrep₂ x g]
  have hrange : Set.range eval₂ = Set.range eval₁ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      exact ⟨(T†) g, hTadj_eval g⟩
    · rintro _ ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := hsub f
      exact ⟨g, hg⟩
  refine ⟨hrange, fun f => ?_⟩
  have hleft : (T†) (ιC f) = f := hinj₁ <| by
    rw [hTadj_eval (ιC f), hι f]
  have hTadj_norm : ‖T†‖ ≤ C := by
    simpa only [LinearIsometryEquiv.norm_map] using hTnorm
  calc
    ‖f‖ = ‖(T†) (ιC f)‖ := by rw [hleft]
    _ ≤ ‖T†‖ * ‖ιC f‖ := (T†).le_opNorm (ιC f)
    _ ≤ C * ‖ιC f‖ := mul_le_mul_of_nonneg_right hTadj_norm (norm_nonneg _)

private lemma kernel_psd_of_range_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₁ : H₁ →ₗ[ℝ] (X → ℝ)) (hinj₁ : Function.Injective eval₁)
    (kx₁ : X → H₁) (hrep₁ : ∀ (x : X) (f : H₁), inner ℝ f (kx₁ x) = eval₁ f x)
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ)) (hinj₂ : Function.Injective eval₂)
    (kx₂ : X → H₂) (hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x)
    (ιC : H₁ →L[ℝ] H₂) (hι : ∀ f : H₁, eval₂ (ιC f) = eval₁ f)
    (hrange : Set.range eval₁ = Set.range eval₂)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) :
    OMA.S_mo_439942.IsKernelPSD
      (fun x y => C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y) := by
  have hker : LinearMap.ker ιC.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro f₁ f₂ h12
    change ιC f₁ = ιC f₂ at h12
    apply hinj₁
    rw [← hι f₁, ← hι f₂, h12]
  have hsurj : LinearMap.range ιC.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    have hg : eval₂ g ∈ Set.range eval₁ := hrange ▸ ⟨g, rfl⟩
    obtain ⟨f, hf⟩ := hg
    exact ⟨f, hinj₂ ((hι f).trans hf)⟩
  let e : H₁ ≃L[ℝ] H₂ := ContinuousLinearEquiv.ofBijective ιC hker hsurj
  let S : H₂ →L[ℝ] H₁ := e.symm
  have hS_inv : ∀ g : H₂, ιC (S g) = g :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply ιC hker hsurj
  have hS_norm : ‖S‖ ≤ C := by
    refine S.opNorm_le_bound hC fun g => ?_
    calc
      ‖S g‖ ≤ C * ‖ιC (S g)‖ := hbd (S g)
      _ = C * ‖g‖ := by rw [hS_inv g]
  have hSadj_norm : ‖S†‖ ≤ C := by
    simpa only [LinearIsometryEquiv.norm_map] using hS_norm
  have hSadj_kx : ∀ x : X, (S†) (kx₁ x) = kx₂ x := fun x => by
    refine ext_inner_left ℝ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hrep₁ x (S g), ← hι (S g), hS_inv g, hrep₂ x g]
  have hpsd := kernel_psd_of_map (S†) kx₁ kx₂ C hC hSadj_norm hSadj_kx
  intro s c
  have hcongr :
      (∑ x ∈ s, ∑ y ∈ s, c x * c y * (C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y)) =
        ∑ x ∈ s, ∑ y ∈ s,
          c x * c y * (C ^ 2 * inner ℝ (kx₁ x) (kx₁ y) - inner ℝ (kx₂ x) (kx₂ y)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hrep₁ y (kx₁ x), hrep₂ y (kx₂ x)]
  rw [hcongr]
  exact hpsd s c

private lemma closed_subspace_proj_iff {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₁ : H₁ →ₗ[ℝ] (X → ℝ)) (hinj₁ : Function.Injective eval₁)
    (kx₁ : X → H₁) (hrep₁ : ∀ (x : X) (f : H₁), inner ℝ f (kx₁ x) = eval₁ f x)
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ)) (hinj₂ : Function.Injective eval₂)
    (kx₂ : X → H₂) (hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x)
    (ιC : H₁ →L[ℝ] H₂) (hι : ∀ f : H₁, eval₂ (ιC f) = eval₁ f)
    (hclosed : IsClosed (Set.range ιC))
    (P : H₂ →L[ℝ] H₂)
    (hP1 : ∀ g : H₂, P g ∈ Set.range ιC)
    (hP2 : ∀ (g : H₂) (f : H₁), inner ℝ (g - P g) (ιC f) = 0)
    (C : ℝ) (hC : 0 ≤ C) :
    (∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) ↔
      OMA.S_mo_439942.IsKernelPSD
        (fun x y => C ^ 2 * eval₁ (kx₁ x) y - inner ℝ (P (kx₂ x)) (P (kx₂ y))) := by
  let R : Submodule ℝ H₂ := LinearMap.range ιC.toLinearMap
  have hR_set : (R : Set H₂) = Set.range ιC := rfl
  have : CompleteSpace R := (hR_set ▸ hclosed).completeSpace_coe
  let evalR : R →ₗ[ℝ] (X → ℝ) := eval₂.comp R.subtype
  have hinjR : Function.Injective evalR := fun r₁ r₂ h12 =>
    Subtype.ext (hinj₂ h12)
  let kxR : X → R := fun x => ⟨P (kx₂ x), hP1 (kx₂ x)⟩
  have hrepR : ∀ (x : X) (r : R), inner ℝ r (kxR x) = evalR r x := fun x r => by
    obtain ⟨f, hf⟩ := r.2
    have horth : inner ℝ (kx₂ x - P (kx₂ x)) r.1 = 0 := by
      rw [← hf]
      exact hP2 (kx₂ x) f
    change inner ℝ r.1 (P (kx₂ x)) = eval₂ r.1 x
    rw [real_inner_comm, inner_sub_right, hrep₂ x r.1] at horth
    linarith
  have hsubR : ∀ f : H₁, ∃ r : R, evalR r = eval₁ f := fun f =>
    ⟨⟨ιC f, f, rfl⟩, hι f⟩
  let ιR : H₁ →L[ℝ] R := ιC.codRestrict R fun f => ⟨f, rfl⟩
  have hιR : ∀ f : H₁, evalR (ιR f) = eval₁ f := fun f => hι f
  have hrangeR : Set.range eval₁ = Set.range evalR := by
    apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      exact ⟨⟨ιC f, f, rfl⟩, hι f⟩
    · rintro _ ⟨⟨y, f, rfl⟩, rfl⟩
      exact ⟨f, (hι f).symm⟩
  have hkP : ∀ x y : X, evalR (kxR x) y = inner ℝ (P (kx₂ x)) (P (kx₂ y)) := fun x y => by
    rw [← hrepR y (kxR x)]
    rfl
  have hpsd_congr :
      OMA.S_mo_439942.IsKernelPSD
        (fun x y => C ^ 2 * eval₁ (kx₁ x) y - evalR (kxR x) y) ↔
      OMA.S_mo_439942.IsKernelPSD
        (fun x y => C ^ 2 * eval₁ (kx₁ x) y - inner ℝ (P (kx₂ x)) (P (kx₂ y))) := by
    simp only [OMA.S_mo_439942.IsKernelPSD, hkP]
  have hbd_congr :
      (∀ f : H₁, ‖f‖ ≤ C * ‖ιR f‖) ↔ (∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖) := by
    refine forall_congr' fun f => ?_
    rfl
  rw [← hbd_congr, ← hpsd_congr]
  constructor
  · intro hbd
    exact kernel_psd_of_range_eq eval₁ hinj₁ kx₁ hrep₁ evalR hinjR kxR hrepR
      ιR hιR hrangeR C hC hbd
  · intro hpsd
    exact (kernel_psd_sufficient eval₁ hinj₁ kx₁ hrep₁ evalR kxR hrepR hsubR
      ιR hιR C hC hpsd).2

end OMA.P_mo_439942

theorem OMA.solution : type_of% @OMA.S_mo_439942.main := by
  intro X H₁ H₂ _ _ _ _ _ _ eval₁ hinj₁ kx₁ hrep₁ eval₂ hinj₂ kx₂ hrep₂ hsub
  dsimp only
  obtain ⟨ιC, hι⟩ := OMA.P_mo_439942.incl_exists eval₁ kx₁ hrep₁ eval₂ hinj₂ kx₂ hrep₂ hsub
  refine ⟨ιC, hι, ?_, ?_, ?_, ?_, ?_⟩
  · have hadj : ∀ x : X, (ιC†) (kx₂ x) = kx₁ x := fun x => by
      refine ext_inner_left ℝ fun f => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hrep₂ x (ιC f), hι f, hrep₁ x f]
    have hnorm_adj : ‖ιC†‖ ≤ ‖ιC‖ := by
      simp only [LinearIsometryEquiv.norm_map, le_refl]
    have hpsd := OMA.P_mo_439942.kernel_psd_of_map (ιC†) kx₂ kx₁ ‖ιC‖ (norm_nonneg _)
      hnorm_adj hadj
    intro s c
    have hcongr :
        (∑ x ∈ s, ∑ y ∈ s, c x * c y * (‖ιC‖ ^ 2 * eval₂ (kx₂ x) y - eval₁ (kx₁ x) y)) =
          ∑ x ∈ s, ∑ y ∈ s,
            c x * c y * (‖ιC‖ ^ 2 * inner ℝ (kx₂ x) (kx₂ y) - inner ℝ (kx₁ x) (kx₁ y)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hrep₂ y (kx₂ x), hrep₁ y (kx₁ x)]
    rw [hcongr]
    exact hpsd s c
  · exact OMA.P_mo_439942.closed_range_iff_bound eval₁ hinj₁ eval₂ ιC hι
  · intro C hC hpsd
    exact OMA.P_mo_439942.kernel_psd_sufficient eval₁ hinj₁ kx₁ hrep₁ eval₂ kx₂ hrep₂
      hsub ιC hι C hC hpsd
  · intro hrange C hC
    refine ⟨fun hbd => OMA.P_mo_439942.kernel_psd_of_range_eq eval₁ hinj₁ kx₁ hrep₁
        eval₂ hinj₂ kx₂ hrep₂ ιC hι hrange C hC hbd,
      fun hpsd => (OMA.P_mo_439942.kernel_psd_sufficient eval₁ hinj₁ kx₁ hrep₁ eval₂ kx₂ hrep₂
        hsub ιC hι C hC hpsd).2⟩
  · intro hclosed
    constructor
    · let R : Submodule ℝ H₂ := LinearMap.range ιC.toLinearMap
      have hR_set : (R : Set H₂) = Set.range ιC := rfl
      have : CompleteSpace R := (hR_set ▸ hclosed).completeSpace_coe
      refine ⟨R.starProjection, fun g => R.starProjection_apply_mem g, fun g f => ?_⟩
      exact Submodule.starProjection_inner_eq_zero g (ιC f) ⟨f, rfl⟩
    · intro P hP1 hP2 C hC
      exact OMA.P_mo_439942.closed_subspace_proj_iff eval₁ hinj₁ kx₁ hrep₁ eval₂ hinj₂
        kx₂ hrep₂ ιC hι hclosed P hP1 hP2 C hC
