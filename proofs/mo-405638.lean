import OMAStatements.S_mo_405638

namespace MO405638

noncomputable section
open scoped Classical
open OMA.S_mo_405638

private def projIdx (n : ℕ) (k : ℕ) : Fin (n + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

private def stepMap (n : ℕ) (i : Fin (n + 2)) : Fin (n + 1) :=
  ⟨min i.val n, Nat.lt_succ_of_le (Nat.min_le_right i.val n)⟩

private lemma stepMap_surj (n : ℕ) : Function.Surjective (stepMap n) := by
  intro ⟨k, hk⟩
  refine ⟨⟨k, Nat.lt_succ_of_lt hk⟩, ?_⟩
  ext
  simp [stepMap]
  omega

private def phi (n : ℕ) : (Fin (n + 1) → ℂ) →⋆ₐ[ℂ] (Fin (n + 2) → ℂ) where
  toFun f i := f (stepMap n i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private lemma phi_isometry (n : ℕ) : Isometry (phi n) := by
  refine AddMonoidHomClass.isometry_of_norm (phi n) fun f => ?_
  simp only [Pi.norm_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ => ?_
    exact Finset.le_sup (f := fun j => ‖f j‖₊) (Finset.mem_univ (stepMap n i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := stepMap_surj n j
    exact Finset.le_sup (f := fun i => ‖phi n f i‖₊) (Finset.mem_univ i)

private def projOnePoint (n : ℕ) : C(OnePoint ℕ, Fin (n + 1)) where
  toFun
    | some k => projIdx n k
    | none => ⟨n, Nat.lt_succ_self n⟩
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat]
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
    change projIdx n k = ⟨n, Nat.lt_succ_self n⟩
    ext
    simp [projIdx, Nat.min_eq_right hk]

private lemma projOnePoint_surj (n : ℕ) : Function.Surjective (projOnePoint n) := by
  intro ⟨k, hk⟩
  refine ⟨(k : OnePoint ℕ), ?_⟩
  ext
  change min k n = k
  omega

private def iota (n : ℕ) : (Fin (n + 1) → ℂ) →⋆ₐ[ℂ] C(OnePoint ℕ, ℂ) where
  toFun f := ⟨fun x => f (projOnePoint n x),
    continuous_of_discreteTopology.comp (projOnePoint n).continuous⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' _ := by ext; rfl

private lemma iota_isometry (n : ℕ) : Isometry (iota n) := by
  refine AddMonoidHomClass.isometry_of_norm (iota n) fun f => ?_
  rw [ContinuousMap.norm_eq_iSup_norm]
  have hle : ∀ x : OnePoint ℕ, ‖iota n f x‖ ≤ ‖f‖ := fun x =>
    norm_le_pi_norm f (projOnePoint n x)
  have hbdd : BddAbove (Set.range fun x : OnePoint ℕ => ‖iota n f x‖) :=
    ⟨‖f‖, Set.forall_mem_range.2 hle⟩
  have hnonneg : 0 ≤ ⨆ x : OnePoint ℕ, ‖iota n f x‖ :=
    le_ciSup_of_le hbdd OnePoint.infty (norm_nonneg _)
  refine le_antisymm (ciSup_le hle) ?_
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro j
  obtain ⟨x, rfl⟩ := projOnePoint_surj n j
  exact le_ciSup hbdd x

private lemma iota_compat (n : ℕ) (f : Fin (n + 1) → ℂ) :
    iota (n + 1) (phi n f) = iota n f := by
  ext x
  rcases x with _ | k
  · show f (stepMap n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = f ⟨n, Nat.lt_succ_self n⟩
    congr 1; ext; simp [stepMap]
  · show f (stepMap n (projIdx (n + 1) k)) = f (projIdx n k)
    congr 1; ext; simp [stepMap, projIdx]

private lemma iota_dense : Dense (⋃ n, Set.range (iota n)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have htend : Filter.Tendsto (fun k : ℕ => f (k : OnePoint ℕ))
      Filter.atTop (nhds (f OnePoint.infty)) :=
    (OnePoint.continuous_iff_from_nat f).mp f.continuous
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  let g : Fin (N + 1) → ℂ := fun i =>
    if i.val < N then f (i.val : OnePoint ℕ) else f OnePoint.infty
  refine ⟨iota N g, ?_, Set.mem_iUnion.2 ⟨N, Set.mem_range_self g⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖iota N g - f‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro x
    change ‖iota N g x - f x‖ ≤ ε / 2
    rcases x with _ | k
    · have : iota N g OnePoint.infty = f OnePoint.infty := by
        show g ⟨N, Nat.lt_succ_self N⟩ = f OnePoint.infty
        simp [g]
      change ‖iota N g OnePoint.infty - f OnePoint.infty‖ ≤ ε / 2
      rw [this, sub_self, norm_zero]
      exact (half_pos hε).le
    · by_cases hk : k < N
      · have : iota N g (k : OnePoint ℕ) = f (k : OnePoint ℕ) := by
          show g (projIdx N k) = f (k : OnePoint ℕ)
          simp [g, projIdx, Nat.min_eq_left hk.le, hk]
        change ‖iota N g (k : OnePoint ℕ) - f (k : OnePoint ℕ)‖ ≤ ε / 2
        rw [this, sub_self, norm_zero]
        exact (half_pos hε).le
      · have hge : N ≤ k := Nat.le_of_not_lt hk
        have : iota N g (k : OnePoint ℕ) = f OnePoint.infty := by
          show g (projIdx N k) = f OnePoint.infty
          simp [g, projIdx, Nat.min_eq_right hge]
        change ‖iota N g (k : OnePoint ℕ) - f (k : OnePoint ℕ)‖ ≤ ε / 2
        rw [this, norm_sub_rev]
        simpa [dist_eq_norm] using (hN k hge).le
  linarith

private def doubleDualEquiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E) := by
  let inc : E →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E) :=
    NormedSpace.inclusionInDoubleDualLi ℂ
  have hfin1 : Module.finrank ℂ (StrongDual ℂ E) = Module.finrank ℂ E := by
    let e1 : (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] StrongDual ℂ E := LinearMap.toContinuousLinearMap
    rw [← e1.finrank_eq, Subspace.dual_finrank_eq]
  have hfin2 : Module.finrank ℂ (StrongDual ℂ (StrongDual ℂ E)) = Module.finrank ℂ E := by
    let e2 : (StrongDual ℂ E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] StrongDual ℂ (StrongDual ℂ E) :=
      LinearMap.toContinuousLinearMap
    rw [← e2.finrank_eq, Subspace.dual_finrank_eq, hfin1]
  have hsurj : Function.Surjective inc := by
    change Function.Surjective inc.toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := E) (V₂ := StrongDual ℂ (StrongDual ℂ E)) hfin2.symm).mp inc.injective
  exact LinearIsometryEquiv.ofSurjective inc hsurj

private lemma doubleDualEquiv_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (x : E) :
    doubleDualEquiv E x = NormedSpace.inclusionInDoubleDualLi ℂ x := rfl

private def starAlgHomToLi {E F : Type} [CStarAlgebra E] [CStarAlgebra F]
    (f : E →⋆ₐ[ℂ] F) (hf : Isometry f) : E →ₗᵢ[ℂ] F where
  toLinearMap := f.toAlgHom.toLinearMap
  norm_map' x := by
    simpa [dist_zero_right] using hf.dist_eq x 0

private lemma doubleDualMap_inclusion {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E →L[ℂ] F) (x : E) :
    doubleDualMap f (NormedSpace.inclusionInDoubleDualLi ℂ x) =
      NormedSpace.inclusionInDoubleDualLi ℂ (f x) := by
  ext ν
  rfl

private lemma separable_inductive_limit
    (A : ℕ → Type) [∀ n, NormedAddCommGroup (A n)] [∀ n, NormedSpace ℂ (A n)]
    [∀ n, FiniteDimensional ℂ (A n)]
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (ψ : ∀ n, StrongDual ℂ (StrongDual ℂ (A n)) →ₗᵢ[ℂ] B)
    (hdense : Dense (⋃ n, Set.range (ψ n))) :
    TopologicalSpace.SeparableSpace B := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hdense.closure_eq]
  refine TopologicalSpace.IsSeparable.closure ?_
  refine TopologicalSpace.IsSeparable.iUnion fun n => ?_
  rw [← Set.image_univ]
  exact (TopologicalSpace.isSeparable_univ_iff.2 inferInstance).image (ψ n).continuous

private def basisVec (k : ℕ) : C(OnePoint ℕ, ℂ) where
  toFun
    | some m => if m = k then 1 else 0
    | none => 0
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat]
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun m hm => ?_
    change (if m = k then (1 : ℂ) else 0) = 0
    have hne : m ≠ k := by omega
    simp [hne]

private lemma basisVec_apply_coe (k m : ℕ) :
    basisVec k (m : OnePoint ℕ) = if m = k then 1 else 0 := rfl

private lemma basisVec_sum_norm_le (s : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ s, c k • basisVec k‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x
  change ‖(∑ k ∈ s, c k • basisVec k) x‖ ≤ 1
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  rcases eq_or_ne x OnePoint.infty with rfl | hx
  · have hzero : ∀ k ∈ s, (c k • basisVec k) OnePoint.infty = 0 := fun k _ => by
      change c k * (0 : ℂ) = 0; simp
    have hsum : (∑ k ∈ s, (c k • basisVec k) OnePoint.infty) = 0 :=
      Finset.sum_eq_zero fun k hk => hzero k hk
    rw [hsum, norm_zero]
    exact zero_le_one
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = (m : OnePoint ℕ) := by
      cases x with
      | infty => exact absurd rfl hx
      | coe m => exact ⟨m, rfl⟩
    have hterm : ∀ k ∈ s, (c k • basisVec k) (m : OnePoint ℕ) = if k = m then c m else 0 := by
      intro k _
      change c k * basisVec k (m : OnePoint ℕ) = if k = m then c m else 0
      rw [basisVec_apply_coe]
      split_ifs with h1 h2
      · subst h1; simp
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hm
    · exact hc m hm
    · simp

private lemma dual_basis_norm_summable (μ : StrongDual ℂ C(OnePoint ℕ, ℂ)) :
    Summable (fun k => ‖μ (basisVec k)‖) ∧ ∑' k, ‖μ (basisVec k)‖ ≤ ‖μ‖ := by
  have hbound : ∀ s : Finset ℕ, ∑ k ∈ s, ‖μ (basisVec k)‖ ≤ ‖μ‖ := by
    intro s
    let c : ℕ → ℂ := fun k =>
      if μ (basisVec k) = 0 then 0 else (‖μ (basisVec k)‖ : ℂ) / μ (basisVec k)
    have hc : ∀ k ∈ s, ‖c k‖ ≤ 1 := by
      intro k _
      dsimp [c]
      split_ifs with h
      · simp
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    have hsum : (∑ k ∈ s, (‖μ (basisVec k)‖ : ℂ)) = μ (∑ k ∈ s, c k • basisVec k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp [c]
      split_ifs with h
      · simp [h]
      · rw [div_mul_cancel₀ _ h]
    calc ∑ k ∈ s, ‖μ (basisVec k)‖
        = ‖(∑ k ∈ s, (‖μ (basisVec k)‖ : ℂ))‖ := by
            norm_cast
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)]
      _ = ‖μ (∑ k ∈ s, c k • basisVec k)‖ := by rw [hsum]
      _ ≤ ‖μ‖ * ‖∑ k ∈ s, c k • basisVec k‖ := μ.le_opNorm _
      _ ≤ ‖μ‖ * 1 := mul_le_mul_of_nonneg_left (basisVec_sum_norm_le s c hc) (norm_nonneg _)
      _ = ‖μ‖ := mul_one _
  have hs : Summable (fun k => ‖μ (basisVec k)‖) :=
    summable_of_sum_le (fun k => norm_nonneg _) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

private lemma dual_basis_indicator_summable (μ : StrongDual ℂ C(OnePoint ℕ, ℂ)) (S : Set ℕ) :
    Summable (fun k => if k ∈ S then μ (basisVec k) else 0) := by
  refine Summable.of_norm ?_
  refine (dual_basis_norm_summable μ).1.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
  split_ifs <;> simp

private def subsetFunctional (S : Set ℕ) : StrongDual ℂ (StrongDual ℂ C(OnePoint ℕ, ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun μ => ∑' k, if k ∈ S then μ (basisVec k) else 0
      map_add' := fun μ ν => by
        have h1 := dual_basis_indicator_summable μ S
        have h2 := dual_basis_indicator_summable ν S
        have hsum : (fun k => if k ∈ S then (μ + ν) (basisVec k) else 0) =
            (fun k => (if k ∈ S then μ (basisVec k) else 0) +
              (if k ∈ S then ν (basisVec k) else 0)) := by
          ext k
          change (if k ∈ S then μ (basisVec k) + ν (basisVec k) else 0) = _
          split_ifs <;> simp
        rw [hsum, h1.tsum_add h2]
      map_smul' := fun c μ => by
        have h1 := dual_basis_indicator_summable μ S
        simp only [RingHom.id_apply]
        have hsmul : (fun k => if k ∈ S then (c • μ) (basisVec k) else 0) =
            (fun k => c • (if k ∈ S then μ (basisVec k) else 0)) := by
          ext k
          change (if k ∈ S then c * μ (basisVec k) else 0) = _
          split_ifs <;> simp
        rw [hsmul, h1.tsum_const_smul c] }
    1
    fun μ => by
      rw [one_mul]
      have hle : Summable (fun k => ‖if k ∈ S then μ (basisVec k) else 0‖) :=
        (dual_basis_norm_summable μ).1.of_nonneg_of_le (fun k => norm_nonneg _) fun k => by
          split_ifs <;> simp
      calc ‖∑' k, if k ∈ S then μ (basisVec k) else 0‖
          ≤ ∑' k, ‖if k ∈ S then μ (basisVec k) else 0‖ := norm_tsum_le_tsum_norm hle
        _ ≤ ∑' k, ‖μ (basisVec k)‖ :=
            hle.tsum_le_tsum (fun k => by split_ifs <;> simp) (dual_basis_norm_summable μ).1
        _ ≤ ‖μ‖ := (dual_basis_norm_summable μ).2

private def evalAt (k : ℕ) : StrongDual ℂ C(OnePoint ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f (k : OnePoint ℕ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun f => by simpa using ContinuousMap.norm_coe_le_norm f (k : OnePoint ℕ)

private lemma evalAt_norm_le (k : ℕ) : ‖evalAt k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma subsetFunctional_evalAt (S : Set ℕ) (k : ℕ) :
    subsetFunctional S (evalAt k) = if k ∈ S then 1 else 0 := by
  change (∑' m, if m ∈ S then evalAt k (basisVec m) else 0) = if k ∈ S then 1 else 0
  have hterm : (fun m => if m ∈ S then evalAt k (basisVec m) else 0) =
      (fun m => if m = k then (if k ∈ S then (1 : ℂ) else 0) else 0) := by
    ext m
    change (if m ∈ S then basisVec m (k : OnePoint ℕ) else 0) = _
    rw [basisVec_apply_coe]
    by_cases hm : m = k
    · subst hm; simp
    · have hm' : k ≠ m := Ne.symm hm
      simp [hm, hm']
  rw [hterm, tsum_ite_eq]

private lemma subsetFunctional_dist {S T : Set ℕ} (hST : S ≠ T) :
    1 ≤ dist (subsetFunctional S) (subsetFunctional T) := by
  have hex : ∃ k, (k ∈ S ∧ k ∉ T) ∨ (k ∈ T ∧ k ∉ S) := by
    by_contra h
    apply hST
    ext k
    exact ⟨fun hk => by_contra fun hkT => h ⟨k, Or.inl ⟨hk, hkT⟩⟩,
      fun hk => by_contra fun hkS => h ⟨k, Or.inr ⟨hk, hkS⟩⟩⟩
  obtain ⟨k, h⟩ := hex
  have hdiff : ‖subsetFunctional S (evalAt k) - subsetFunctional T (evalAt k)‖ = 1 := by
    rw [subsetFunctional_evalAt, subsetFunctional_evalAt]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  have hd : dist (subsetFunctional S) (subsetFunctional T) =
      ‖subsetFunctional S - subsetFunctional T‖ :=
    dist_eq_norm (subsetFunctional S) (subsetFunctional T)
  rw [hd]
  calc (1 : ℝ) = ‖(subsetFunctional S - subsetFunctional T) (evalAt k)‖ := hdiff.symm
    _ ≤ ‖subsetFunctional S - subsetFunctional T‖ * ‖evalAt k‖ :=
        (subsetFunctional S - subsetFunctional T).le_opNorm _
    _ ≤ ‖subsetFunctional S - subsetFunctional T‖ * 1 :=
        mul_le_mul_of_nonneg_left (evalAt_norm_le k)
          (norm_nonneg (subsetFunctional S - subsetFunctional T))
    _ = ‖subsetFunctional S - subsetFunctional T‖ := mul_one _

private lemma not_separable_double_dual :
    ¬ TopologicalSpace.SeparableSpace (StrongDual ℂ (StrongDual ℂ C(OnePoint ℕ, ℂ))) := by
  intro hsep
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    (StrongDual ℂ (StrongDual ℂ C(OnePoint ℕ, ℂ)))
  have hchoose : ∀ S : Set ℕ, ∃ d ∈ D, dist (subsetFunctional S) d < 1 / 2 := by
    intro S
    obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty (Metric.ball (subsetFunctional S) (1 / 2))
      Metric.isOpen_ball ⟨subsetFunctional S, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨d, hd2, by simpa [Metric.mem_ball, dist_comm] using hd1⟩
  choose d hdD hdd using hchoose
  have hinj : Function.Injective (fun S : Set ℕ => (⟨d S, hdD S⟩ : D)) := by
    intro S T hST
    by_contra hne
    have h1 := subsetFunctional_dist hne
    have h2 : d S = d T := congrArg Subtype.val hST
    have h3 : dist (subsetFunctional S) (subsetFunctional T) < 1 := by
      calc dist (subsetFunctional S) (subsetFunctional T)
          ≤ dist (subsetFunctional S) (d S) + dist (d S) (subsetFunctional T) := dist_triangle _ _ _
        _ = dist (subsetFunctional S) (d S) + dist (subsetFunctional T) (d T) := by
            rw [h2, dist_comm (d T)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hdd S) (hdd T)
        _ = 1 := by norm_num
    linarith
  have : Countable D := hDc.to_subtype
  have hcnt : Countable (Set ℕ) := hinj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  let A : Set ℕ := {n | n ∉ g n}
  obtain ⟨n, hn⟩ := hg A
  have hmem : n ∈ A ↔ n ∉ A := by
    calc n ∈ A ↔ n ∉ g n := Iff.rfl
      _ ↔ n ∉ A := by rw [hn]
  exact iff_not_self hmem

end

end MO405638

theorem OMA.solution : type_of% @OMA.S_mo_405638.main := by
  refine ⟨fun n => Fin (n + 1) → ℂ, inferInstance, MO405638.phi, MO405638.phi_isometry,
    C(OnePoint ℕ, ℂ), inferInstance, MO405638.iota, MO405638.iota_isometry,
    MO405638.iota_compat, MO405638.iota_dense, ?_, ?_⟩
  · let ψ : ∀ n, StrongDual ℂ (StrongDual ℂ (Fin (n + 1) → ℂ)) →ₗᵢ[ℂ] C(OnePoint ℕ, ℂ) :=
      fun n => (MO405638.starAlgHomToLi (MO405638.iota n) (MO405638.iota_isometry n)).comp
        (MO405638.doubleDualEquiv (Fin (n + 1) → ℂ)).symm.toLinearIsometry
    refine ⟨C(OnePoint ℕ, ℂ), inferInstance, ψ, ?_, ?_⟩
    · intro n μ
      let e₁ := MO405638.doubleDualEquiv (Fin (n + 1) → ℂ)
      let e₂ := MO405638.doubleDualEquiv (Fin (n + 2) → ℂ)
      let x := e₁.symm μ
      have hx : μ = NormedSpace.inclusionInDoubleDualLi ℂ x := by
        rw [← MO405638.doubleDualEquiv_apply]
        exact (e₁.apply_symm_apply μ).symm
      have hdd : OMA.S_mo_405638.doubleDualMap
          (OMA.S_mo_405638.starAlgHomToCLM (MO405638.phi n) (MO405638.phi_isometry n)) μ =
          e₂ (MO405638.phi n x) := by
        rw [hx, MO405638.doubleDualMap_inclusion, MO405638.doubleDualEquiv_apply]
        rfl
      change MO405638.iota (n + 1) (e₂.symm _) = MO405638.iota n x
      rw [hdd, e₂.symm_apply_apply]
      exact MO405638.iota_compat n x
    · have hEq : (⋃ n, Set.range (ψ n)) = ⋃ n, Set.range (MO405638.iota n) := by
        congr 1; funext n; ext y
        simp only [Set.mem_range, ψ, LinearIsometry.coe_comp, Function.comp_apply]
        constructor
        · rintro ⟨μ, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨MO405638.doubleDualEquiv (Fin (n + 1) → ℂ) x, by simp [MO405638.starAlgHomToLi]⟩
      rw [hEq]
      exact MO405638.iota_dense
  · intro B _ _ _ ψ _ hdense ⟨e⟩
    have hsepB : TopologicalSpace.SeparableSpace B :=
      MO405638.separable_inductive_limit (fun n => Fin (n + 1) → ℂ) B ψ hdense
    have hsepDD : TopologicalSpace.SeparableSpace
        (StrongDual ℂ (StrongDual ℂ C(OnePoint ℕ, ℂ))) := by
      rw [← TopologicalSpace.isSeparable_univ_iff, ← e.surjective.range_eq, ← Set.image_univ]
      exact (TopologicalSpace.isSeparable_univ_iff.2 hsepB).image e.continuous
    exact MO405638.not_separable_double_dual hsepDD
