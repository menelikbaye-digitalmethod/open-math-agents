import OMAStatements.S_mo_466045

namespace OMA.Aux_mo_466045

open MeasureTheory ProbabilityTheory OMA.S_mo_466045

private noncomputable def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

private noncomputable def subSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

private noncomputable def permSimplex {N : ℕ} (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x | x ∈ unitCube N ∧ StrictMono (x ∘ σ)}

private noncomputable def orderedSpacings (N : ℕ) (y : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  let ep : Fin (N + 2) → ℝ := Fin.snoc (Fin.cons 0 y) 1
  fun k => ep k.succ - ep k.castSucc

private lemma measurable_orderStats (N : ℕ) : Measurable (orderStats (N := N)) := by
  refine measurable_pi_lambda _ fun k => measurable_of_Iic fun a => ?_
  have heq : (fun x : Fin N → ℝ => orderStats x k) ⁻¹' Set.Iic a =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => k.val < S.card),
        ⋂ i ∈ S, (fun x : Fin N → ℝ => x i) ⁻¹' Set.Iic a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, orderStats, Function.comp_apply, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, exists_prop]
    have hcard : (Finset.univ.filter fun i => x (Tuple.sort x i) ≤ a).card =
        (Finset.univ.filter fun i => x i ≤ a).card := by
      refine Finset.card_bij (fun i _ => Tuple.sort x i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i j _ _ hij
        exact (Tuple.sort x).injective hij
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(Tuple.sort x).symm j, by simpa using hj, by simp⟩
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i => x i ≤ a, ?_, fun i hi => ?_⟩
      · rw [← hcard]
        exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).2 hx
      · exact (Finset.mem_filter.1 hi).2
    · rintro ⟨S, hS, hSx⟩
      refine (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).1 ?_
      change k.val < (Finset.univ.filter fun i => x (Tuple.sort x i) ≤ a).card
      rw [hcard]
      have hsub : S ⊆ Finset.univ.filter fun i => x i ≤ a := by
        intro i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSx i hi⟩
      exact lt_of_lt_of_le hS (Finset.card_le_card hsub)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun S _ =>
    Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i measurableSet_Iic

private lemma measurable_orderedSpacings (N : ℕ) : Measurable (orderedSpacings N) := by
  have hcons : Measurable (fun y : Fin N → ℝ =>
      (Fin.cons (α := fun _ => ℝ) 0 y : Fin (N + 1) → ℝ)) :=
    measurable_pi_lambda _ fun j => Fin.cases measurable_const (fun i => measurable_pi_apply i) j
  have hsnoc : Measurable (fun z : Fin (N + 1) → ℝ =>
      (Fin.snoc (α := fun _ => ℝ) z 1 : Fin (N + 2) → ℝ)) :=
    measurable_pi_lambda _ fun r =>
      Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_const)
        (fun j => by simp only [Fin.snoc_castSucc]; exact measurable_pi_apply j) r
  refine measurable_pi_lambda _ fun k => ?_
  exact ((measurable_pi_apply k.succ).comp (hsnoc.comp hcons)).sub
    ((measurable_pi_apply k.castSucc).comp (hsnoc.comp hcons))

private lemma measurable_intervalLengths (N : ℕ) : Measurable (intervalLengths N) := by
  have heq : intervalLengths N = fun x => orderedSpacings N (orderStats x) := rfl
  rw [heq]
  exact (measurable_orderedSpacings N).comp (measurable_orderStats N)

private lemma measurable_simplexEmbed (N : ℕ) : Measurable (simplexEmbed N) := by
  refine measurable_pi_lambda _ fun k => ?_
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [simplexEmbed, Fin.snoc_last]
    exact measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  · simp only [simplexEmbed, Fin.snoc_castSucc]
    exact measurable_pi_apply i

private lemma measurableSet_unitCube (N : ℕ) : MeasurableSet (unitCube N) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma measurableSet_subSimplex (N : ℕ) : MeasurableSet (subSimplex N) := by
  have heq : subSimplex N =
      (⋂ i : Fin N, (fun u : Fin N → ℝ => u i) ⁻¹' Set.Ici 0) ∩
        ((fun u : Fin N → ℝ => ∑ i : Fin N, u i) ⁻¹' Set.Iic 1) := by
    ext u
    simp [subSimplex]
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ici).inter
    ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurableSet_Iic)

private lemma measurableSet_permSimplex {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet (permSimplex σ) := by
  have heq : permSimplex σ = unitCube N ∩
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i < j), {x : Fin N → ℝ | x (σ i) < x (σ j)} := by
    ext x
    simp only [permSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, StrictMono]
    rfl
  rw [heq]
  refine (measurableSet_unitCube N).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

private lemma sort_eq_of_strictMono {N : ℕ} {x : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hx : StrictMono (x ∘ σ)) : Tuple.sort x = σ := by
  have hinj : Function.Injective x := by
    have h1 : Function.Injective (x ∘ σ) := hx.injective
    intro a b hab
    exact σ.apply_symm_apply a ▸ σ.apply_symm_apply b ▸
      congrArg σ (h1 (by simpa using hab))
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  let e : Equiv.Perm (Fin N) := σ⁻¹ * Tuple.sort x
  have he : StrictMono e := by
    intro i j hij
    have hlt : x (σ (e i)) < x (σ (e j)) := by
      simpa [e, Equiv.Perm.mul_apply] using hmono hij
    exact hx.lt_iff_lt.mp hlt
  let eo : Fin N ≃o Fin N :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        exact he.le_iff_le }
  have hsub : eo = OrderIso.refl (Fin N) := Subsingleton.elim _ _
  have he1 : e = 1 := by
    ext i
    exact congrArg Fin.val (congrArg (fun f : Fin N ≃o Fin N => f i) hsub)
  calc
    Tuple.sort x = σ * (σ⁻¹ * Tuple.sort x) := by group
    _ = σ * e := rfl
    _ = σ := by rw [he1, mul_one]

private lemma intervalLengths_eq_on_perm {N : ℕ} {x : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hx : StrictMono (x ∘ σ)) :
    intervalLengths N x = orderedSpacings N (x ∘ σ) := by
  simp only [intervalLengths, orderedSpacings, orderStats, sort_eq_of_strictMono hx]

private lemma hyperplane_volume_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Fin N → ℝ)) {x | x i = x j} = 0 := by
  let f : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i - x j
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hker : ({x : Fin N → ℝ | x i = x j} : Set (Fin N → ℝ)) =
      (LinearMap.ker f : Set (Fin N → ℝ)) := by
    ext x
    simp [f, sub_eq_zero]
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    have h0 : Pi.single i (1 : ℝ) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    simp [f, hij.symm] at h0
  rw [hker]
  exact Measure.addHaar_submodule volume _ hne

private lemma tieSet_volume_zero (N : ℕ) :
    (volume : Measure (Fin N → ℝ)) {x | ¬ Function.Injective x} = 0 := by
  have hsub : {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {x : Fin N → ℝ | x i = x j} := by
    intro x hx
    dsimp only [Function.Injective] at hx
    push Not at hx
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hx
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij_ne, hij_eq⟩⟩⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => hyperplane_volume_zero hij

private noncomputable def cumSumLin (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun u k := ∑ i : Fin N, if i ≤ k then u i else 0
  map_add' u v := by
    ext k
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c u := by
    ext k
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private lemma cumSumLin_det (N : ℕ) : LinearMap.det (cumSumLin N) = 1 := by
  rw [← LinearMap.det_toMatrix']
  have htri : (LinearMap.toMatrix' (cumSumLin N)).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [LinearMap.toMatrix'_apply, cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp [not_le.mpr hij']
    · intro k _ hkj
      simp [hkj]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [LinearMap.toMatrix'_apply, cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

private noncomputable def diffVec {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  fun k => if h : (k : ℕ) = 0 then y k else y k - y ⟨k.val - 1, by omega⟩

private lemma sum_filter_le_diffVec_aux {N : ℕ} (y : Fin N → ℝ) :
    ∀ (n : ℕ) (hn : n < N),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ ⟨n, hn⟩), diffVec y i = y ⟨n, hn⟩
  | 0, hn => by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [diffVec]
    · intro i hi hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      exact False.elim (hne (Fin.ext (Nat.le_zero.mp hi)))
    · intro h
      exact False.elim (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩))
  | n + 1, hn => by
    have hn' : n < N := by omega
    have hsplit : Finset.univ.filter (fun i : Fin N => i ≤ ⟨n + 1, hn⟩) =
        insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun i : Fin N => i ≤ ⟨n, hn'⟩)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp [Fin.le_def]), sum_filter_le_diffVec_aux y n hn']
    have hd : diffVec y ⟨n + 1, hn⟩ = y ⟨n + 1, hn⟩ - y ⟨n, hn'⟩ := by simp [diffVec]
    rw [hd]
    ring

private lemma sum_filter_le_diffVec {N : ℕ} (y : Fin N → ℝ) (k : Fin N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ k), diffVec y i = y k :=
  sum_filter_le_diffVec_aux y k.val k.isLt

private lemma orderedSpacings_cumSumLin (N : ℕ) (hN : 1 ≤ N) (u : Fin N → ℝ) :
    orderedSpacings N (cumSumLin N u) = simplexEmbed N u := by
  cases N with
  | zero => omega
  | succ m =>
    ext k
    dsimp only [orderedSpacings, simplexEmbed]
    have hlast : cumSumLin (m + 1) u (Fin.last m) = ∑ i : Fin (m + 1), u i := by
      simp only [cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.le_last i]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, ← Fin.succ_last m, Fin.cons_succ, hlast,
        Fin.succ_last, Fin.snoc_last]
    · rw [← Fin.castSucc_succ j, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.cons_succ]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.castSucc_zero, Fin.cons_zero, sub_zero]
        simp only [cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          have : ¬ i ≤ 0 := fun h => hi0 (Fin.le_zero_iff.mp h)
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ 0))
      · rw [Fin.castSucc_succ j', Fin.cons_succ]
        simp only [cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j'.succ]
        · simp
        · intro i _ hij
          have hlt1 : i ≤ j'.succ ↔ i ≤ j'.castSucc := by
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
            have : i.val ≠ j'.val + 1 := fun h => hij (Fin.ext h)
            omega
          split_ifs with h1 h2 <;> simp_all
        · intro h; exact False.elim (h (Finset.mem_univ j'.succ))

private lemma permSimplex_one_subset_cumSum (N : ℕ) (hN : 1 ≤ N) :
    permSimplex (1 : Equiv.Perm (Fin N)) ⊆ cumSumLin N '' subSimplex N := by
  intro y hy
  obtain ⟨hycube, hymono⟩ := hy
  refine ⟨diffVec y, ⟨fun i => ?_, ?_⟩, ?_⟩
  · dsimp only [diffVec]
    split_ifs with h
    · exact (hycube i (Set.mem_univ i)).1
    · exact sub_nonneg.mpr (hymono.monotone (Fin.le_def.mpr (Nat.sub_le i.val 1)))
  · have huniv : (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (fun i : Fin N => i ≤ ⟨N - 1, by omega⟩) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, Fin.le_def, true_iff]
      exact Nat.le_pred_of_lt i.isLt
    rw [huniv, sum_filter_le_diffVec y ⟨N - 1, by omega⟩]
    exact (hycube ⟨N - 1, by omega⟩ (Set.mem_univ _)).2
  · ext k
    simp only [cumSumLin, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_filter]
    exact sum_filter_le_diffVec y k

private lemma cumSum_diff_permSimplex_null (N : ℕ) :
    (volume : Measure (Fin N → ℝ))
      ((cumSumLin N '' subSimplex N) \ permSimplex (1 : Equiv.Perm (Fin N))) = 0 := by
  refine measure_mono_null ?_ (tieSet_volume_zero N)
  rintro y ⟨⟨u, ⟨hu0, hu1⟩, rfl⟩, hnot⟩
  have hmono : Monotone (cumSumLin N u) := by
    intro i j hij
    simp only [cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (le_trans h1 hij))
    · exact hu0 k
    · exact le_rfl
  have hcube : cumSumLin N u ∈ unitCube N := by
    intro k _
    simp only [Set.mem_Icc, cumSumLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨Finset.sum_nonneg fun i _ => by split_ifs; exact hu0 i; exact le_rfl, ?_⟩
    exact (Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact hu0 i).trans hu1
  have hnot_strict : ¬ StrictMono (cumSumLin N u) := fun hs => hnot ⟨hcube, hs⟩
  dsimp only [StrictMono] at hnot_strict
  push Not at hnot_strict
  obtain ⟨i, j, hij, hle⟩ := hnot_strict
  intro hinj
  exact hij.ne (hinj (le_antisymm (hmono hij.le) hle))

end OMA.Aux_mo_466045

open MeasureTheory ProbabilityTheory OMA.S_mo_466045 OMA.Aux_mo_466045 in
theorem OMA.solution : type_of% @OMA.S_mo_466045.main := by
  intro N hN Ω _ P _ X hX hIndep
  have hLaw : ∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
    intro i
    refine ⟨?_, hX i⟩
    by_contra hnm
    have h0 := Measure.map_of_not_aemeasurable hnm
    rw [hX i] at h0
    have h1 : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 0 := by rw [h0]; rfl
    simp [Real.volume_Icc] at h1
  have hPi : Measure.map (fun ω i => X i ω) P = volume.restrict (unitCube N) := by
    rw [(hIndep.hasLaw_pi hLaw).map_eq, ← Measure.restrict_pi_pi, ← volume_pi]
    rfl
  have hMap : Measure.map (fun ω => intervalLengths N (fun i => X i ω)) P =
      (volume.restrict (unitCube N)).map (intervalLengths N) := by
    change Measure.map (intervalLengths N ∘ fun ω i => X i ω) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_intervalLengths N).aemeasurable
      (hIndep.hasLaw_pi hLaw).aemeasurable, hPi]
  rw [hMap]
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_intervalLengths N) hA,
    Measure.restrict_apply ((measurable_intervalLengths N) hA),
    dirichletOne, Measure.map_apply (measurable_simplexEmbed N) hA,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ((measurable_simplexEmbed N) hA)]
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin N) =>
      permSimplex σ ∩ intervalLengths N ⁻¹' A) := by
    intro σ τ hst
    refine Set.disjoint_left.2 fun x hx1 hx2 => hst ?_
    exact (sort_eq_of_strictMono hx1.1.2).symm.trans (sort_eq_of_strictMono hx2.1.2)
  have hcov : (volume : Measure (Fin N → ℝ))
      ((unitCube N ∩ intervalLengths N ⁻¹' A) \
        ⋃ σ : Equiv.Perm (Fin N), (permSimplex σ ∩ intervalLengths N ⁻¹' A)) = 0 := by
    refine measure_mono_null ?_ (tieSet_volume_zero N)
    rintro x ⟨⟨hxc, hxA⟩, hnot⟩
    intro hinj
    apply hnot
    refine Set.mem_iUnion.2 ⟨Tuple.sort x, ⟨⟨hxc, ?_⟩, hxA⟩⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  have hsub_u : (⋃ σ : Equiv.Perm (Fin N), (permSimplex σ ∩ intervalLengths N ⁻¹' A)) ⊆
      unitCube N ∩ intervalLengths N ⁻¹' A :=
    Set.iUnion_subset fun _ => Set.inter_subset_inter_left _ fun _ hx => hx.1
  have hmeas_union : MeasurableSet
      (⋃ σ : Equiv.Perm (Fin N), (permSimplex σ ∩ intervalLengths N ⁻¹' A)) :=
    MeasurableSet.iUnion fun σ =>
      (measurableSet_permSimplex σ).inter ((measurable_intervalLengths N) hA)
  rw [Set.inter_comm (intervalLengths N ⁻¹' A) (unitCube N),
    ← Set.sdiff_union_of_subset hsub_u, measure_union disjoint_sdiff_self_left hmeas_union,
    hcov, zero_add, measure_iUnion hdisj fun σ =>
      (measurableSet_permSimplex σ).inter ((measurable_intervalLengths N) hA)]
  have hperm_eq : ∀ σ : Equiv.Perm (Fin N),
      (volume : Measure (Fin N → ℝ)) (permSimplex σ ∩ intervalLengths N ⁻¹' A) =
        volume (permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A) := by
    intro σ
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm
    have hpre : permSimplex σ ∩ intervalLengths N ⁻¹' A =
        e ⁻¹' (permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A) := by
      ext x
      have he_apply : (e x : Fin N → ℝ) = x ∘ σ := by
        ext i
        change Equiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm x i = x (σ i)
        simpa using Equiv.piCongrLeft_apply (fun _ : Fin N => ℝ) σ.symm x i
      simp only [Set.mem_inter_iff, Set.mem_preimage, permSimplex, unitCube, Set.mem_univ_pi,
        Set.mem_ofPred_eq, he_apply, Equiv.Perm.coe_one, Function.comp_id]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxA⟩
        refine ⟨⟨fun i => hx1 (σ i), hx2⟩, ?_⟩
        simpa [intervalLengths_eq_on_perm hx2] using hxA
      · rintro ⟨⟨hx1, hx2⟩, hxA⟩
        refine ⟨⟨fun i => by simpa using hx1 (σ.symm i), hx2⟩, ?_⟩
        simpa [intervalLengths_eq_on_perm hx2] using hxA
    rw [hpre]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm).measure_preimage
      ((measurableSet_permSimplex 1).inter ((measurable_orderedSpacings N) hA)).nullMeasurableSet
  simp_rw [hperm_eq, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hs_meas : MeasurableSet (permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A) :=
    (measurableSet_permSimplex 1).inter ((measurable_orderedSpacings N) hA)
  have him_sub : permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A ⊆
      cumSumLin N '' subSimplex N ∩ orderedSpacings N ⁻¹' A :=
    Set.inter_subset_inter_left _ (permSimplex_one_subset_cumSum N hN)
  have him_null : (volume : Measure (Fin N → ℝ))
      ((cumSumLin N '' subSimplex N ∩ orderedSpacings N ⁻¹' A) \
        (permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A)) = 0 := by
    refine measure_mono_null ?_ (cumSum_diff_permSimplex_null N)
    rintro y ⟨⟨hy1, hyA⟩, hnot⟩
    exact ⟨hy1, fun hy2 => hnot ⟨hy2, hyA⟩⟩
  have heq_vol : (volume : Measure (Fin N → ℝ))
      (permSimplex (1 : Equiv.Perm (Fin N)) ∩ orderedSpacings N ⁻¹' A) =
      volume (cumSumLin N '' subSimplex N ∩ orderedSpacings N ⁻¹' A) := by
    conv_rhs =>
      rw [← Set.sdiff_union_of_subset him_sub,
        measure_union disjoint_sdiff_self_left hs_meas, him_null, zero_add]
  rw [heq_vol]
  have him_eq : cumSumLin N '' subSimplex N ∩ orderedSpacings N ⁻¹' A =
      cumSumLin N '' (subSimplex N ∩ simplexEmbed N ⁻¹' A) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hyA⟩
      refine ⟨u, ⟨hu, ?_⟩, rfl⟩
      simpa [orderedSpacings_cumSumLin N hN u] using hyA
    · rintro ⟨u, ⟨hu, huA⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      simpa [orderedSpacings_cumSumLin N hN u] using huA
  rw [him_eq, Measure.addHaar_image_linearMap, cumSumLin_det, abs_one, ENNReal.ofReal_one, one_mul,
    Set.inter_comm (subSimplex N)]
  rfl
