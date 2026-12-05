import OMAStatements.S_mo_402314

open scoped Classical InnerProductSpace

namespace MO402314Proof

open OMA.S_mo_402314

/-! ### Part 1: Spectrum and canonical ordered eigenvalues of compact positive operators -/

private lemma eigenvalue_nonneg_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hTp : T.IsPositive)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (T : Module.End ℝ H) μ) : 0 ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eq : T v = μ • v := by simpa using Module.End.mem_eigenspace_iff.mp hv.1
  have hnn : 0 ≤ ⟪T v, v⟫_ℝ := hTp.inner_nonneg_left v
  rw [hv_eq, real_inner_smul_left] at hnn
  have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv_ne
  exact nonneg_of_mul_nonneg_left hnn hvv

private lemma eigenvectors_orthogonal_of_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hTs : T.IsSymmetric)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {v₁ v₂ : H}
    (hv₁ : T v₁ = μ₁ • v₁) (hv₂ : T v₂ = μ₂ • v₂) : ⟪v₁, v₂⟫_ℝ = 0 := by
  have h1 : μ₁ * ⟪v₁, v₂⟫_ℝ = ⟪T v₁, v₂⟫_ℝ := by rw [hv₁, real_inner_smul_left]
  have h2 : ⟪T v₁, v₂⟫_ℝ = ⟪v₁, T v₂⟫_ℝ := hTs v₁ v₂
  have h3 : ⟪v₁, T v₂⟫_ℝ = μ₂ * ⟪v₁, v₂⟫_ℝ := by rw [hv₂, real_inner_smul_right]
  have hsub : (μ₁ - μ₂) * ⟪v₁, v₂⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma finite_hasEigenvalue_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTs : T.IsSymmetric) {δ : ℝ} (hδ : 0 < δ) :
    ({μ : ℝ | δ ≤ μ ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}).Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {μ : ℝ | δ ≤ μ ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ} := hinf
  let f := hinf'.natEmbedding
  have hv : ∀ n : ℕ, ∃ v : H, ‖v‖ = 1 ∧ T v = (f n).1 • v := by
    intro n
    obtain ⟨w, hw⟩ := (f n).2.2.exists_hasEigenvector
    have hw_ne : w ≠ 0 := hw.2
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm], ?_⟩
    have hw_eq : T w = (f n).1 • w := by simpa using Module.End.mem_eigenspace_iff.mp hw.1
    rw [map_smul, hw_eq, smul_comm]
  choose v hv_norm hv_eq using hv
  have hortho : ∀ m n : ℕ, m ≠ n → ⟪v m, v n⟫_ℝ = 0 := by
    intro m n hmn
    have hne : (f m).1 ≠ (f n).1 := fun h => hmn (f.injective (Subtype.ext h))
    exact eigenvectors_orthogonal_of_ne hTs hne (hv_eq m) (hv_eq n)
  have hdist : ∀ m n : ℕ, m ≠ n → δ ≤ dist (T (v m)) (T (v n)) := by
    intro m n hmn
    rw [dist_eq_norm, hv_eq m, hv_eq n]
    have hsq : ‖(f m).1 • v m - (f n).1 • v n‖ ^ 2 = (f m).1 ^ 2 + (f n).1 ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, hv_norm m, hv_norm n, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hortho m n hmn]
      simp [Real.norm_eq_abs]
    have hge : δ ^ 2 ≤ ‖(f m).1 • v m - (f n).1 • v n‖ ^ 2 := by
      have hm : δ ≤ (f m).1 := (f m).2.1
      have hn : δ ≤ (f n).1 := (f n).2.1
      nlinarith
    nlinarith [norm_nonneg ((f m).1 • v m - (f n).1 • v n)]
  have hcomp : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    hTc.isCompact_closure_image_of_bounded Metric.isBounded_closedBall
  have htb : TotallyBounded (T '' Metric.closedBall (0 : H) 1) :=
    hcomp.totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, ht, hcov⟩ := htb (δ / 2) (half_pos hδ)
  have hmem : ∀ n : ℕ, ∃ y ∈ t, T (v n) ∈ Metric.ball y (δ / 2) := by
    intro n
    have hvn : T (v n) ∈ T '' Metric.closedBall (0 : H) 1 :=
      ⟨v n, by simp [hv_norm n], rfl⟩
    have := hcov hvn
    simp only [Set.mem_iUnion, exists_prop] at this
    exact this
  choose y hy_mem hy_ball using hmem
  have : Finite t := ht.to_subtype
  obtain ⟨m, n, hmn, hyeq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨y n, hy_mem n⟩ : t))
  have hy_eq' : y m = y n := congrArg Subtype.val hyeq
  have hd1 : dist (T (v m)) (y m) < δ / 2 := hy_ball m
  have hd2 : dist (T (v n)) (y m) < δ / 2 := hy_eq' ▸ hy_ball n
  have hlt : dist (T (v m)) (T (v n)) < δ := by
    calc dist (T (v m)) (T (v n))
        ≤ dist (T (v m)) (y m) + dist (y m) (T (v n)) := dist_triangle _ _ _
      _ = dist (T (v m)) (y m) + dist (T (v n)) (y m) := by rw [dist_comm (y m) (T (v n))]
      _ < δ / 2 + δ / 2 := add_lt_add hd1 hd2
      _ = δ := add_halves δ
  linarith [hdist m n hmn]

private noncomputable def posEigFinsetGe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTs : T.IsSymmetric) (δ : ℝ) (hδ : 0 < δ) : Finset ℝ :=
  (finite_hasEigenvalue_ge hTc hTs hδ).toFinset

private lemma mem_posEigFinsetGe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTs : T.IsSymmetric) {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} :
    μ ∈ posEigFinsetGe hTc hTs δ hδ ↔
      δ ≤ μ ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ := by
  simp [posEigFinsetGe]

private lemma exists_orderedPosEigenvalues_and_eigenvectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (hTp : T.IsPositive) :
    ∃ (lam : ℕ → ℝ) (u : ℕ → H),
      IsOrderedPosEigenvalues T lam ∧
      (∀ i j : ℕ, 0 < lam i → 0 < lam j → i ≠ j → ⟪u i, u j⟫_ℝ = 0) ∧
      (∀ i : ℕ, 0 < lam i → ‖u i‖ = 1 ∧ T (u i) = lam i • u i) ∧
      (∀ i : ℕ, lam i = 0 → u i = 0) ∧
      (∀ i : ℕ, T (u i) = lam i • u i) ∧
      (∀ μ : ℝ, 0 < μ → ∀ v ∈ Module.End.eigenspace (T : Module.End ℝ H) μ,
        v ∈ Submodule.span ℝ (Set.range (fun i : {i : ℕ // lam i = μ} => u i.1))) ∧
      (∀ x : H, (∀ i : ℕ, ⟪x, u i⟫_ℝ = 0) → T x = 0) := by
  have hTs : T.IsSymmetric := hTp.isSymmetric
  let S_pos := {μ : ℝ // 0 < μ ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}
  have hfin : ∀ μ : S_pos, FiniteDimensional ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace hTc μ.1 μ.2.1.ne'
  let b : ∀ μ : S_pos,
      OrthonormalBasis (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1)))
        ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1) :=
    fun μ => by
      haveI := hfin μ
      exact stdOrthonormalBasis ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1)
  let EP := Σ μ : S_pos, Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1))
  let countGt : S_pos → ℕ := fun μ =>
    ∑ ν ∈ (posEigFinsetGe hTc hTs μ.1 μ.2.1).filter (fun ν => μ.1 < ν),
      Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν)
  let countGe : S_pos → ℕ := fun μ =>
    ∑ ν ∈ posEigFinsetGe hTc hTs μ.1 μ.2.1,
      Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν)
  have hcount_split : ∀ μ : S_pos,
      countGe μ = countGt μ + Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ.1) := by
    intro μ
    have hpart : posEigFinsetGe hTc hTs μ.1 μ.2.1 =
        insert μ.1 ((posEigFinsetGe hTc hTs μ.1 μ.2.1).filter (fun ν => μ.1 < ν)) := by
      ext ν
      simp only [Finset.mem_insert, Finset.mem_filter, mem_posEigFinsetGe hTc hTs μ.2.1]
      constructor
      · rintro ⟨hle, hν⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · left; rfl
        · right; exact ⟨⟨hle, hν⟩, hlt⟩
      · rintro (rfl | ⟨⟨hle, hν⟩, _⟩)
        · exact ⟨le_rfl, μ.2.2⟩
        · exact ⟨hle, hν⟩
    have hnotin : μ.1 ∉ (posEigFinsetGe hTc hTs μ.1 μ.2.1).filter (fun ν => μ.1 < ν) := by
      simp
    dsimp [countGe]
    rw [hpart, Finset.sum_insert hnotin, add_comm]
  let idx : EP → ℕ := fun p => countGt p.1 + p.2.1
  have hlt_lt : ∀ p q : EP, q.1.1 < p.1.1 → idx p < countGt q.1 := by
    intro p q hqp
    have hp_lt_ge : idx p < countGe p.1 := by
      dsimp [idx]
      rw [hcount_split p.1]
      exact Nat.add_lt_add_left p.2.2 _
    have hge_le_gt : countGe p.1 ≤ countGt q.1 := by
      refine Finset.sum_le_sum_of_subset ?_
      intro ν hν
      simp only [Finset.mem_filter, mem_posEigFinsetGe hTc hTs p.1.2.1,
        mem_posEigFinsetGe hTc hTs q.1.2.1] at hν ⊢
      exact ⟨⟨le_trans (le_of_lt hqp) hν.1, hν.2⟩, lt_of_lt_of_le hqp hν.1⟩
    exact lt_of_lt_of_le hp_lt_ge hge_le_gt
  have hidx_mono : ∀ p q : EP, q.1.1 < p.1.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) → idx p < idx q := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    rcases h with hqp | ⟨hpq, h2⟩
    · exact lt_of_lt_of_le (hlt_lt ⟨p1, p2⟩ ⟨q1, q2⟩ hqp) (Nat.le_add_right _ _)
    · dsimp only at hpq h2
      subst hpq
      dsimp [idx]
      exact Nat.add_lt_add_left h2 _
  have hidx_inj : Function.Injective idx := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    rcases lt_trichotomy p1.1 q1.1 with h1 | h1 | h1
    · exact absurd hpq (hidx_mono ⟨q1, q2⟩ ⟨p1, p2⟩ (Or.inl h1)).ne'
    · have hp1 : p1 = q1 := Subtype.ext h1
      subst hp1
      have h2 : p2.1 = q2.1 := by
        dsimp [idx] at hpq
        omega
      exact congrArg (Sigma.mk p1) (Fin.ext h2)
    · exact absurd hpq (hidx_mono ⟨p1, p2⟩ ⟨q1, q2⟩ (Or.inl h1)).ne
  let epFinsetGe : ∀ (δ : ℝ), 0 < δ → Finset EP := fun δ hδ =>
    (posEigFinsetGe hTc hTs δ hδ).attach.biUnion fun ⟨ν, hν⟩ =>
      (Finset.univ : Finset (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν)))).map
        ⟨fun j => (⟨⟨ν, lt_of_lt_of_le hδ ((mem_posEigFinsetGe hTc hTs hδ).mp hν).1,
          ((mem_posEigFinsetGe hTc hTs hδ).mp hν).2⟩, j⟩ : EP),
          fun j₁ j₂ h => by
            dsimp only at h
            have h' := congrArg (fun r : EP => r.2.1) h
            exact Fin.ext h'⟩
  have hep_mem : ∀ {δ : ℝ} (hδ : 0 < δ) {q : EP}, q ∈ epFinsetGe δ hδ ↔ δ ≤ q.1.1 := by
    intro δ hδ q
    simp only [epFinsetGe, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
      Finset.mem_univ]
    constructor
    · rintro ⟨⟨ν, hν⟩, j, rfl⟩
      exact ((mem_posEigFinsetGe hTc hTs hδ).mp hν).1
    · intro hle
      have hmem : q.1.1 ∈ posEigFinsetGe hTc hTs δ hδ :=
        (mem_posEigFinsetGe hTc hTs hδ).mpr ⟨hle, q.1.2.2⟩
      exact ⟨⟨q.1.1, hmem⟩, q.2, rfl⟩
  have hep_card : ∀ (δ : ℝ) (hδ : 0 < δ),
      (epFinsetGe δ hδ).card =
        ∑ ν ∈ posEigFinsetGe hTc hTs δ hδ,
          Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν) := by
    intro δ hδ
    have hdisj : Set.PairwiseDisjoint ((posEigFinsetGe hTc hTs δ hδ).attach :
        Finset {ν // ν ∈ posEigFinsetGe hTc hTs δ hδ})
        (fun x : {ν // ν ∈ posEigFinsetGe hTc hTs δ hδ} =>
          (Finset.univ : Finset (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) x.1)))).map
            ⟨fun j => (⟨⟨x.1, lt_of_lt_of_le hδ ((mem_posEigFinsetGe hTc hTs hδ).mp x.2).1,
              ((mem_posEigFinsetGe hTc hTs hδ).mp x.2).2⟩, j⟩ : EP),
              fun j₁ j₂ h => by
                dsimp only at h
                exact Fin.ext (congrArg (fun r : EP => r.2.1) h)⟩) := by
      intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hq1 hq2
      rcases hq1 with ⟨_, rfl⟩
      rcases hq2 with ⟨_, heq⟩
      exact hne (Subtype.ext (congrArg (fun r : EP => r.1.1) heq).symm)
    dsimp [epFinsetGe]
    rw [Finset.card_biUnion hdisj]
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_attach (posEigFinsetGe hTc hTs δ hδ)
      (fun ν => Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν))]
  have hidx_down : ∀ (p : EP) (k : ℕ), k < idx p → ∃ q : EP, idx q = k := by
    intro p k hk
    let F_ge := posEigFinsetGe hTc hTs p.1.1 p.1.2.1
    let toS : ∀ ν ∈ F_ge, S_pos := fun ν hν =>
      ⟨ν, lt_of_lt_of_le p.1.2.1 ((mem_posEigFinsetGe hTc hTs p.1.2.1).mp hν).1,
        ((mem_posEigFinsetGe hTc hTs p.1.2.1).mp hν).2⟩
    let T_gt : Finset EP :=
      (F_ge.filter (fun ν => p.1.1 < ν)).attach.biUnion fun ⟨ν, hν⟩ =>
        (Finset.univ : Finset (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν)))).map
          ⟨fun j => (⟨toS ν (Finset.mem_filter.mp hν).1, j⟩ : EP),
            fun j₁ j₂ h => by
              dsimp only at h
              exact Fin.ext (congrArg (fun r : EP => r.2.1) h)⟩
    let T_eq : Finset EP :=
      (Finset.univ.filter (fun j : Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) p.1.1)) =>
        j.1 < p.2.1)).map
          ⟨fun j => (⟨p.1, j⟩ : EP), fun j₁ j₂ h => by
            dsimp only at h
            exact Fin.ext (congrArg (fun r : EP => r.2.1) h)⟩
    let T_p : Finset EP := T_gt ∪ T_eq
    have hdisj : Disjoint T_gt T_eq := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [T_gt, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
        Finset.mem_univ] at hq1
      simp only [T_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq2
      rcases hq1 with ⟨⟨ν, hν⟩, j₁, rfl⟩
      rcases hq2 with ⟨j₂, _, heq⟩
      dsimp only at heq
      have hν_eq : ν = p.1.1 := (congrArg (fun r : EP => r.1.1) heq).symm
      have hlt : p.1.1 < ν := (Finset.mem_filter.mp hν).2
      linarith
    have hTgt_disj : Set.PairwiseDisjoint
        ((F_ge.filter (fun ν => p.1.1 < ν)).attach : Finset {ν // ν ∈ F_ge.filter (fun ν => p.1.1 < ν)})
        (fun x : {ν // ν ∈ F_ge.filter (fun ν => p.1.1 < ν)} =>
          (Finset.univ : Finset (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) x.1)))).map
            ⟨fun j => (⟨toS x.1 (Finset.mem_filter.mp x.2).1, j⟩ : EP), fun j₁ j₂ h => by
              dsimp only at h
              exact Fin.ext (congrArg (fun r : EP => r.2.1) h)⟩) := by
      intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hq1 hq2
      rcases hq1 with ⟨_, rfl⟩
      rcases hq2 with ⟨_, heq⟩
      exact hne (Subtype.ext (congrArg (fun r : EP => r.1.1) heq).symm)
    have hcard_gt : T_gt.card = countGt p.1 := by
      dsimp [T_gt]
      rw [Finset.card_biUnion hTgt_disj]
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      change ∑ x ∈ (F_ge.filter (fun ν => p.1.1 < ν)).attach,
          Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) x.1) = countGt p.1
      rw [Finset.sum_attach (F_ge.filter (fun ν => p.1.1 < ν))
        (fun ν => Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν))]
    have hcard_eq : T_eq.card = p.2.1 := by
      dsimp [T_eq]
      rw [Finset.card_map]
      have hfin_eq : Finset.univ.filter (fun j : Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) p.1.1)) =>
          j.1 < p.2.1) =
          (Finset.range p.2.1).attach.map
            ⟨fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) p.2.2⟩,
              fun m₁ m₂ h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, Fin.ext rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩
          exact Finset.mem_range.mp hm
      rw [hfin_eq, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hcard_Tp : T_p.card = idx p := by
      dsimp [T_p]
      rw [Finset.card_union_of_disjoint hdisj, hcard_gt, hcard_eq]
    have himg_sub : T_p.image idx ⊆ Finset.range (idx p) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hq with hq | hq
      · simp only [T_gt, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
          Finset.mem_univ] at hq
        rcases hq with ⟨⟨ν, hν⟩, j, rfl⟩
        exact hidx_mono _ p (Or.inl (Finset.mem_filter.mp hν).2)
      · simp only [T_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact hidx_mono _ p (Or.inr ⟨rfl, hj⟩)
    have himg_card : (T_p.image idx).card = (Finset.range (idx p)).card := by
      rw [Finset.card_image_of_injective T_p hidx_inj, hcard_Tp, Finset.card_range]
    have himg_eq : T_p.image idx = Finset.range (idx p) :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    have hk_mem : k ∈ T_p.image idx := himg_eq ▸ Finset.mem_range.mpr hk
    rcases Finset.mem_image.mp hk_mem with ⟨q, _, hqk⟩
    exact ⟨q, hqk⟩
  let lam : ℕ → ℝ := fun n => if h : ∃ p : EP, idx p = n then h.choose.1.1 else 0
  let u : ℕ → H := fun n => if h : ∃ p : EP, idx p = n then (b h.choose.1 h.choose.2).1 else 0
  have hlam_zero_iff : ∀ n : ℕ, lam n = 0 ↔ ¬ ∃ p : EP, idx p = n := by
    intro n
    by_cases h : ∃ p : EP, idx p = n
    · simp [lam, h, h.choose.1.2.1.ne']
    · simp [lam, h]
  have hlam_pos_iff : ∀ n : ℕ, 0 < lam n ↔ ∃ p : EP, idx p = n := by
    intro n
    by_cases h : ∃ p : EP, idx p = n
    · simp [lam, h, h.choose.1.2.1]
    · simp [lam, h]
  have hlam_eq_choose : ∀ (n : ℕ) (p : EP), idx p = n → lam n = p.1.1 ∧ u n = (b p.1 p.2).1 := by
    intro n p hp
    have h : ∃ q : EP, idx q = n := ⟨p, hp⟩
    have hq : h.choose = p := hidx_inj (h.choose_spec.trans hp.symm)
    refine ⟨?_, ?_⟩
    · simp only [lam, h, ↓reduceDIte]; rw [hq]
    · simp only [u, h, ↓reduceDIte]
      exact congrArg (fun q : EP => (b q.1 q.2).1) hq
  have hlam_anti : Antitone lam := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · by_cases hn : ∃ q : EP, idx q = n
      · obtain ⟨q, hq⟩ := hn
        obtain ⟨p, hp⟩ := hidx_down q m (hq ▸ hlt)
        rcases hlam_eq_choose m p hp with ⟨hm_eq, _⟩
        rcases hlam_eq_choose n q hq with ⟨hn_eq, _⟩
        rw [hm_eq, hn_eq]
        by_contra hnot
        have hlt_val : p.1.1 < q.1.1 := lt_of_not_ge hnot
        have : idx q < idx p := hidx_mono q p (Or.inl hlt_val)
        omega
      · have : lam n = 0 := (hlam_zero_iff n).mpr hn
        rw [this]
        by_cases hm : ∃ p : EP, idx p = m
        · exact ((hlam_pos_iff m).mpr hm).le
        · rw [(hlam_zero_iff m).mpr hm]
  have hlam_nonneg : ∀ i : ℕ, 0 ≤ lam i := by
    intro i
    by_cases h : ∃ p : EP, idx p = i
    · exact ((hlam_pos_iff i).mpr h).le
    · rw [(hlam_zero_iff i).mpr h]
  have hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let E_ε := epFinsetGe ε hε
    refine ⟨E_ε.card, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam_nonneg n)]
    by_contra hge
    have hε_le : ε ≤ lam n := not_lt.mp hge
    have hpos : 0 < lam n := lt_of_lt_of_le hε hε_le
    obtain ⟨p, hp⟩ := (hlam_pos_iff n).mp hpos
    rcases hlam_eq_choose n p hp with ⟨hlam_p, _⟩
    have hrange_sub : Finset.range (idx p + 1) ⊆ E_ε.image idx := by
      intro m hm
      rw [Finset.mem_range, Nat.lt_succ_iff] at hm
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · exact Finset.mem_image_of_mem idx ((hep_mem hε).mpr (hlam_p ▸ hε_le))
      · obtain ⟨q, hq⟩ := hidx_down p m hmlt
        have hpq_le : p.1.1 ≤ q.1.1 := by
          by_contra hlt_q
          have : idx p < idx q := hidx_mono p q (Or.inl (lt_of_not_ge hlt_q))
          omega
        have hq_mem : q ∈ E_ε := (hep_mem hε).mpr (le_trans (hlam_p ▸ hε_le) hpq_le)
        exact hq ▸ Finset.mem_image_of_mem idx hq_mem
    have hcard_le : idx p + 1 ≤ E_ε.card := by
      calc idx p + 1 = (Finset.range (idx p + 1)).card := (Finset.card_range _).symm
        _ ≤ (E_ε.image idx).card := Finset.card_le_card hrange_sub
        _ = E_ε.card := Finset.card_image_of_injective E_ε hidx_inj
    omega
  have hncard : ∀ μ : ℝ, 0 < μ →
      {i : ℕ | lam i = μ}.ncard =
        Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ) := by
    intro μ hμ
    by_cases hμ_eig : Module.End.HasEigenvalue (T : Module.End ℝ H) μ
    · let μS : S_pos := ⟨μ, hμ, hμ_eig⟩
      have hset_eq : {i : ℕ | lam i = μ} =
          Set.range (fun j : Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ)) =>
            idx ⟨μS, j⟩) := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · intro hi
          have hi_pos : 0 < lam i := by rw [hi]; exact hμ
          obtain ⟨⟨p1, p2⟩, hp⟩ := (hlam_pos_iff i).mp hi_pos
          have hp1 : p1 = μS := Subtype.ext ((hlam_eq_choose i ⟨p1, p2⟩ hp).1.symm.trans hi)
          subst hp1
          exact ⟨p2, hp⟩
        · rintro ⟨j, rfl⟩
          exact (hlam_eq_choose _ ⟨μS, j⟩ rfl).1
      have hinj : Function.Injective (fun j :
          Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ)) => idx ⟨μS, j⟩) := by
        intro j₁ j₂ h
        have h' := hidx_inj h
        exact Fin.ext (by
          have := congrArg (fun r : EP => r.2.1) h'
          exact this)
      rw [hset_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    · have hemp : {i : ℕ | lam i = μ} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hi
        obtain ⟨p, hp⟩ := (hlam_pos_iff i).mp (hi ▸ hμ)
        have hpeq : p.1.1 = μ := (hlam_eq_choose i p hp).1.symm.trans hi
        exact hμ_eig (hpeq ▸ p.1.2.2)
      rw [hemp, Set.ncard_empty]
      rw [Module.End.hasEigenvalue_iff] at hμ_eig
      push Not at hμ_eig
      rw [hμ_eig, finrank_bot]
  have hu_ortho : ∀ i j : ℕ, 0 < lam i → 0 < lam j → i ≠ j → ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hi hj hij
    obtain ⟨⟨pi1, pi2⟩, hpi⟩ := (hlam_pos_iff i).mp hi
    obtain ⟨⟨pj1, pj2⟩, hpj⟩ := (hlam_pos_iff j).mp hj
    rcases hlam_eq_choose i ⟨pi1, pi2⟩ hpi with ⟨_, hui⟩
    rcases hlam_eq_choose j ⟨pj1, pj2⟩ hpj with ⟨_, huj⟩
    rw [hui, huj]
    by_cases hμ : pi1 = pj1
    · subst hμ
      have hne : pi2 ≠ pj2 := fun heq => hij (by rw [← hpi, ← hpj, heq])
      have ho := (b pi1).orthonormal.inner_eq_zero hne
      simpa [Submodule.coe_inner] using ho
    · have hne : pi1.1 ≠ pj1.1 := fun h => hμ (Subtype.ext h)
      have hTi : T (b pi1 pi2).1 = pi1.1 • (b pi1 pi2).1 := by
        have hv := Module.End.mem_eigenspace_iff.mp (b pi1 pi2).2
        simpa using hv
      have hTj : T (b pj1 pj2).1 = pj1.1 • (b pj1 pj2).1 := by
        have hv := Module.End.mem_eigenspace_iff.mp (b pj1 pj2).2
        simpa using hv
      exact eigenvectors_orthogonal_of_ne hTs hne hTi hTj
  have hu_eig : ∀ i : ℕ, 0 < lam i → ‖u i‖ = 1 ∧ T (u i) = lam i • u i := by
    intro i hi
    obtain ⟨p, hp⟩ := (hlam_pos_iff i).mp hi
    rcases hlam_eq_choose i p hp with ⟨hli, hui⟩
    rw [hli, hui]
    refine ⟨(b p.1).orthonormal.1 p.2, ?_⟩
    have hv := Module.End.mem_eigenspace_iff.mp (b p.1 p.2).2
    simpa using hv
  have hu_zero : ∀ i : ℕ, lam i = 0 → u i = 0 := by
    intro i hi
    have hnot := (hlam_zero_iff i).mp hi
    simp [u, hnot]
  have hu_all : ∀ i : ℕ, T (u i) = lam i • u i := by
    intro i
    rcases eq_or_lt_of_le (hlam_nonneg i) with hi0 | hipos
    · rw [hi0.symm, hu_zero i hi0.symm, map_zero, zero_smul]
    · exact (hu_eig i hipos).2
  have hu_span : ∀ μ : ℝ, 0 < μ → ∀ v ∈ Module.End.eigenspace (T : Module.End ℝ H) μ,
      v ∈ Submodule.span ℝ (Set.range (fun i : {i : ℕ // lam i = μ} => u i.1)) := by
    intro μ hμ v hv
    by_cases hμ_eig : Module.End.HasEigenvalue (T : Module.End ℝ H) μ
    · let μS : S_pos := ⟨μ, hμ, hμ_eig⟩
      have hmem_sp : (⟨v, hv⟩ : Module.End.eigenspace (T : Module.End ℝ H) μ) =
          ∑ j : Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ)),
            ⟪b μS j, ⟨v, hv⟩⟫_ℝ • b μS j :=
        ((b μS).sum_repr' ⟨v, hv⟩).symm
      have hv_eq : v = ∑ j : Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) μ)),
          ⟪b μS j, ⟨v, hv⟩⟫_ℝ • (b μS j).1 := by
        simpa using congrArg Subtype.val hmem_sp
      rw [hv_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ?_
      refine ⟨⟨idx ⟨μS, j⟩, (hlam_eq_choose _ ⟨μS, j⟩ rfl).1⟩, ?_⟩
      exact (hlam_eq_choose _ ⟨μS, j⟩ rfl).2
    · rw [Module.End.hasEigenvalue_iff] at hμ_eig
      push Not at hμ_eig
      rw [hμ_eig, Submodule.mem_bot] at hv
      rw [hv]
      exact Submodule.zero_mem _
  have hu_perp_zero : ∀ x : H, (∀ i : ℕ, ⟪x, u i⟫_ℝ = 0) → T x = 0 := by
    intro x hx
    let P : Submodule ℝ H := ⨆ μ : {μ : ℝ // 0 < μ}, Module.End.eigenspace (T : Module.End ℝ H) μ.1
    have hP_le : P ≤ (Submodule.span ℝ {x})ᗮ := by
      refine iSup_le fun μ v hv => ?_
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      have hv_sp := hu_span μ.1 μ.2 v hv
      have hxv : ⟪x, v⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun w _ => ⟪x, w⟫_ℝ = 0) ?_ (by simp)
          (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
          (fun d a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hv_sp
        rintro _ ⟨i, rfl⟩
        exact hx i.1
      rw [real_inner_smul_left, hxv, mul_zero]
    have hx_orth : x ∈ Pᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      have hvx := hP_le hv
      rw [Submodule.mem_orthogonal] at hvx
      exact hvx x (Submodule.subset_span (Set.mem_singleton x))
    have hP_inv : ∀ y ∈ Pᗮ, T y ∈ Pᗮ := by
      intro y hy
      rw [Submodule.mem_orthogonal']
      intro v hv
      rw [Submodule.mem_orthogonal'] at hy
      have hTv : T v ∈ P := by
        have hP_T : P.map (T : H →ₗ[ℝ] H) ≤ P := by
          refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun μ v hv => ?_)
          change T v ∈ P
          have hTv_eq : T v = μ.1 • v := by simpa using Module.End.mem_eigenspace_iff.mp hv
          rw [hTv_eq]
          exact P.smul_mem μ.1 (le_iSup (fun μ : {μ : ℝ // 0 < μ} =>
            Module.End.eigenspace (T : Module.End ℝ H) μ.1) μ hv)
        exact hP_T ⟨v, hv, rfl⟩
      have hsym : ⟪T y, v⟫_ℝ = ⟪y, T v⟫_ℝ := hTs y v
      rw [hsym]
      exact hy (T v) hTv
    let S : Pᗮ →L[ℝ] Pᗮ := T.restrict hP_inv
    have hS_comp : IsCompactOperator S := hTc.restrict' hP_inv
    have hS_symm : S.IsSymmetric := hTs.restrict_invariant hP_inv
    have hS_no : ∀ μ : ℝ, Module.End.HasEigenvalue (S : Module.End ℝ Pᗮ) μ → μ = 0 := by
      intro μ hμ
      by_contra hμ0
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      have hw_ne : w.1 ≠ 0 := fun h => hw.2 (Subtype.ext h)
      have hw_eig : (T : Module.End ℝ H) w.1 = μ • w.1 := by
        have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw.1)
        simpa [S] using this
      have hμ_eig : Module.End.HasEigenvalue (T : Module.End ℝ H) μ :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hw_ne⟩
      have hμ_nn : 0 ≤ μ := eigenvalue_nonneg_of_isPositive hTp hμ_eig
      have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
      have hw_in_P : w.1 ∈ P :=
        le_iSup (fun ν : {ν : ℝ // 0 < ν} => Module.End.eigenspace (T : Module.End ℝ H) ν.1)
          ⟨μ, hμ_pos⟩ (Module.End.mem_eigenspace_iff.mpr hw_eig)
      have hw_zero : w.1 = 0 := by
        have h1 : ⟪w.1, w.1⟫_ℝ = 0 := (Submodule.mem_orthogonal' P w.1).mp w.2 w.1 hw_in_P
        exact inner_self_eq_zero.mp h1
      exact hw_ne hw_zero
    have hS_zero : S = 0 := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hS_comp hS_symm).mp hS_no
    have hSx : S ⟨x, hx_orth⟩ = 0 := by rw [hS_zero]; rfl
    exact congrArg Subtype.val hSx
  exact ⟨lam, u, ⟨hlam_anti, hlam_nonneg, hlam_tendsto, hncard⟩,
    hu_ortho, hu_eig, hu_zero, hu_all, hu_span, hu_perp_zero⟩

private lemma orderedPosEigenvalues_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (_hTc : IsCompactOperator T)
    {lam₁ lam₂ : ℕ → ℝ} (h₁ : IsOrderedPosEigenvalues T lam₁)
    (h₂ : IsOrderedPosEigenvalues T lam₂) : lam₁ = lam₂ := by
  have hcount_gt : ∀ {lam : ℕ → ℝ}, IsOrderedPosEigenvalues T lam → ∀ δ : ℝ, 0 < δ →
      {i : ℕ | δ < lam i}.Finite ∧
      ∀ k : ℕ, δ < lam k ↔ k < {i : ℕ | δ < lam i}.ncard := by
    intro lam hlam δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlam.2.2.1 δ hδ
    have hsub : {i : ℕ | δ < lam i} ⊆ (Finset.range N : Set ℕ) := by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hlt := hN i (not_lt.mp hge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam.2.1 i)] at hlt
      linarith [Set.mem_ofPred_eq.mp hi]
    have hfin : {i : ℕ | δ < lam i}.Finite := (Finset.finite_toSet _).subset hsub
    refine ⟨hfin, fun k => ?_⟩
    have hset_eq : {i : ℕ | δ < lam i} = {i : ℕ | i < {j : ℕ | δ < lam j}.ncard} := by
      have hex : ∃ M : ℕ, {i : ℕ | δ < lam i} = Finset.range M := by
        by_cases hemp : {i : ℕ | δ < lam i} = ∅
        · exact ⟨0, by simp [hemp]⟩
        · have hne : ({i : ℕ | δ < lam i} : Set ℕ).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
          let M := hfin.toFinset.max' (Set.Finite.toFinset_nonempty hfin |>.mpr hne) + 1
          refine ⟨M, ?_⟩
          ext i
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
          constructor
          · intro hi
            have := Finset.le_max' hfin.toFinset i (hfin.mem_toFinset.mpr hi)
            omega
          · intro hi
            let m0 := hfin.toFinset.max' (Set.Finite.toFinset_nonempty hfin |>.mpr hne)
            have hm0 : δ < lam m0 := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
            exact lt_of_lt_of_le hm0 (hlam.1 (Nat.le_of_lt_succ hi))
      rcases hex with ⟨M, hM⟩
      have hnc : {i : ℕ | δ < lam i}.ncard = M := by rw [hM, Set.ncard_coe_finset, Finset.card_range]
      rw [hnc, hM]
      ext i
      simp
    have hk := congrArg (k ∈ ·) hset_eq
    simpa using hk
  have hnc_eq : ∀ δ : ℝ, 0 < δ → {i : ℕ | δ < lam₁ i}.ncard = {i : ℕ | δ < lam₂ i}.ncard := by
    intro δ hδ
    have hfin₁ := (hcount_gt h₁ δ hδ).1
    have hfin₂ := (hcount_gt h₂ δ hδ).1
    let vals₁ := hfin₁.toFinset.image lam₁
    let vals₂ := hfin₂.toFinset.image lam₂
    let vals := vals₁ ∪ vals₂
    have hdecomp : ∀ {lam : ℕ → ℝ} (hlam : IsOrderedPosEigenvalues T lam)
        (hfin : {i : ℕ | δ < lam i}.Finite),
        hfin.toFinset.image lam ⊆ vals →
        {i : ℕ | δ < lam i}.ncard = ∑ ν ∈ vals.filter (δ < ·),
          Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) ν) := by
      intro lam hlam hfin himg_sub
      have hbi : hfin.toFinset = (vals.filter (δ < ·)).biUnion (fun ν => hfin.toFinset.filter (lam · = ν)) := by
        ext i
        simp only [hfin.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter, Set.mem_ofPred_eq]
        constructor
        · intro hi
          exact ⟨lam i, ⟨himg_sub (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hi)), hi⟩, hi, rfl⟩
        · rintro ⟨_, _, hi, _⟩; exact hi
      have hdisj : Set.PairwiseDisjoint (vals.filter (δ < ·) : Finset ℝ)
          (fun ν => hfin.toFinset.filter (lam · = ν)) := by
        intro ν₁ _ ν₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
        rintro i ⟨_, rfl⟩ ⟨_, h2⟩
        exact hne h2
      rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset, hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hν_gt : δ < ν := (Finset.mem_filter.mp hν).2
      have hν_pos : 0 < ν := lt_trans hδ hν_gt
      have hset_eq : (hfin.toFinset.filter (lam · = ν) : Set ℕ) = {i : ℕ | lam i = ν} := by
        ext i
        simp only [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hν_gt, h⟩⟩
      rw [← Set.ncard_coe_finset, hset_eq]
      exact hlam.2.2.2 ν hν_pos
    rw [hdecomp h₁ hfin₁ Finset.subset_union_left, hdecomp h₂ hfin₂ Finset.subset_union_right]
  ext k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let δ := (lam₁ k + lam₂ k) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [h₁.2.1 k, h₂.2.1 k, hlt]
    have h1not : ¬ (δ < lam₁ k) := by dsimp [δ]; linarith
    have h2yes : δ < lam₂ k := by dsimp [δ]; linarith
    have hc1 := (hcount_gt h₁ δ hδ).2 k
    have hc2 := (hcount_gt h₂ δ hδ).2 k
    rw [hnc_eq δ hδ] at hc1
    exact h1not (hc1.mpr (hc2.mp h2yes))
  · let δ := (lam₁ k + lam₂ k) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [h₁.2.1 k, h₂.2.1 k, hgt]
    have h2not : ¬ (δ < lam₂ k) := by dsimp [δ]; linarith
    have h1yes : δ < lam₁ k := by dsimp [δ]; linarith
    have hc1 := (hcount_gt h₁ δ hδ).2 k
    have hc2 := (hcount_gt h₂ δ hδ).2 k
    rw [← hnc_eq δ hδ] at hc2
    exact h2not (hc2.mpr (hc1.mp h1yes))

/-! ### Part 2: Ky Fan variational principle and eigenvalue-sum subadditivity -/

private lemma kyFan_residual_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    (lam : ℕ → ℝ) (u : ℕ → H)
    (hlam : IsOrderedPosEigenvalues T lam)
    (hu_all : ∀ i : ℕ, T (u i) = lam i • u i)
    (hu_span : ∀ μ : ℝ, 0 < μ → ∀ v ∈ Module.End.eigenspace (T : Module.End ℝ H) μ,
      v ∈ Submodule.span ℝ (Set.range (fun i : {i : ℕ // lam i = μ} => u i.1)))
    (N : ℕ) {y : H} (hy : ∀ i < N, ⟪y, u i⟫_ℝ = 0) :
    ⟪T y, y⟫_ℝ ≤ lam N * ‖y‖ ^ 2 := by
  let U : Submodule ℝ H := Submodule.span ℝ (u '' Finset.range N)
  have hU_inv : ∀ z ∈ Uᗮ, T z ∈ Uᗮ := by
    intro z hz
    rw [Submodule.mem_orthogonal']
    intro v hv
    rw [Submodule.mem_orthogonal'] at hz
    have hTv_mem : T v ∈ U := by
      have hmap : U.map (T : H →ₗ[ℝ] H) ≤ U := by
        refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, hi, rfl⟩
        change T (u i) ∈ U
        rw [hu_all i]
        exact U.smul_mem (lam i) (Submodule.subset_span ⟨i, hi, rfl⟩)
      exact hmap ⟨v, hv, rfl⟩
    have hsym : ⟪T z, v⟫_ℝ = ⟪z, T v⟫_ℝ := hTp.isSymmetric z v
    rw [hsym]
    exact hz (T v) hTv_mem
  have hy_mem : y ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    refine Submodule.span_induction (p := fun w _ => ⟪y, w⟫_ℝ = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hv
    rintro _ ⟨i, hi, rfl⟩
    exact hy i (Finset.mem_range.mp hi)
  let S : Uᗮ →L[ℝ] Uᗮ := T.restrict hU_inv
  have hS_comp : IsCompactOperator S := hTc.restrict' hU_inv
  have hS_symm : S.IsSymmetric := hTp.isSymmetric.restrict_invariant hU_inv
  have hS_pos : S.IsPositive :=
    (ContinuousLinearMap.isPositive_iff' S).mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hS_symm,
        fun z => by simpa [S] using hTp.inner_nonneg_left z.1⟩
  have hspec_bound : ∀ μ ∈ spectrum ℝ S, ‖μ‖ ≤ lam N := by
    intro μ hμ_spec
    by_cases hμ0 : μ = 0
    · rw [hμ0, norm_zero]; exact hlam.2.1 N
    · have hμ_eig : Module.End.HasEigenvalue (S : Module.End ℝ Uᗮ) μ :=
        (hS_comp.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ_spec
      have hμ_nn : 0 ≤ μ := eigenvalue_nonneg_of_isPositive hS_pos hμ_eig
      rw [Real.norm_eq_abs, abs_of_nonneg hμ_nn]
      by_contra hgt
      have hlt : lam N < μ := not_le.mp hgt
      have hμ_pos : 0 < μ := lt_of_le_of_lt (hlam.2.1 N) hlt
      obtain ⟨z, hz⟩ := hμ_eig.exists_hasEigenvector
      have hz_ne : z.1 ≠ 0 := fun h => hz.2 (Subtype.ext h)
      have hz_eig : (T : Module.End ℝ H) z.1 = μ • z.1 := by
        have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hz.1)
        simpa [S] using this
      have hz_in_sp := hu_span μ hμ_pos z.1 (Module.End.mem_eigenspace_iff.mpr hz_eig)
      have hsp_le : Submodule.span ℝ (Set.range (fun i : {i : ℕ // lam i = μ} => u i.1)) ≤ U := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨i, hi_eq⟩, rfl⟩
        have hiN : i < N := by
          by_contra hge
          have := hlam.1 (not_lt.mp hge)
          linarith
        exact Submodule.subset_span ⟨i, Finset.mem_range.mpr hiN, rfl⟩
      have hz_in_U : z.1 ∈ U := hsp_le hz_in_sp
      have hz_zero : z.1 = 0 := by
        have h1 : ⟪z.1, z.1⟫_ℝ = 0 := (Submodule.mem_orthogonal' U z.1).mp z.2 z.1 hz_in_U
        exact inner_self_eq_zero.mp h1
      exact hz_ne hz_zero
  have hS_norm : ‖S‖ ≤ lam N := by
    have hr := S.spectralRadius_eq_nnnorm hS_symm.isSelfAdjoint
    have hle : spectralRadius ℝ S ≤ ENNReal.ofReal (lam N) := by
      rw [spectralRadius]
      refine iSup₂_le fun μ hμ => ?_
      have hmu_eq : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := ENNReal.ofReal_coe_nnreal.symm
      rw [hmu_eq]
      exact ENNReal.ofReal_le_ofReal (hspec_bound μ hμ)
    rw [hr] at hle
    have hnn_eq : (‖S‖₊ : ENNReal) = ENNReal.ofReal ‖S‖ := ENNReal.ofReal_coe_nnreal.symm
    exact (ENNReal.ofReal_le_ofReal_iff (hlam.2.1 N)).mp (hnn_eq ▸ hle)
  have hcs : ⟪T y, y⟫_ℝ ≤ ‖S ⟨y, hy_mem⟩‖ * ‖(⟨y, hy_mem⟩ : Uᗮ)‖ := by
    have h1 : ⟪T y, y⟫_ℝ = ⟪S ⟨y, hy_mem⟩, (⟨y, hy_mem⟩ : Uᗮ)⟫_ℝ := rfl
    rw [h1]
    exact real_inner_le_norm _ _
  calc ⟪T y, y⟫_ℝ
      ≤ ‖S ⟨y, hy_mem⟩‖ * ‖(⟨y, hy_mem⟩ : Uᗮ)‖ := hcs
    _ ≤ (‖S‖ * ‖y‖) * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
        exact S.le_opNorm ⟨y, hy_mem⟩
    _ = ‖S‖ * ‖y‖ ^ 2 := by ring
    _ ≤ lam N * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hS_norm (sq_nonneg _)

private lemma kyFan_upper_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    (lam : ℕ → ℝ) (u : ℕ → H)
    (hlam : IsOrderedPosEigenvalues T lam)
    (hu_ortho : ∀ i j : ℕ, 0 < lam i → 0 < lam j → i ≠ j → ⟪u i, u j⟫_ℝ = 0)
    (hu_eig : ∀ i : ℕ, 0 < lam i → ‖u i‖ = 1 ∧ T (u i) = lam i • u i)
    (hu_zero : ∀ i : ℕ, lam i = 0 → u i = 0)
    (hu_all : ∀ i : ℕ, T (u i) = lam i • u i)
    (hu_span : ∀ μ : ℝ, 0 < μ → ∀ v ∈ Module.End.eigenspace (T : Module.End ℝ H) μ,
      v ∈ Submodule.span ℝ (Set.range (fun i : {i : ℕ // lam i = μ} => u i.1)))
    (k : ℕ) (e : Fin k → H) (he : Orthonormal ℝ e) :
    ∑ j : Fin k, ⟪T (e j), e j⟫_ℝ ≤ ∑ i ∈ Finset.range k, lam i := by
  have hu_le1 : ∀ i : ℕ, ‖u i‖ ≤ 1 := by
    intro i
    rcases eq_or_lt_of_le (hlam.2.1 i) with hi0 | hipos
    · rw [hu_zero i hi0.symm, norm_zero]; norm_num
    · rw [(hu_eig i hipos).1]
  have hu_ortho_all : ∀ i j : ℕ, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hij
    rcases eq_or_lt_of_le (hlam.2.1 i) with hi0 | hipos
    · rw [hu_zero i hi0.symm, inner_zero_left]
    · rcases eq_or_lt_of_le (hlam.2.1 j) with hj0 | hjpos
      · rw [hu_zero j hj0.symm, inner_zero_right]
      · exact hu_ortho i j hipos hjpos hij
  have heach : ∀ j : Fin k,
      ⟪T (e j), e j⟫_ℝ ≤
        (∑ i ∈ Finset.range k, lam i * ⟪e j, u i⟫_ℝ ^ 2) +
          lam k * (1 - ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ ^ 2) := by
    intro j
    let P_e : H := ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ • u i
    let y : H := e j - P_e
    have hy_orth : ∀ i ∈ Finset.range k, ⟪y, u i⟫_ℝ = 0 := by
      intro i hi
      dsimp [y, P_e]
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left]
        rcases eq_or_lt_of_le (hlam.2.1 i) with hi0 | hipos
        · rw [hu_zero i hi0.symm]; simp
        · have hnorm1 : ⟪u i, u i⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, (hu_eig i hipos).1, one_pow]
          rw [hnorm1, mul_one, sub_self]
      · intro i' _ hi'
        rw [real_inner_smul_left, hu_ortho_all i' i hi', mul_zero]
      · intro hnot
        exact absurd hi hnot
    have hnorm_y : ‖y‖ ^ 2 = 1 - ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ ^ 2 := by
      have h1 : ⟪e j, e j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he.1 j, one_pow]
      have h2 : ⟪P_e, y⟫_ℝ = 0 := by
        dsimp [P_e]
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [real_inner_smul_left, real_inner_comm y (u i), hy_orth i hi, mul_zero]
      have h3 : ‖e j‖ ^ 2 = ‖P_e‖ ^ 2 + ‖y‖ ^ 2 := by
        have heq : e j = P_e + y := by dsimp [y]; abel
        rw [heq, norm_add_sq_real, h2]
        ring
      have hPe_sq : ‖P_e‖ ^ 2 = ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [P_e]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_right]
          rcases eq_or_lt_of_le (hlam.2.1 i) with hi0 | hipos
          · rw [hu_zero i hi0.symm]; simp
          · have hnorm1 : ⟪u i, u i⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, (hu_eig i hipos).1, one_pow]
            rw [hnorm1, mul_one, sq]
        · intro i' _ hi'
          rw [real_inner_smul_right, hu_ortho_all i i' hi'.symm, mul_zero]
        · intro hnot
          exact absurd hi hnot
      rw [he.1 j, one_pow, hPe_sq] at h3
      linarith
    have hT_split : ⟪T (e j), e j⟫_ℝ =
        (∑ i ∈ Finset.range k, lam i * ⟪e j, u i⟫_ℝ ^ 2) + ⟪T y, y⟫_ℝ := by
      have heq : e j = P_e + y := by dsimp [y]; abel
      have hTPe_y : ⟪T P_e, y⟫_ℝ = 0 := by
        dsimp [P_e]
        rw [map_sum, sum_inner]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul, hu_all i, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm y (u i), hy_orth i hi]
        simp
      have hy_TPe : ⟪T y, P_e⟫_ℝ = 0 := by
        have hsym : ⟪T y, P_e⟫_ℝ = ⟪y, T P_e⟫_ℝ := hTp.isSymmetric y P_e
        rw [hsym, real_inner_comm, hTPe_y]
      have hTPe_Pe : ⟪T P_e, P_e⟫_ℝ = ∑ i ∈ Finset.range k, lam i * ⟪e j, u i⟫_ℝ ^ 2 := by
        dsimp [P_e]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_smul, hu_all i, real_inner_smul_left, real_inner_smul_left, inner_sum,
          Finset.sum_eq_single i]
        · rw [real_inner_smul_right]
          rcases eq_or_lt_of_le (hlam.2.1 i) with hi0 | hipos
          · rw [hu_zero i hi0.symm]; simp
          · have hnorm1 : ⟪u i, u i⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, (hu_eig i hipos).1, one_pow]
            rw [hnorm1, mul_one]
            ring
        · intro i' _ hi'
          rw [real_inner_smul_right, hu_ortho_all i i' hi'.symm, mul_zero]
        · intro hnot
          exact absurd hi hnot
      conv_lhs => rw [heq, map_add, inner_add_left, inner_add_right, inner_add_right,
        hTPe_y, hy_TPe, hTPe_Pe]
      ring
    rw [hT_split, ← hnorm_y]
    exact add_le_add le_rfl
      (kyFan_residual_bound T hTc hTp lam u hlam hu_all hu_span k
        (fun i hi => hy_orth i (Finset.mem_range.mpr hi)))
  let p : ℕ → ℝ := fun i => ∑ j : Fin k, ⟪e j, u i⟫_ℝ ^ 2
  have hp_le1 : ∀ i : ℕ, p i ≤ 1 := by
    intro i
    dsimp [p]
    calc ∑ j : Fin k, ⟪e j, u i⟫_ℝ ^ 2
        = ∑ j : Fin k, ‖⟪e j, u i⟫_ℝ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ‖u i‖ ^ 2 := he.sum_inner_products_le (u i)
      _ ≤ 1 ^ 2 := by gcongr; exact hu_le1 i
      _ = 1 := one_pow 2
  calc ∑ j : Fin k, ⟪T (e j), e j⟫_ℝ
      ≤ ∑ j : Fin k, ((∑ i ∈ Finset.range k, lam i * ⟪e j, u i⟫_ℝ ^ 2) +
          lam k * (1 - ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ ^ 2)) :=
        Finset.sum_le_sum fun j _ => heach j
    _ = ∑ i ∈ Finset.range k, (lam i * p i + lam k * (1 - p i)) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ j : Fin k, ∑ i ∈ Finset.range k, lam i * ⟪e j, u i⟫_ℝ ^ 2) =
            ∑ i ∈ Finset.range k, lam i * p i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
        have h2 : (∑ j : Fin k, lam k * (1 - ∑ i ∈ Finset.range k, ⟪e j, u i⟫_ℝ ^ 2)) =
            ∑ i ∈ Finset.range k, lam k * (1 - p i) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_comm]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
        rw [h1, h2, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ Finset.range k, lam i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : lam k ≤ lam i := hlam.1 (Finset.mem_range.mp hi).le
        have h1p : 0 ≤ 1 - p i := sub_nonneg.mpr (hp_le1 i)
        nlinarith

private lemma kyFan_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTp : T.IsPositive)
    (lam : ℕ → ℝ) (u : ℕ → H)
    (hlam : IsOrderedPosEigenvalues T lam)
    (hu_ortho : ∀ i j : ℕ, 0 < lam i → 0 < lam j → i ≠ j → ⟪u i, u j⟫_ℝ = 0)
    (hu_eig : ∀ i : ℕ, 0 < lam i → ‖u i‖ = 1 ∧ T (u i) = lam i • u i)
    (k : ℕ) (e₀ : Fin k → H) (he₀ : Orthonormal ℝ e₀) :
    ∃ e : Fin k → H, Orthonormal ℝ e ∧ ∑ i ∈ Finset.range k, lam i ≤ ∑ j : Fin k, ⟪T (e j), e j⟫_ℝ := by
  let S_pos := (Finset.range k).filter (fun i => 0 < lam i)
  let m := S_pos.card
  have hm_eq : S_pos = Finset.range m := by
    by_cases hfull : ∀ i ∈ Finset.range k, 0 < lam i
    · have hS : S_pos = Finset.range k := Finset.filter_true_of_mem hfull
      have hm : m = k := by dsimp [m]; rw [hS, Finset.card_range]
      rw [hS, hm]
    · push Not at hfull
      obtain ⟨i₀, hi₀, hi₀_le⟩ := hfull
      have hm_le : m ≤ k := Finset.card_filter_le _ _ |>.trans_eq (Finset.card_range k)
      ext i
      simp only [S_pos, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hi
        by_contra hge
        have : m ≤ i := not_lt.mp hge
        -- Actually since `Antitone lam`, `S_pos` is downward closed in `Finset.range k`:
        have hdown : ∀ a b : ℕ, b ∈ S_pos → a ≤ b → a ∈ S_pos := by
          intro a b hb hab
          simp only [S_pos, Finset.mem_filter, Finset.mem_range] at hb ⊢
          exact ⟨lt_of_le_of_lt hab hb.1, lt_of_lt_of_le hb.2 (hlam.1 hab)⟩
        have hrange_sub : Finset.range (i + 1) ⊆ S_pos := fun a ha =>
          hdown a i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2⟩)
            (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
        have := Finset.card_le_card hrange_sub
        rw [Finset.card_range] at this
        omega
      · intro hi
        by_contra hnot
        have hsub : S_pos ⊆ Finset.range i := by
          intro a ha
          rw [Finset.mem_range]
          by_contra hge
          have hia : i ≤ a := not_lt.mp hge
          have ha_mem := Finset.mem_filter.mp ha
          exact hnot ⟨lt_of_le_of_lt hia (Finset.mem_range.mp ha_mem.1),
            lt_of_lt_of_le ha_mem.2 (hlam.1 hia)⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        omega
  have hm_le : m ≤ k := by dsimp [m]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  have hm_pos : ∀ i < m, 0 < lam i := by
    intro i hi
    have : i ∈ S_pos := hm_eq ▸ Finset.mem_range.mpr hi
    exact (Finset.mem_filter.mp this).2
  have hm_zero : ∀ i, m ≤ i → i < k → lam i = 0 := by
    intro i him hik
    by_contra hne
    have hpos : 0 < lam i := lt_of_le_of_ne (hlam.2.1 i) (Ne.symm hne)
    have : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hpos⟩
    rw [hm_eq, Finset.mem_range] at this
    omega
  let u_fin : Fin m → H := fun i => u i.1
  have hu_fin_ortho : Orthonormal ℝ u_fin := by
    refine ⟨fun i => (hu_eig i.1 (hm_pos i.1 i.2)).1, fun i j hij => ?_⟩
    exact hu_ortho i.1 j.1 (hm_pos i.1 i.2) (hm_pos j.1 j.2) (fun h => hij (Fin.ext h))
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range u_fin)
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range e₀)
  let W : Submodule ℝ H := U ⊔ V
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u_fin)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range e₀)
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_sup U V
  have hU_rank : Module.finrank ℝ U = m := by
    rw [finrank_span_eq_card hu_fin_ortho.linearIndependent, Fintype.card_fin]
  have hV_rank : Module.finrank ℝ V = k := by
    rw [finrank_span_eq_card he₀.linearIndependent, Fintype.card_fin]
  have hk_le_W : k ≤ Module.finrank ℝ W := by
    rw [← hV_rank]
    exact Submodule.finrank_mono le_sup_right
  let U' : Submodule ℝ W := U.comap W.subtype
  have hU'_rank : Module.finrank ℝ U' = m := by
    let eU : U' ≃ₗ[ℝ] U :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← hU_rank]
    exact eU.finrank_eq
  have hU'_orth_rank : m + Module.finrank ℝ (U'ᗮ : Submodule ℝ W) = Module.finrank ℝ W := by
    rw [← hU'_rank]
    exact Submodule.finrank_add_finrank_orthogonal U'
  have hle_orth : k - m ≤ Module.finrank ℝ (U'ᗮ : Submodule ℝ W) := by omega
  let b_orth := stdOrthonormalBasis ℝ (U'ᗮ : Submodule ℝ W)
  let w : Fin k → H := fun j =>
    if hj : j.1 < m then u j.1
    else (b_orth (Fin.castLE hle_orth ⟨j.1 - m, by omega⟩)).1.1
  have hw_ortho : Orthonormal ℝ w := by
    constructor
    · intro j
      by_cases hj : j.1 < m
      · simp only [w, hj, ↓reduceDIte]
        exact (hu_eig j.1 (hm_pos j.1 hj)).1
      · simp only [w, hj, ↓reduceDIte]
        exact b_orth.orthonormal.1 _
    · intro i j hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [w, hi, hj, ↓reduceDIte]
        exact hu_ortho i.1 j.1 (hm_pos i.1 hi) (hm_pos j.1 hj) (fun h => hij (Fin.ext h))
      · simp only [w, hi, hj, ↓reduceDIte]
        let z := b_orth (Fin.castLE hle_orth ⟨j.1 - m, by omega⟩)
        have hzu : z.1 ∈ U'ᗮ := z.2
        have hui : (⟨u i.1, Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)⟩ : W) ∈ U' :=
          Submodule.mem_comap.mpr (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
        have horth := (Submodule.mem_orthogonal' U' z.1).mp hzu _ hui
        change ⟪u i.1, z.1.1⟫_ℝ = 0
        rw [real_inner_comm]
        exact horth
      · simp only [w, hi, hj, ↓reduceDIte]
        let z := b_orth (Fin.castLE hle_orth ⟨i.1 - m, by omega⟩)
        have hzu : z.1 ∈ U'ᗮ := z.2
        have huj : (⟨u j.1, Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)⟩ : W) ∈ U' :=
          Submodule.mem_comap.mpr (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
        have horth := (Submodule.mem_orthogonal' U' z.1).mp hzu _ huj
        change ⟪z.1.1, u j.1⟫_ℝ = 0
        exact horth
      · simp only [w, hi, hj, ↓reduceDIte]
        have hne : (Fin.castLE hle_orth ⟨i.1 - m, by omega⟩ :
            Fin (Module.finrank ℝ (U'ᗮ : Submodule ℝ W))) ≠
            Fin.castLE hle_orth ⟨j.1 - m, by omega⟩ := by
          intro heq
          apply hij
          have hval : i.1 - m = j.1 - m := congrArg Fin.val heq
          ext
          omega
        exact b_orth.orthonormal.inner_eq_zero hne
  refine ⟨w, hw_ortho, ?_⟩
  calc ∑ i ∈ Finset.range k, lam i
      = ∑ i ∈ Finset.range m, lam i + ∑ i ∈ Finset.Ico m k, lam i := by
        rw [← Finset.sum_range_add_sum_Ico lam hm_le]
    _ = ∑ i ∈ Finset.range m, lam i := by
        have h0 : ∑ i ∈ Finset.Ico m k, lam i = 0 :=
          Finset.sum_eq_zero fun i hi => hm_zero i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
        rw [h0, add_zero]
    _ = ∑ j : Fin k, (if hj : j.1 < m then ⟪T (w j), w j⟫_ℝ else 0) := by
        have hsum_dite : (∑ j : Fin k, if hj : j.1 < m then ⟪T (w j), w j⟫_ℝ else 0) =
            ∑ j : Fin k, if j.1 < m then lam j.1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp only [w, hj, ↓reduceDIte, (hu_eig j.1 (hm_pos j.1 hj)).2,
              real_inner_smul_left, real_inner_self_eq_norm_sq,
              (hu_eig j.1 (hm_pos j.1 hj)).1, one_pow, mul_one]
          · rfl
        rw [hsum_dite, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hm_le⟩)
          ?_ ?_ ?_ ?_
        · intro i hi
          simp [Finset.mem_range.mp hi]
        · intro i₁ _ i₂ _ h
          exact Fin.mk.inj h
        · intro j hj
          exact ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · intro i _
          rfl
    _ ≤ ∑ j : Fin k, ⟪T (w j), w j⟫_ℝ := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hj
        · exact le_rfl
        · exact hTp.inner_nonneg_left (w j)

private lemma exists_orthonormal_fin_of_infiniteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∀ k : ℕ, ∃ e : Fin k → H, Orthonormal ℝ e := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    let U : Submodule ℝ H := Submodule.span ℝ (Set.range e)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have hU_ne : U ≠ ⊤ := fun htop => by
      have heq : U ≃ₗ[ℝ] H := (LinearEquiv.ofEq U ⊤ htop).trans Submodule.topEquiv
      exact hinf heq.finiteDimensional
    have hU_perp_ne : Uᗮ ≠ ⊥ := by
      intro hbot
      have : CompleteSpace U := FiniteDimensional.complete ℝ U
      exact hU_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    rw [Submodule.ne_bot_iff] at hU_perp_ne
    obtain ⟨v, hv_mem, hv_ne⟩ := hU_perp_ne
    let v₀ := ‖v‖⁻¹ • v
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hv₀_orth : ∀ i : Fin k, ⟪e i, v₀⟫_ℝ = 0 := by
      intro i
      rw [real_inner_smul_right]
      have h1 : ⟪e i, v⟫_ℝ = 0 := by
        have := (Submodule.mem_orthogonal' U v).mp hv_mem (e i) (Submodule.subset_span ⟨i, rfl⟩)
        rwa [real_inner_comm]
      rw [h1, mul_zero]
    let e' : Fin (k + 1) → H := Fin.snoc e v₀
    refine ⟨e', ?_⟩
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => simp [e', hv₀_norm]
      | cast i' => simp [e', he.1 i']
    · intro i j hij
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
          rw [real_inner_comm]
          exact hv₀_orth j'
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [e', Fin.snoc_castSucc, Fin.snoc_last]
          exact hv₀_orth i'
        | cast j' =>
          simp only [e', Fin.snoc_castSucc]
          exact he.inner_eq_zero (fun h => hij (by subst h; rfl))

private lemma kyFanTopEigSum_eq_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (_hTp : T.IsPositive)
    {lam : ℕ → ℝ} (hlam : IsOrderedPosEigenvalues T lam) (k : ℕ) :
    kyFanTopEigSum T k = ∑ i ∈ Finset.range k, lam i := by
  have hex : ∃ l : ℕ → ℝ, IsOrderedPosEigenvalues T l := ⟨lam, hlam⟩
  simp only [kyFanTopEigSum, hex, ↓reduceDIte]
  have heq : hex.choose = lam := orderedPosEigenvalues_unique hTc hex.choose_spec hlam
  rw [heq]

private lemma kyFan_variational_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (hTp : T.IsPositive) (k : ℕ)
    (hex : ∃ e : Fin k → H, Orthonormal ℝ e) :
    kyFanTopEigSum T k =
      ⨆ e : {e : Fin k → H // Orthonormal ℝ e}, ∑ i : Fin k, ⟪T (e.1 i), e.1 i⟫_ℝ := by
  obtain ⟨lam, u, hlam, hu_ortho, hu_eig, hu_zero, hu_all, hu_span, _⟩ :=
    exists_orderedPosEigenvalues_and_eigenvectors T hTc hTp
  rw [kyFanTopEigSum_eq_sum T hTc hTp hlam k]
  obtain ⟨e₀, he₀⟩ := hex
  have : Nonempty {e : Fin k → H // Orthonormal ℝ e} := ⟨⟨e₀, he₀⟩⟩
  have hle : (⨆ e : {e : Fin k → H // Orthonormal ℝ e}, ∑ i : Fin k, ⟪T (e.1 i), e.1 i⟫_ℝ) ≤
      ∑ i ∈ Finset.range k, lam i := by
    refine ciSup_le fun e => ?_
    exact kyFan_upper_bound T hTc hTp lam u hlam hu_ortho hu_eig hu_zero hu_all hu_span k e.1 e.2
  have hbdd : BddAbove (Set.range fun e : {e : Fin k → H // Orthonormal ℝ e} =>
      ∑ i : Fin k, ⟪T (e.1 i), e.1 i⟫_ℝ) := ⟨∑ i ∈ Finset.range k, lam i, by
    rintro _ ⟨e, rfl⟩
    exact kyFan_upper_bound T hTc hTp lam u hlam hu_ortho hu_eig hu_zero hu_all hu_span k e.1 e.2⟩
  obtain ⟨w, hw, hge_w⟩ := kyFan_lower_bound T hTp lam u hlam hu_ortho hu_eig k e₀ he₀
  have hge : ∑ i ∈ Finset.range k, lam i ≤
      ⨆ e : {e : Fin k → H // Orthonormal ℝ e}, ∑ i : Fin k, ⟪T (e.1 i), e.1 i⟫_ℝ :=
    hge_w.trans (le_ciSup hbdd ⟨w, hw⟩)
  exact le_antisymm hge hle

private lemma kyFan_add_le_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A B : H →L[ℝ] H)
    (hAc : IsCompactOperator A) (hAp : A.IsPositive)
    (hBc : IsCompactOperator B) (hBp : B.IsPositive) (k : ℕ) :
    kyFanTopEigSum (A + B) k ≤ kyFanTopEigSum A k + kyFanTopEigSum B k := by
  have hABc : IsCompactOperator (A + B) := hAc.add hBc
  have hABp : (A + B).IsPositive := hAp.add hBp
  by_cases hex : ∃ e : Fin k → H, Orthonormal ℝ e
  · rw [kyFan_variational_aux (A + B) hABc hABp k hex,
      kyFan_variational_aux A hAc hAp k hex,
      kyFan_variational_aux B hBc hBp k hex]
    obtain ⟨e₀, he₀⟩ := hex
    have : Nonempty {e : Fin k → H // Orthonormal ℝ e} := ⟨⟨e₀, he₀⟩⟩
    obtain ⟨lamA, uA, hlamA, huA_o, huA_e, huA_z, huA_a, huA_s, _⟩ :=
      exists_orderedPosEigenvalues_and_eigenvectors A hAc hAp
    obtain ⟨lamB, uB, hlamB, huB_o, huB_e, huB_z, huB_a, huB_s, _⟩ :=
      exists_orderedPosEigenvalues_and_eigenvectors B hBc hBp
    have hbddA : BddAbove (Set.range fun e : {e : Fin k → H // Orthonormal ℝ e} =>
        ∑ i : Fin k, ⟪A (e.1 i), e.1 i⟫_ℝ) := ⟨∑ i ∈ Finset.range k, lamA i, by
      rintro _ ⟨e, rfl⟩
      exact kyFan_upper_bound A hAc hAp lamA uA hlamA huA_o huA_e huA_z huA_a huA_s k e.1 e.2⟩
    have hbddB : BddAbove (Set.range fun e : {e : Fin k → H // Orthonormal ℝ e} =>
        ∑ i : Fin k, ⟪B (e.1 i), e.1 i⟫_ℝ) := ⟨∑ i ∈ Finset.range k, lamB i, by
      rintro _ ⟨e, rfl⟩
      exact kyFan_upper_bound B hBc hBp lamB uB hlamB huB_o huB_e huB_z huB_a huB_s k e.1 e.2⟩
    refine ciSup_le fun e => ?_
    have hsum_eq : ∑ i : Fin k, ⟪(A + B) (e.1 i), e.1 i⟫_ℝ =
        (∑ i : Fin k, ⟪A (e.1 i), e.1 i⟫_ℝ) + (∑ i : Fin k, ⟪B (e.1 i), e.1 i⟫_ℝ) := by
      simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
    rw [hsum_eq]
    exact add_le_add (le_ciSup hbddA e) (le_ciSup hbddB e)
  · have hfin : FiniteDimensional ℝ H := by
      by_contra hinf
      exact hex (exists_orthonormal_fin_of_infiniteDimensional hinf k)
    let d := Module.finrank ℝ H
    have hdk : d ≤ k := by
      by_contra hlt
      have hkd : k ≤ d := le_of_not_ge hlt
      let bH := stdOrthonormalBasis ℝ H
      let e : Fin k → H := fun i => bH (Fin.castLE hkd i)
      have he : Orthonormal ℝ e := bH.orthonormal.comp (Fin.castLE hkd) (Fin.castLE_injective hkd)
      exact hex ⟨e, he⟩
    have htrunc : ∀ T : H →L[ℝ] H, IsCompactOperator T → T.IsPositive →
        kyFanTopEigSum T k = kyFanTopEigSum T d := by
      intro T hTc hTp
      obtain ⟨lam, u, hlam, hu_o, hu_e, _, _, _, _⟩ :=
        exists_orderedPosEigenvalues_and_eigenvectors T hTc hTp
      rw [kyFanTopEigSum_eq_sum T hTc hTp hlam k, kyFanTopEigSum_eq_sum T hTc hTp hlam d]
      rw [← Finset.sum_range_add_sum_Ico lam hdk]
      have h0 : ∑ i ∈ Finset.Ico d k, lam i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hdi : d ≤ i := (Finset.mem_Ico.mp hi).1
        by_contra hne
        have hpos : 0 < lam i := lt_of_le_of_ne (hlam.2.1 i) (Ne.symm hne)
        let u_fin : Fin (d + 1) → H := fun j => u j.1
        have hu_pos_j : ∀ j : Fin (d + 1), 0 < lam j.1 := fun j =>
          lt_of_lt_of_le hpos (hlam.1 (by omega))
        have hu_orth_j : Orthonormal ℝ u_fin :=
          ⟨fun j => (hu_e j.1 (hu_pos_j j)).1,
            fun j₁ j₂ h => hu_o j₁.1 j₂.1 (hu_pos_j j₁) (hu_pos_j j₂) (fun h' => h (Fin.ext h'))⟩
        have hcard := hu_orth_j.linearIndependent.fintype_card_le_finrank
        rw [Fintype.card_fin] at hcard
        omega
      rw [h0, add_zero]
    rw [htrunc (A + B) hABc hABp, htrunc A hAc hAp, htrunc B hBc hBp]
    let bH := stdOrthonormalBasis ℝ H
    have hexd : ∃ e : Fin d → H, Orthonormal ℝ e := ⟨bH, bH.orthonormal⟩
    rw [kyFan_variational_aux (A + B) hABc hABp d hexd,
      kyFan_variational_aux A hAc hAp d hexd,
      kyFan_variational_aux B hBc hBp d hexd]
    have : Nonempty {e : Fin d → H // Orthonormal ℝ e} := ⟨⟨bH, bH.orthonormal⟩⟩
    obtain ⟨lamA, uA, hlamA, huA_o, huA_e, huA_z, huA_a, huA_s, _⟩ :=
      exists_orderedPosEigenvalues_and_eigenvectors A hAc hAp
    obtain ⟨lamB, uB, hlamB, huB_o, huB_e, huB_z, huB_a, huB_s, _⟩ :=
      exists_orderedPosEigenvalues_and_eigenvectors B hBc hBp
    have hbddA : BddAbove (Set.range fun e : {e : Fin d → H // Orthonormal ℝ e} =>
        ∑ i : Fin d, ⟪A (e.1 i), e.1 i⟫_ℝ) := ⟨∑ i ∈ Finset.range d, lamA i, by
      rintro _ ⟨e, rfl⟩
      exact kyFan_upper_bound A hAc hAp lamA uA hlamA huA_o huA_e huA_z huA_a huA_s d e.1 e.2⟩
    have hbddB : BddAbove (Set.range fun e : {e : Fin d → H // Orthonormal ℝ e} =>
        ∑ i : Fin d, ⟪B (e.1 i), e.1 i⟫_ℝ) := ⟨∑ i ∈ Finset.range d, lamB i, by
      rintro _ ⟨e, rfl⟩
      exact kyFan_upper_bound B hBc hBp lamB uB hlamB huB_o huB_e huB_z huB_a huB_s d e.1 e.2⟩
    refine ciSup_le fun e => ?_
    have hsum_eq : ∑ i : Fin d, ⟪(A + B) (e.1 i), e.1 i⟫_ℝ =
        (∑ i : Fin d, ⟪A (e.1 i), e.1 i⟫_ℝ) + (∑ i : Fin d, ⟪B (e.1 i), e.1 i⟫_ℝ) := by
      simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
    rw [hsum_eq]
    exact add_le_add (le_ciSup hbddA e) (le_ciSup hbddB e)

/-! ### Part 3: Mercer integral kernel operators on `L²(μ)` -/

private lemma mercer_operator_exists_unique {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (K : MercerKernel μ) :
    ∃! T : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ),
      IsCompactOperator T ∧ T.IsPositive ∧ IsKernelOperator μ K.k T := by
  let Φ : ℕ → MeasureTheory.Lp ℝ 2 μ := fun i =>
    (MeasureTheory.MemLp.of_bound (K.phi_meas i) K.bound
      (Filter.Eventually.of_forall (K.phi_bound i))).toLp (K.phi i)
  have hΦ_ortho : Orthonormal ℝ Φ := K.phi_ortho
  let rankOne : ℕ → (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ) := fun i =>
    (K.lam i) • ((innerSL ℝ (Φ i)).smulRight (Φ i))
  have hnorm_rankOne : ∀ i : ℕ, ‖rankOne i‖ ≤ K.lam i := by
    intro i
    dsimp [rankOne]
    rw [norm_smul, Real.norm_of_nonneg (K.lam_nonneg i)]
    have hsm : ‖(innerSL ℝ (Φ i)).smulRight (Φ i)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, one_mul, norm_smul,
        Real.norm_eq_abs, hΦ_ortho.1 i, mul_one]
      exact (abs_real_inner_le_norm (Φ i) f).trans (by rw [hΦ_ortho.1 i, one_mul])
    exact mul_le_of_le_one_right (K.lam_nonneg i) hsm
  have hsum_op : Summable rankOne :=
    Summable.of_norm_bounded K.lam_summable hnorm_rankOne
  let T : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ) := ∑' i : ℕ, rankOne i
  let T_N : ℕ → (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ) := fun N =>
    ∑ i ∈ Finset.range N, rankOne i
  have hTN_tendsto : Filter.Tendsto T_N Filter.atTop (nhds T) :=
    hsum_op.hasSum.tendsto_sum_nat
  have hT_comp : IsCompactOperator T := by
    refine isCompactOperator_of_tendsto hTN_tendsto (Filter.Eventually.of_forall fun N => ?_)
    let V_N : Submodule ℝ (MeasureTheory.Lp ℝ 2 μ) :=
      Submodule.span ℝ (Φ '' Finset.range N)
    have : FiniteDimensional ℝ V_N :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image Φ)
    have hrange : ∀ f : MeasureTheory.Lp ℝ 2 μ, (T_N N) f ∈ V_N := by
      intro f
      dsimp [T_N]
      rw [sum_apply]
      refine V_N.sum_mem fun i hi => ?_
      dsimp [rankOne]
      rw [smul_apply, ContinuousLinearMap.smulRight_apply]
      exact V_N.smul_mem _ (V_N.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    have hcr : IsCompactOperator ((T_N N).codRestrict V_N hrange) :=
      isCompactOperator_of_locallyCompactSpace_dom ((T_N N).codRestrict V_N hrange)
    have hcomp_eq : T_N N = (V_N.subtypeL).comp ((T_N N).codRestrict V_N hrange) := by
      ext f
      rfl
    rw [hcomp_eq]
    exact IsCompactOperator.clm_comp hcr V_N.subtypeL
  have hT_apply_hasSum : ∀ f : MeasureTheory.Lp ℝ 2 μ,
      HasSum (fun i => (K.lam i * ⟪Φ i, f⟫_ℝ) • Φ i) (T f) := by
    intro f
    let ev : ((MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ)) →L[ℝ]
        (MeasureTheory.Lp ℝ 2 μ) :=
      ContinuousLinearMap.apply ℝ (MeasureTheory.Lp ℝ 2 μ) f
    have hev := hsum_op.hasSum.map ev ev.continuous
    change HasSum (fun i => ev (rankOne i)) (ev T) at hev
    simpa [ev, rankOne, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, mul_smul] using hev
  have hT_pos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    have hinner_tsum : ∀ f g : MeasureTheory.Lp ℝ 2 μ,
        ⟪T f, g⟫_ℝ = ∑' i : ℕ, (K.lam i * ⟪Φ i, f⟫_ℝ) * ⟪Φ i, g⟫_ℝ := by
      intro f g
      have hsumm : Summable fun i : ℕ => (K.lam i * ⟪Φ i, f⟫_ℝ) * ⟪Φ i, g⟫_ℝ := by
        refine Summable.of_norm_bounded (K.lam_summable.mul_right (‖f‖ * ‖g‖)) fun i => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.lam_nonneg i)]
        have hli := K.lam_nonneg i
        have hf_bd : |⟪Φ i, f⟫_ℝ| ≤ ‖f‖ :=
          (abs_real_inner_le_norm (Φ i) f).trans (by rw [hΦ_ortho.1 i, one_mul])
        have hg_bd : |⟪Φ i, g⟫_ℝ| ≤ ‖g‖ :=
          (abs_real_inner_le_norm (Φ i) g).trans (by rw [hΦ_ortho.1 i, one_mul])
        calc K.lam i * |⟪Φ i, f⟫_ℝ| * |⟪Φ i, g⟫_ℝ| ≤ K.lam i * ‖f‖ * ‖g‖ := by gcongr
          _ = K.lam i * (‖f‖ * ‖g‖) := by ring
      have htend : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (K.lam i * ⟪Φ i, f⟫_ℝ) * ⟪Φ i, g⟫_ℝ)
          Filter.atTop (nhds ⟪T f, g⟫_ℝ) := by
        have ht := Filter.Tendsto.inner (𝕜 := ℝ) (hT_apply_hasSum f).tendsto_sum_nat
          (tendsto_const_nhds (x := g))
        simpa only [sum_inner, real_inner_smul_left] using ht
      exact tendsto_nhds_unique htend hsumm.hasSum.tendsto_sum_nat
    constructor
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro f g
      calc ⟪T f, g⟫_ℝ = ∑' i : ℕ, (K.lam i * ⟪Φ i, f⟫_ℝ) * ⟪Φ i, g⟫_ℝ := hinner_tsum f g
        _ = ∑' i : ℕ, (K.lam i * ⟪Φ i, g⟫_ℝ) * ⟪Φ i, f⟫_ℝ := tsum_congr fun i => by ring
        _ = ⟪T g, f⟫_ℝ := (hinner_tsum g f).symm
        _ = ⟪f, T g⟫_ℝ := (real_inner_comm (T g) f).symm
    · intro f
      rw [hinner_tsum f f]
      refine tsum_nonneg fun i => ?_
      have : (K.lam i * ⟪Φ i, f⟫_ℝ) * ⟪Φ i, f⟫_ℝ = K.lam i * ⟪Φ i, f⟫_ℝ ^ 2 := by ring
      rw [this]
      exact mul_nonneg (K.lam_nonneg i) (sq_nonneg _)
  have hT_kern : IsKernelOperator μ K.k T := by
    intro f
    have hf_l1 : MeasureTheory.Integrable (fun y : X => f y) μ :=
      (MeasureTheory.Lp.memLp f).integrable one_le_two
    have hΦ_ae : ∀ i : ℕ, (Φ i : X → ℝ) =ᵐ[μ] K.phi i := fun i =>
      MeasureTheory.MemLp.coeFn_toLp _
    have hint_id : ∀ x : X,
        ∫ y : X, K.k x y * f y ∂μ = ∑' i : ℕ, (K.lam i * ⟪Φ i, f⟫_ℝ) * K.phi i x := by
      intro x
      let F : ℕ → X → ℝ := fun i y => (K.lam i * K.phi i x * K.phi i y) * f y
      have hF_int : ∀ i : ℕ, MeasureTheory.Integrable (F i) μ := by
        intro i
        have hmeas : MeasureTheory.AEStronglyMeasurable (F i) μ :=
          ((K.phi_meas i).const_mul (K.lam i * K.phi i x)).mul (MeasureTheory.Lp.aestronglyMeasurable f)
        refine (hf_l1.norm.const_mul (K.lam i * |K.bound| ^ 2)).mono' hmeas ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hli := K.lam_nonneg i
        have hbd : |K.lam i * K.phi i x * K.phi i y| ≤ K.lam i * |K.bound| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hli]
          have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
          have h2 : |K.phi i y| ≤ |K.bound| := (K.phi_bound i y).trans (le_abs_self K.bound)
          calc K.lam i * |K.phi i x| * |K.phi i y|
              ≤ K.lam i * |K.bound| * |K.bound| := by gcongr
            _ = K.lam i * |K.bound| ^ 2 := by ring
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      have hF_sum : Summable fun i : ℕ => ∫ y : X, ‖F i y‖ ∂μ := by
        have hbd : ∀ i : ℕ, ∫ y : X, ‖F i y‖ ∂μ ≤
            (K.lam i * K.bound ^ 2) * ∫ y : X, ‖f y‖ ∂μ := by
          intro i
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono (hF_int i).norm (hf_l1.norm.const_mul _) fun y => ?_
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hli := K.lam_nonneg i
          have h0 : 0 ≤ K.bound := (abs_nonneg _).trans (K.phi_bound i x)
          have h1 : |K.phi i x| ≤ K.bound := K.phi_bound i x
          have h2 : |K.phi i y| ≤ K.bound := K.phi_bound i y
          have hprod : |K.lam i * K.phi i x * K.phi i y| ≤ K.lam i * K.bound ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hli]
            calc K.lam i * |K.phi i x| * |K.phi i y|
                ≤ K.lam i * K.bound * K.bound := by gcongr
              _ = K.lam i * K.bound ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        refine Summable.of_nonneg_of_le (fun i => MeasureTheory.integral_nonneg fun y => norm_nonneg _) hbd ?_
        exact (K.lam_summable.mul_right (K.bound ^ 2)).mul_right _
      have htsum_eq : (fun y : X => ∑' i : ℕ, F i y) = fun y : X => K.k x y * f y := by
        ext y
        exact ((K.expansion x y).mul_right (f y)).tsum_eq
      have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
      rw [htsum_eq] at hhas
      rw [← hhas.tsum_eq]
      refine tsum_congr fun i => ?_
      have hFi_eq : (fun y : X => F i y) = fun y : X => (K.lam i * K.phi i x) * (K.phi i y * f y) := by
        ext y; dsimp [F]; ring
      rw [hFi_eq, MeasureTheory.integral_const_mul]
      have hinner : ∫ y : X, K.phi i y * f y ∂μ = ⟪Φ i, f⟫_ℝ := by
        rw [MeasureTheory.L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hΦ_ae i] with y hy
        simp [hy, mul_comm]
      rw [hinner]
      ring
    -- Now connect `T f` with `g x := ∑' i, (K.lam i * ⟪Φ i, f⟫_ℝ) * K.phi i x`!
    let c : ℕ → ℝ := fun i => K.lam i * ⟪Φ i, f⟫_ℝ
    have hc_bd : ∀ i : ℕ, |c i| ≤ K.lam i * ‖f‖ := by
      intro i
      dsimp [c]
      rw [abs_mul, abs_of_nonneg (K.lam_nonneg i)]
      refine mul_le_mul_of_nonneg_left ?_ (K.lam_nonneg i)
      exact (abs_real_inner_le_norm (Φ i) f).trans (by rw [hΦ_ortho.1 i, one_mul])
    let g : X → ℝ := fun x => ∑' i : ℕ, c i * K.phi i x
    have hg_term_sum : ∀ x : X, Summable (fun i : ℕ => c i * K.phi i x) := by
      intro x
      refine Summable.of_norm_bounded (K.lam_summable.mul_right (‖f‖ * |K.bound|)) fun i => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
      have hli := K.lam_nonneg i
      calc |c i| * |K.phi i x| ≤ (K.lam i * ‖f‖) * |K.bound| := by gcongr; exact hc_bd i
        _ = K.lam i * (‖f‖ * |K.bound|) := by ring
    have hg_meas : MeasureTheory.AEStronglyMeasurable g μ := by
      refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
        (f := fun N x => ∑ i ∈ Finset.range N, c i * K.phi i x) (fun N => ?_) ?_
      · have hfn : (fun x => ∑ i ∈ Finset.range N, c i * K.phi i x) =
            ∑ i ∈ Finset.range N, fun x => c i * K.phi i x := by
          ext x; simp
        rw [hfn]
        exact Finset.aestronglyMeasurable_sum (Finset.range N) fun i _ => (K.phi_meas i).const_mul (c i)
      · exact Filter.Eventually.of_forall fun x => (hg_term_sum x).hasSum.tendsto_sum_nat
    have hg_bound : ∀ x : X, ‖g x‖ ≤ (∑' i : ℕ, K.lam i) * (‖f‖ * |K.bound|) := by
      intro x
      rw [Real.norm_eq_abs]
      calc |∑' i : ℕ, c i * K.phi i x|
          ≤ ∑' i : ℕ, ‖c i * K.phi i x‖ := norm_tsum_le_tsum_norm (hg_term_sum x).norm
        _ ≤ ∑' i : ℕ, K.lam i * (‖f‖ * |K.bound|) := by
            refine (hg_term_sum x).norm.tsum_le_tsum (fun i => ?_)
              (K.lam_summable.mul_right (‖f‖ * |K.bound|))
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
            have hli := K.lam_nonneg i
            calc |c i| * |K.phi i x| ≤ (K.lam i * ‖f‖) * |K.bound| := by gcongr; exact hc_bd i
              _ = K.lam i * (‖f‖ * |K.bound|) := by ring
        _ = (∑' i : ℕ, K.lam i) * (‖f‖ * |K.bound|) := tsum_mul_right
    let gMem : MeasureTheory.MemLp g 2 μ :=
      MeasureTheory.MemLp.of_bound hg_meas ((∑' i : ℕ, K.lam i) * (‖f‖ * |K.bound|))
        (Filter.Eventually.of_forall hg_bound)
    let gLp : MeasureTheory.Lp ℝ 2 μ := gMem.toLp g
    have hTf_eq : T f = gLp := by
      refine ext_inner_right ℝ fun ψ => ?_
      have h1 : ⟪T f, ψ⟫_ℝ = ∑' i : ℕ, c i * ⟪Φ i, ψ⟫_ℝ := by
        have hsumm : Summable fun i : ℕ => c i * ⟪Φ i, ψ⟫_ℝ := by
          refine Summable.of_norm_bounded (K.lam_summable.mul_right (‖f‖ * ‖ψ‖)) fun i => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hli := K.lam_nonneg i
          have hψ_bd : |⟪Φ i, ψ⟫_ℝ| ≤ ‖ψ‖ :=
            (abs_real_inner_le_norm (Φ i) ψ).trans (by rw [hΦ_ortho.1 i, one_mul])
          calc |c i| * |⟪Φ i, ψ⟫_ℝ| ≤ (K.lam i * ‖f‖) * ‖ψ‖ := by gcongr; exact hc_bd i
            _ = K.lam i * (‖f‖ * ‖ψ‖) := by ring
        have htend : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, c i * ⟪Φ i, ψ⟫_ℝ)
            Filter.atTop (nhds ⟪T f, ψ⟫_ℝ) := by
          have ht := Filter.Tendsto.inner (𝕜 := ℝ) (hT_apply_hasSum f).tendsto_sum_nat
            (tendsto_const_nhds (x := ψ))
          simpa only [sum_inner, real_inner_smul_left] using ht
        exact (tendsto_nhds_unique htend hsumm.hasSum.tendsto_sum_nat)
      have h2 : ⟪gLp, ψ⟫_ℝ = ∑' i : ℕ, c i * ⟪Φ i, ψ⟫_ℝ := by
        have hψ_l1 : MeasureTheory.Integrable (fun x : X => ψ x) μ :=
          (MeasureTheory.Lp.memLp ψ).integrable one_le_two
        let G : ℕ → X → ℝ := fun i x => (c i * K.phi i x) * ψ x
        have hG_int : ∀ i : ℕ, MeasureTheory.Integrable (G i) μ := by
          intro i
          have hmeas : MeasureTheory.AEStronglyMeasurable (G i) μ :=
            ((K.phi_meas i).const_mul (c i)).mul (MeasureTheory.Lp.aestronglyMeasurable ψ)
          refine (hψ_l1.norm.const_mul (K.lam i * (‖f‖ * |K.bound|))).mono' hmeas ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
          have hli := K.lam_nonneg i
          have hbd : |c i * K.phi i x| ≤ K.lam i * (‖f‖ * |K.bound|) := by
            rw [abs_mul]
            calc |c i| * |K.phi i x| ≤ (K.lam i * ‖f‖) * |K.bound| := by gcongr; exact hc_bd i
              _ = K.lam i * (‖f‖ * |K.bound|) := by ring
          exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
        have hG_sum : Summable fun i : ℕ => ∫ x : X, ‖G i x‖ ∂μ := by
          have hbd : ∀ i : ℕ, ∫ x : X, ‖G i x‖ ∂μ ≤
              (K.lam i * (‖f‖ * |K.bound|)) * ∫ x : X, ‖ψ x‖ ∂μ := by
            intro i
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_mono (hG_int i).norm (hψ_l1.norm.const_mul _) fun x => ?_
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
            have hli := K.lam_nonneg i
            have hbd' : |c i * K.phi i x| ≤ K.lam i * (‖f‖ * |K.bound|) := by
              rw [abs_mul]
              calc |c i| * |K.phi i x| ≤ (K.lam i * ‖f‖) * |K.bound| := by gcongr; exact hc_bd i
                _ = K.lam i * (‖f‖ * |K.bound|) := by ring
            exact mul_le_mul_of_nonneg_right hbd' (abs_nonneg _)
          refine Summable.of_nonneg_of_le (fun i => MeasureTheory.integral_nonneg fun x => norm_nonneg _) hbd ?_
          exact (K.lam_summable.mul_right (‖f‖ * |K.bound|)).mul_right _
        have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
        have htsum_G : (fun x : X => ∑' i : ℕ, G i x) = fun x : X => g x * ψ x := by
          ext x
          exact ((hg_term_sum x).hasSum.mul_right (ψ x)).tsum_eq
        rw [htsum_G] at hhas
        have hg_inner : ⟪gLp, ψ⟫_ℝ = ∫ x : X, g x * ψ x ∂μ := by
          rw [MeasureTheory.L2.inner_def]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [gMem.coeFn_toLp] with x hx
          dsimp [gLp]
          simp [hx, mul_comm]
        rw [hg_inner, ← hhas.tsum_eq]
        refine tsum_congr fun i => ?_
        have hGi_eq : (fun x : X => G i x) = fun x : X => c i * (K.phi i x * ψ x) := by
          ext x; dsimp [G]; ring
        rw [hGi_eq, MeasureTheory.integral_const_mul]
        have hinner : ∫ x : X, K.phi i x * ψ x ∂μ = ⟪Φ i, ψ⟫_ℝ := by
          rw [MeasureTheory.L2.inner_def]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hΦ_ae i] with x hx
          simp [hx, mul_comm]
        rw [hinner]
      exact h1.trans h2.symm
    filter_upwards [gMem.coeFn_toLp] with x hx
    rw [hTf_eq, hx, hint_id x]
  refine ⟨T, ⟨hT_comp, hT_pos, hT_kern⟩, fun T' ⟨_, _, hT'_kern⟩ => ?_⟩
  ext f
  filter_upwards [hT_kern f, hT'_kern f] with x h1 h2
  exact h2.trans h1.symm

private lemma mercer_integrable {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (K : MercerKernel μ) (f : MeasureTheory.Lp ℝ 2 μ) (x : X) :
    MeasureTheory.Integrable (fun y : X => K.k x y * f y) μ := by
  have hf_l1 : MeasureTheory.Integrable (fun y : X => f y) μ :=
    (MeasureTheory.Lp.memLp f).integrable one_le_two
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun y : X => K.k x y * f y) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (f := fun N y => (∑ i ∈ Finset.range N, K.lam i * K.phi i x * K.phi i y) * f y)
      (fun N => ?_) ?_
    · have hsum_meas : MeasureTheory.AEStronglyMeasurable
          (fun y => ∑ i ∈ Finset.range N, K.lam i * K.phi i x * K.phi i y) μ := by
        have hfn : (fun y => ∑ i ∈ Finset.range N, K.lam i * K.phi i x * K.phi i y) =
            ∑ i ∈ Finset.range N, fun y => K.lam i * K.phi i x * K.phi i y := by
          ext y; simp
        rw [hfn]
        exact Finset.aestronglyMeasurable_sum (Finset.range N) fun i _ =>
          (K.phi_meas i).const_mul (K.lam i * K.phi i x)
      exact hsum_meas.mul (MeasureTheory.Lp.aestronglyMeasurable f)
    · exact Filter.Eventually.of_forall fun y => (K.expansion x y).tendsto_sum_nat.mul_const (f y)
  refine (hf_l1.norm.const_mul ((∑' i : ℕ, K.lam i) * |K.bound| ^ 2)).mono' hmeas ?_
  filter_upwards with y
  have hbd : |K.k x y| ≤ (∑' i : ℕ, K.lam i) * |K.bound| ^ 2 := by
    have hsum_bd : Summable (fun i : ℕ => K.lam i * K.phi i x * K.phi i y) :=
      (K.expansion x y).summable
    calc |K.k x y| = |∑' i : ℕ, K.lam i * K.phi i x * K.phi i y| := by rw [(K.expansion x y).tsum_eq]
      _ ≤ ∑' i : ℕ, ‖K.lam i * K.phi i x * K.phi i y‖ := norm_tsum_le_tsum_norm hsum_bd.norm
      _ ≤ ∑' i : ℕ, K.lam i * |K.bound| ^ 2 := by
          refine hsum_bd.norm.tsum_le_tsum (fun i => ?_) (K.lam_summable.mul_right _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.lam_nonneg i)]
          have hli := K.lam_nonneg i
          have h1 : |K.phi i x| ≤ |K.bound| := (K.phi_bound i x).trans (le_abs_self K.bound)
          have h2 : |K.phi i y| ≤ |K.bound| := (K.phi_bound i y).trans (le_abs_self K.bound)
          calc K.lam i * |K.phi i x| * |K.phi i y|
              ≤ K.lam i * |K.bound| * |K.bound| := by gcongr
            _ = K.lam i * |K.bound| ^ 2 := by ring
      _ = (∑' i : ℕ, K.lam i) * |K.bound| ^ 2 := tsum_mul_right
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

end MO402314Proof

theorem OMA.solution : type_of% @OMA.S_mo_402314.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ _ T hTc hTp
    obtain ⟨lam, _, hlam, _, _, _, _, _, _⟩ :=
      MO402314Proof.exists_orderedPosEigenvalues_and_eigenvectors T hTc hTp
    exact ⟨lam, hlam, fun lam' hlam' => MO402314Proof.orderedPosEigenvalues_unique hTc hlam' hlam⟩
  · intro H _ _ _ T hTc hTp k hex
    exact MO402314Proof.kyFan_variational_aux T hTc hTp k hex
  · intro H _ _ _ A B hAc hAp hBc hBp
    refine ⟨hAc.add hBc, hAp.add hBp, fun k => ?_⟩
    exact MO402314Proof.kyFan_add_le_aux A B hAc hAp hBc hBp k
  · intro X _ μ _ K₁ K₂
    obtain ⟨T₁, ⟨hT₁c, hT₁p, hT₁k⟩, hT₁u⟩ := MO402314Proof.mercer_operator_exists_unique μ K₁
    refine ⟨T₁, ⟨hT₁c, hT₁p, hT₁k, ?_⟩, fun T₁' ⟨h1c, h1p, h1k, _⟩ => hT₁u T₁' ⟨h1c, h1p, h1k⟩⟩
    obtain ⟨T₂, ⟨hT₂c, hT₂p, hT₂k⟩, hT₂u⟩ := MO402314Proof.mercer_operator_exists_unique μ K₂
    refine ⟨T₂, ⟨hT₂c, hT₂p, hT₂k, hT₁c.add hT₂c, hT₁p.add hT₂p, ?_, fun k => ?_⟩,
      fun T₂' ⟨h2c, h2p, h2k, _⟩ => hT₂u T₂' ⟨h2c, h2p, h2k⟩⟩
    · intro f
      have hadd := MeasureTheory.Lp.coeFn_add (T₁ f) (T₂ f)
      filter_upwards [hT₁k f, hT₂k f, hadd] with x h1 h2 h3
      have hf1 := MO402314Proof.mercer_integrable μ K₁ f x
      have hf2 := MO402314Proof.mercer_integrable μ K₂ f x
      change ((T₁ f + T₂ f : MeasureTheory.Lp ℝ 2 μ) : X → ℝ) x = _
      rw [h3, Pi.add_apply, h1, h2, ← MeasureTheory.integral_add hf1 hf2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    · exact MO402314Proof.kyFan_add_le_aux T₁ T₂ hT₁c hT₁p hT₂c hT₂p k


