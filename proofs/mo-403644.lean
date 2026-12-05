import OMAStatements.S_mo_403644

/-!
# Proof of mo-403644 (Gershgorin's second theorem)

Consider the continuous homotopy `At A t` (`t ∈ [0, 1]`) scaling the off-diagonal entries of `A`
by `t`. Every eigenvalue of `At A t` lies in `K₁ ∪ K₂` where `K₁ = gershUnion A S` and
`K₂ = gershUnion A Sᶜ` are compact and disjoint (Gershgorin's first theorem). For each `c : ℕ`,
the fiber `F c = {t ∈ [0, 1] | #(roots (At A t).charpoly in K₁) = c}` is sequentially closed in
`ℝ` by compactness of `K₁^c × K₂^(n - c)`, continuity of `t ↦ (At A t).charpoly.eval x`, and
`Polynomial.funext`. Partitioning the connected interval `[0, 1]` into the disjoint closed sets
`F S.card` and `⋃ c ≠ S.card, F c` forces `1 ∈ F S.card` since `0 ∈ F S.card`.
-/

namespace OMA.S_mo_403644.Proof

open scoped Matrix
open Polynomial Filter Topology

private noncomputable def At {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then A i i else (t : ℂ) * A i j

private lemma At_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : At A 1 = A := by
  ext i j
  by_cases h : i = j <;> simp [At, h]

private lemma At_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    At A 0 = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases h : i = j <;> simp [At, h]

private lemma charpoly_roots_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.roots.card = n := by
  have hdeg : M.charpoly.natDegree = n := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, hdeg]

private lemma charpoly_eq_prod_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.charpoly.roots.map (fun a => X - C a)).prod = M.charpoly := by
  apply Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M)
  exact ((IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots).symm

private lemma gershgorin_first {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ (At A t).charpoly.roots) :
    z ∈ gershUnion A S ∪ gershUnion A Sᶜ := by
  have hroot : (At A t).charpoly.eval z = 0 :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  have hdet : (Matrix.scalar (Fin n) z - At A t).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_mul⟩
  have hne : ∃ i0 : Fin n, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hne with ⟨i0, hi0⟩
  rcases Finset.exists_max_image Finset.univ (fun k => ‖v k‖) ⟨i0, Finset.mem_univ i0⟩ with
    ⟨i, _, hi_max⟩
  have hvi_pos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi0) (hi_max i0 (Finset.mem_univ i0))
  have hrow : (z - A i i) * v i = ∑ j ∈ Finset.univ.erase i, (t : ℂ) * A i j * v j := by
    have h0 : ∑ j : Fin n, (Matrix.scalar (Fin n) z - At A t) i j * v j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv_mul i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    have hdiag : (Matrix.scalar (Fin n) z - At A t) i i = z - A i i := by
      simp [Matrix.scalar_apply, At]
    have hoff : ∑ j ∈ Finset.univ.erase i, (Matrix.scalar (Fin n) z - At A t) i j * v j =
        -(∑ j ∈ Finset.univ.erase i, (t : ℂ) * A i j * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [Matrix.scalar_apply, At, hji]
    rw [hdiag, hoff] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have hnorm_le : ‖z - A i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
    calc
      ‖z - A i i‖ * ‖v i‖ = ‖(z - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, (t : ℂ) * A i j * v j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(t : ℂ) * A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact ht.2
        have hvj : ‖v j‖ ≤ ‖v i‖ := hi_max j (Finset.mem_univ j)
        rw [norm_mul, norm_mul]
        calc
          ‖(t : ℂ)‖ * ‖A i j‖ * ‖v j‖ ≤ 1 * ‖A i j‖ * ‖v i‖ := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right ht_norm (norm_nonneg _)) hvj
              (norm_nonneg _) (by positivity)
          _ = ‖A i j‖ * ‖v i‖ := by rw [one_mul]
      _ = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  have hdisk : z ∈ gershDisk A i := by
    rw [gershDisk, Metric.mem_closedBall, dist_eq_norm]
    exact le_of_mul_le_mul_right hnorm_le hvi_pos
  by_cases hiS : i ∈ S
  · left
    exact Set.mem_biUnion hiS hdisk
  · right
    exact Set.mem_biUnion (Finset.mem_compl.mpr hiS) hdisk

private lemma eval_charpoly_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    Continuous (fun t : ℝ => (At A t).charpoly.eval x) := by
  have hfn : (fun t : ℝ => (At A t).charpoly.eval x) =
      (fun t : ℝ => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, (Matrix.scalar (Fin n) x - At A t) (σ i) i) := by
    funext t
    rw [Matrix.eval_charpoly, Matrix.det_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine continuous_finsetSum _ (fun σ _ => ?_)
  refine continuous_const.mul (continuous_finsetProd _ (fun i _ => ?_))
  by_cases h : σ i = i
  · have hconst : (fun t : ℝ => (Matrix.scalar (Fin n) x - At A t) (σ i) i) =
        fun _ => x - A i i := by
      funext t
      simp [Matrix.scalar_apply, At, h]
    rw [hconst]
    exact continuous_const
  · have hlin : (fun t : ℝ => (Matrix.scalar (Fin n) x - At A t) (σ i) i) =
        fun (t : ℝ) => -((t : ℂ) * A (σ i) i) := by
      funext t
      simp [Matrix.scalar_apply, At, h]
    rw [hlin]
    exact (Complex.continuous_ofReal.mul continuous_const).neg

private lemma multiset_eq_univ_map {α : Type*} :
    ∀ (c : ℕ) (r : Multiset α), r.card = c →
      ∃ z : Fin c → α, Finset.univ.val.map z = r ∧ ∀ i, z i ∈ r := by
  intro c
  induction c with
  | zero =>
    intro r hr
    rw [Multiset.card_eq_zero] at hr
    subst hr
    exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
  | succ m ih =>
    intro r hr
    have hne : r ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hr
      omega
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨r', rfl⟩
    have hr' : r'.card = m := by
      rw [Multiset.card_cons] at hr
      omega
    rcases ih r' hr' with ⟨z', hz'_map, hz'_mem⟩
    refine ⟨Fin.cons a z', ?_, ?_⟩
    · have huniv : (Finset.univ : Finset (Fin (m + 1))).val =
          (0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.succ := by
        rw [Fin.univ_succ]
        simp
      rw [huniv, Multiset.map_cons, Multiset.map_map]
      simp [hz'_map]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · exact Multiset.mem_cons_of_mem (hz'_mem j)

private lemma prod_X_sub_C_eq_multiset_prod {c : ℕ} (w : Fin c → ℂ) :
    (∏ i : Fin c, (X - C (w i))) = ((Finset.univ.val.map w).map (fun a => X - C a)).prod := by
  rw [Multiset.map_map]
  rfl

private lemma isCompact_gershUnion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) :
    IsCompact (gershUnion A T) :=
  T.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

open Classical in
private theorem mo_403644_main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)),
    Disjoint (gershUnion A S) (gershUnion A Sᶜ) →
    (A.charpoly.roots.filter (fun z => z ∈ gershUnion A S)).card = S.card := by
  intro n A S hdisj
  let K₁ : Set ℂ := gershUnion A S
  let K₂ : Set ℂ := gershUnion A Sᶜ
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let F : ℕ → Set ℝ := fun c =>
    {t ∈ I | ((At A t).charpoly.roots.filter (fun z => z ∈ K₁)).card = c}
  have hK₁_cpt : IsCompact K₁ := isCompact_gershUnion A S
  have hK₂_cpt : IsCompact K₂ := isCompact_gershUnion A Sᶜ
  have h0_mem : (0 : ℝ) ∈ F S.card := by
    refine ⟨⟨le_refl 0, zero_le_one⟩, ?_⟩
    have hroots : (At A 0).charpoly.roots = Finset.univ.val.map (fun i => A i i) := by
      rw [At_zero, Matrix.charpoly_diagonal, prod_X_sub_C_eq_multiset_prod,
        Polynomial.roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.filter_map]
    have hiff : ∀ i : Fin n, A i i ∈ K₁ ↔ i ∈ S := by
      intro i
      have hself : A i i ∈ gershDisk A i := by
        rw [gershDisk, Metric.mem_closedBall, dist_self]
        exact Finset.sum_nonneg (fun j _ => norm_nonneg _)
      constructor
      · intro hiK1
        by_contra hiS
        have hiK2 : A i i ∈ K₂ := Set.mem_biUnion (Finset.mem_compl.mpr hiS) hself
        exact Set.disjoint_left.mp hdisj hiK1 hiK2
      · intro hiS
        exact Set.mem_biUnion hiS hself
    simp only [Function.comp_def, hiff, Multiset.card_map]
    have hfilt : (Finset.univ.val.filter (fun i : Fin n => i ∈ S)) = S.val := by
      change (Finset.univ.filter (fun i : Fin n => i ∈ S)).val = S.val
      congr 1
      ext i
      simp
    rw [hfilt]
    rfl
  have hF_closed : ∀ c : ℕ, IsClosed (F c) := by
    intro c
    apply IsSeqClosed.isClosed
    intro u t₀ huF hu_tend
    have ht₀_I : t₀ ∈ I :=
      isClosed_Icc.mem_of_tendsto hu_tend (Eventually.of_forall (fun m => (huF m).1))
    refine ⟨ht₀_I, ?_⟩
    have hsplit : ∀ m : ℕ,
        ∃ (z₁ : Fin c → ℂ) (z₂ : Fin (n - c) → ℂ),
          (∀ i, z₁ i ∈ K₁) ∧ (∀ j, z₂ j ∈ K₂) ∧
          (At A (u m)).charpoly =
            (∏ i : Fin c, (X - C (z₁ i))) * (∏ j : Fin (n - c), (X - C (z₂ j))) := by
      intro m
      let r := (At A (u m)).charpoly.roots
      let r₁ := r.filter (fun z => z ∈ K₁)
      let r₂ := r.filter (fun z => ¬ z ∈ K₁)
      have hr_card : r.card = n := charpoly_roots_card (At A (u m))
      have hr₁_card : r₁.card = c := (huF m).2
      have hadd : r₁ + r₂ = r := Multiset.filter_add_not (fun z => z ∈ K₁) r
      have hr₂_card : r₂.card = n - c := by
        have hsum : r₁.card + r₂.card = n := by
          rw [← Multiset.card_add, hadd, hr_card]
        omega
      rcases multiset_eq_univ_map c r₁ hr₁_card with ⟨z₁, hz₁_map, hz₁_mem⟩
      rcases multiset_eq_univ_map (n - c) r₂ hr₂_card with ⟨z₂, hz₂_map, hz₂_mem⟩
      refine ⟨z₁, z₂, ?_, ?_, ?_⟩
      · intro i
        exact (Multiset.mem_filter.mp (hz₁_mem i)).2
      · intro j
        have hj := Multiset.mem_filter.mp (hz₂_mem j)
        have hmem := gershgorin_first A S (huF m).1 hj.1
        exact hmem.resolve_left hj.2
      · rw [prod_X_sub_C_eq_multiset_prod, prod_X_sub_C_eq_multiset_prod,
          hz₁_map, hz₂_map, ← Multiset.prod_add, ← Multiset.map_add, hadd]
        exact (charpoly_eq_prod_roots (At A (u m))).symm
    choose z₁ z₂ hz₁_K₁ hz₂_K₂ hpoly_m using hsplit
    let Kprod : Set ((Fin c → ℂ) × (Fin (n - c) → ℂ)) :=
      (Set.univ.pi (fun _ : Fin c => K₁)) ×ˢ (Set.univ.pi (fun _ : Fin (n - c) => K₂))
    have hKprod_cpt : IsCompact Kprod :=
      (isCompact_univ_pi (fun _ => hK₁_cpt)).prod (isCompact_univ_pi (fun _ => hK₂_cpt))
    have hmem_prod : ∀ m : ℕ, (z₁ m, z₂ m) ∈ Kprod := fun m =>
      ⟨fun i _ => hz₁_K₁ m i, fun j _ => hz₂_K₂ m j⟩
    rcases hKprod_cpt.tendsto_subseq hmem_prod with ⟨⟨w₁, w₂⟩, hw_mem, φ, hφ_mono, hφ_tend⟩
    have hw₁_K₁ : ∀ i, w₁ i ∈ K₁ := fun i => hw_mem.1 i (Set.mem_univ i)
    have hw₂_K₂ : ∀ j, w₂ j ∈ K₂ := fun j => hw_mem.2 j (Set.mem_univ j)
    have htz₁ : ∀ i : Fin c, Tendsto (fun m => z₁ (φ m) i) atTop (nhds (w₁ i)) := by
      intro i
      exact (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hφ_tend)
    have htz₂ : ∀ j : Fin (n - c), Tendsto (fun m => z₂ (φ m) j) atTop (nhds (w₂ j)) := by
      intro j
      exact (continuous_apply j).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hφ_tend)
    let Q : Polynomial ℂ :=
      (∏ i : Fin c, (X - C (w₁ i))) * (∏ j : Fin (n - c), (X - C (w₂ j)))
    have hpoly_eq : (At A t₀).charpoly = Q := by
      apply Polynomial.funext
      intro x
      have ht_lhs : Tendsto (fun m => (At A (u (φ m))).charpoly.eval x) atTop
          (nhds ((At A t₀).charpoly.eval x)) :=
        (eval_charpoly_continuous A x).continuousAt.tendsto.comp
          (hu_tend.comp hφ_mono.tendsto_atTop)
      have ht_rhs : Tendsto (fun m => (At A (u (φ m))).charpoly.eval x) atTop (nhds (Q.eval x)) := by
        have hrew : (fun m => (At A (u (φ m))).charpoly.eval x) =
            fun m => (∏ i : Fin c, (x - z₁ (φ m) i)) * (∏ j : Fin (n - c), (x - z₂ (φ m) j)) := by
          funext m
          rw [hpoly_m (φ m), Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
          simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hQeval : Q.eval x =
            (∏ i : Fin c, (x - w₁ i)) * (∏ j : Fin (n - c), (x - w₂ j)) := by
          simp [Q, Polynomial.eval_mul, Polynomial.eval_prod]
        rw [hrew, hQeval]
        refine Tendsto.mul ?_ ?_
        · exact tendsto_finsetProd _ (fun i _ => tendsto_const_nhds.sub (htz₁ i))
        · exact tendsto_finsetProd _ (fun j _ => tendsto_const_nhds.sub (htz₂ j))
      exact tendsto_nhds_unique ht_lhs ht_rhs
    have hroots_t₀ : (At A t₀).charpoly.roots =
        Finset.univ.val.map w₁ + Finset.univ.val.map w₂ := by
      rw [hpoly_eq]
      have hQ_ms : Q = ((Finset.univ.val.map w₁ + Finset.univ.val.map w₂).map
          (fun a => X - C a)).prod := by
        simp only [Q, prod_X_sub_C_eq_multiset_prod, Multiset.map_add, Multiset.prod_add]
      rw [hQ_ms, Polynomial.roots_multiset_prod_X_sub_C]
    rw [hroots_t₀, Multiset.filter_add, Multiset.card_add]
    have hc1 : ((Finset.univ.val.map w₁).filter (fun z => z ∈ K₁)).card = c := by
      rw [Multiset.filter_eq_self.mpr (by
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
        exact hw₁_K₁ i)]
      simp
    have hc2 : ((Finset.univ.val.map w₂).filter (fun z => z ∈ K₁)).card = 0 := by
      rw [Multiset.filter_eq_nil.mpr (by
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨j, _, rfl⟩
        exact Set.disjoint_right.mp hdisj (hw₂_K₂ j))]
      simp
    rw [hc1, hc2, add_zero]
  let C₁ : Set ℝ := F S.card
  let C₂ : Set ℝ := ⋃ c ∈ (Finset.range (n + 1)).erase S.card, F c
  have hC₁_closed : IsClosed C₁ := hF_closed S.card
  have hC₂_closed : IsClosed C₂ :=
    ((Finset.range (n + 1)).erase S.card).finite_toSet.isClosed_biUnion (fun c _ => hF_closed c)
  have hI_sub : I ⊆ C₁ ∪ C₂ := by
    intro t ht
    let c := ((At A t).charpoly.roots.filter (fun z => z ∈ K₁)).card
    have hc_le : c ≤ n := by
      calc
        c ≤ (At A t).charpoly.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = n := charpoly_roots_card (At A t)
    by_cases hceq : c = S.card
    · left
      exact ⟨ht, hceq⟩
    · right
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hceq, Finset.mem_range.mpr (by omega)⟩) ⟨ht, rfl⟩
  have hC_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases Set.mem_iUnion₂.mp ht2 with ⟨c, hc_mem, ht_c⟩
    have hc_ne : c ≠ S.card := (Finset.mem_erase.mp hc_mem).1
    exact hc_ne (ht_c.2.symm.trans ht1.2)
  have hor : I ⊆ C₁ ∨ I ⊆ C₂ :=
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp
      isPreconnected_Icc C₁ C₂ hC₁_closed hC₂_closed hI_sub hC_disj
  have hI_C₁ : I ⊆ C₁ := by
    rcases hor with h1 | h2
    · exact h1
    · exfalso
      exact Set.disjoint_left.mp hC_disj h0_mem (h2 ⟨le_refl 0, zero_le_one⟩)
  have h1_mem : (1 : ℝ) ∈ C₁ := hI_C₁ ⟨zero_le_one, le_refl 1⟩
  simpa [C₁, F, At_one, K₁] using h1_mem.2

end OMA.S_mo_403644.Proof

theorem OMA.solution : type_of% @OMA.S_mo_403644.main :=
  OMA.S_mo_403644.Proof.mo_403644_main
