import OMAStatements.S_arxiv_2411_07689

/-!
Disproof of DKMT Question 1.10 (`OMA.S_arxiv_2411_07689.main`): there is no
`(L^{k/(k+l)}, L^0)`-integrable measure equivalence coupling from `ℤ^{k+l}` to `ℤ^k`
for any positive integers `k, l`.

Proof outline (following Correia, arXiv:2411.07689, with an elementary volume-growth bound):
1. Normalize scaling constants over the finite generating set `S = {±e_i}` of `ℤ^{k+l}`.
2. Upgrade `φ(t) = t^{k/(k+l)}` to `ψ(t) = t^p + ∑' m, min (a_m * t) (t^p)`, which is
   strictly increasing on `[0, ∞)`, concave hence subadditive, satisfies `ψ(t_K) ≥ (K+1) t_K^p`
   along arbitrarily large `t_K ≥ 1`, and leaves all generator cocycles `ψ`-integrable.
3. Prove the induced `ℤ^{k+l}`-action on `(C.XΛ, μ|_XΛ)` preserves measure, deduce linear-in-`|γ|_1`
   `ψ`-integral bounds, and combine Markov with a finite fundamental-domain overlap bound
   over `F ⊆ ℤ^{k+l}` (`∑ μ ≥ 3/4 μ(XΛ)`) to obtain
   `1/4 * (n / b + 1)^b ≤ F.card * (2 * ⌊c₀ * t_K⌋ + 1)^k`, contradicting `K ≫ 1` as `t_K^a`
   cancels on both sides.
-/

namespace OMAArxiv241107689

open MeasureTheory Filter

open OMA.S_arxiv_2411_07689

lemma l1Norm_zero {d : ℕ} : l1Norm (0 : Fin d → ℤ) = 0 := by
  simp [l1Norm]

lemma l1Norm_neg {d : ℕ} (v : Fin d → ℤ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

lemma l1Norm_add_le {d : ℕ} (u v : Fin d → ℤ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (u i) (v i)

lemma l1Norm_single_one {d : ℕ} (j : Fin d) :
    l1Norm (Pi.single j (1 : ℤ)) = 1 := by
  simp [l1Norm, Pi.single_apply, apply_ite Int.natAbs]

lemma l1Norm_neg_single_one {d : ℕ} (j : Fin d) :
    l1Norm (-Pi.single j (1 : ℤ)) = 1 := by
  rw [l1Norm_neg, l1Norm_single_one]

noncomputable def boxFinset (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) (R : ℤ)

lemma mem_boxFinset_of_l1Norm_le {d R : ℕ} {η : Fin d → ℤ} (hη : l1Norm η ≤ R) :
    η ∈ boxFinset d R := by
  rw [boxFinset, Fintype.mem_piFinset]
  intro i
  have hi : (η i).natAbs ≤ R := by
    have h1 : (η i).natAbs ≤ ∑ j : Fin d, (η j).natAbs :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (η j).natAbs) (Finset.mem_univ i)
    exact h1.trans hη
  rw [Finset.mem_Icc]
  omega

lemma card_boxFinset (d R : ℕ) : (boxFinset d R).card = (2 * R + 1) ^ d := by
  rw [boxFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
  have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h]

noncomputable def posBoxFinset (d t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (t : ℤ)

lemma l1Norm_le_of_mem_posBoxFinset {d t : ℕ} {γ : Fin d → ℤ} (hγ : γ ∈ posBoxFinset d t) :
    l1Norm γ ≤ d * t := by
  rw [posBoxFinset, Fintype.mem_piFinset] at hγ
  have h1 : l1Norm γ ≤ ∑ _i : Fin d, t := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := Finset.mem_Icc.mp (hγ i)
    omega
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul] using h1

lemma card_posBoxFinset (d t : ℕ) : (posBoxFinset d t).card = (t + 1) ^ d := by
  rw [posBoxFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
  have h : ((t : ℤ) + 1 - 0).toNat = t + 1 := by omega
  rw [h]

lemma subadditive_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g)
    (hg0 : g 0 = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    g (u + v) ≤ g u + g v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hg0]
  · have huv : 0 ≤ u + v := huv_pos.le
    have hgu : (u / (u + v)) * g (u + v) ≤ g u := by
      have ha : 0 ≤ u / (u + v) := div_nonneg hu huv
      have hb : 0 ≤ v / (u + v) := div_nonneg hv huv
      have hab : u / (u + v) + v / (u + v) = 1 := by field_simp
      have hconv := hg.2 (Set.mem_Ici.mpr huv) (Set.mem_Ici.mpr le_rfl) ha hb hab
      have hpt : (u / (u + v)) • (u + v) + (v / (u + v)) • (0 : ℝ) = u := by
        simp only [smul_eq_mul, mul_zero, add_zero]
        field_simp
      rw [hpt, hg0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
      exact hconv
    have hgv : (v / (u + v)) * g (u + v) ≤ g v := by
      have ha : 0 ≤ v / (u + v) := div_nonneg hv huv
      have hb : 0 ≤ u / (u + v) := div_nonneg hu huv
      have hab : v / (u + v) + u / (u + v) = 1 := by field_simp; ring
      have hconv := hg.2 (Set.mem_Ici.mpr huv) (Set.mem_Ici.mpr le_rfl) ha hb hab
      have hpt : (v / (u + v)) • (u + v) + (u / (u + v)) • (0 : ℝ) = v := by
        simp only [smul_eq_mul, mul_zero, add_zero]
        field_simp
      rw [hpt, hg0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
      exact hconv
    have hsum : (u / (u + v) + v / (u + v)) * g (u + v) ≤ g u + g v := by
      rw [add_mul]
      exact add_le_add hgu hgv
    have hab : u / (u + v) + v / (u + v) = 1 := by field_simp
    rwa [hab, one_mul] at hsum

lemma concaveOn_min {s : Set ℝ} {f g : ℝ → ℝ} (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x => min (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · have h1 := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans h1
  · have h2 := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h2
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans h2

section Coupling

variable {b a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (C : MECoupling b a Ω μ)

lemma actΓ_neg (γ : Fin b → ℤ) (ω : Ω) : C.actΓ (-γ) (C.actΓ γ ω) = ω := by
  rw [← C.actΓ_add, neg_add_cancel, C.actΓ_zero]

lemma actΓ_pos_neg (γ : Fin b → ℤ) (ω : Ω) : C.actΓ γ (C.actΓ (-γ) ω) = ω := by
  rw [← C.actΓ_add, add_neg_cancel, C.actΓ_zero]

lemma actΛ_neg (η : Fin a → ℤ) (ω : Ω) : C.actΛ (-η) (C.actΛ η ω) = ω := by
  rw [← C.actΛ_add, neg_add_cancel, C.actΛ_zero]

lemma actΛ_pos_neg (η : Fin a → ℤ) (ω : Ω) : C.actΛ η (C.actΛ (-η) ω) = ω := by
  rw [← C.actΛ_add, add_neg_cancel, C.actΛ_zero]

lemma cocycle_spec (γ : Fin b → ℤ) (ω : Ω) :
    C.actΛ (cocycle C γ ω) (C.actΓ γ ω) ∈ C.XΛ :=
  (Classical.choose_spec (C.domΛ (C.actΓ γ ω))).1

lemma cocycle_eq_of_mem {γ : Fin b → ℤ} {ω : Ω} {η : Fin a → ℤ}
    (h : C.actΛ η (C.actΓ γ ω) ∈ C.XΛ) : cocycle C γ ω = η :=
  (Classical.choose_spec (C.domΛ (C.actΓ γ ω))).2 η h |>.symm

lemma cocycle_eq_iff (γ : Fin b → ℤ) (ω : Ω) (η : Fin a → ℤ) :
    cocycle C γ ω = η ↔ C.actΛ η (C.actΓ γ ω) ∈ C.XΛ :=
  ⟨fun h => h ▸ cocycle_spec C γ ω, cocycle_eq_of_mem C⟩

noncomputable def indΓ (γ : Fin b → ℤ) (ω : Ω) : Ω :=
  C.actΛ (cocycle C γ ω) (C.actΓ γ ω)

lemma indΓ_mem (γ : Fin b → ℤ) (ω : Ω) : indΓ C γ ω ∈ C.XΛ :=
  cocycle_spec C γ ω

lemma measurable_fin_int {d : ℕ} {β : Type*} [MeasurableSpace β] (f : (Fin d → ℤ) → β) :
    Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ => MeasurableSet.singleton _

lemma cocycle_add (γ₁ γ₂ : Fin b → ℤ) (ω : Ω) :
    cocycle C (γ₁ + γ₂) ω = cocycle C γ₁ (indΓ C γ₂ ω) + cocycle C γ₂ ω := by
  apply cocycle_eq_of_mem
  have hcomm : C.actΛ (cocycle C γ₂ ω) (C.actΓ γ₁ (C.actΓ γ₂ ω)) =
      C.actΓ γ₁ (C.actΛ (cocycle C γ₂ ω) (C.actΓ γ₂ ω)) :=
    (C.comm γ₁ (cocycle C γ₂ ω) (C.actΓ γ₂ ω)).symm
  rw [C.actΛ_add, C.actΓ_add, hcomm]
  exact cocycle_spec C γ₁ (indΓ C γ₂ ω)

lemma measurable_cocycle (γ : Fin b → ℤ) : Measurable (cocycle C γ) := by
  intro s _
  have hpre : cocycle C γ ⁻¹' s = ⋃ η ∈ s, (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' C.XΛ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, ← cocycle_eq_iff]
    exact ⟨fun h => ⟨cocycle C γ ω, h, rfl⟩, fun ⟨η, hs, heq⟩ => heq ▸ hs⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun η _ =>
    ((C.mpΛ η).measurable.comp (C.mpΓ γ).measurable) C.measurable_XΛ

lemma measurable_indΓ (γ : Fin b → ℤ) : Measurable (indΓ C γ) := by
  intro s hs
  have hpre : indΓ C γ ⁻¹' s =
      ⋃ η : Fin a → ℤ, (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' (C.XΛ ∩ s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      exact ⟨cocycle C γ ω, indΓ_mem C γ ω, hω⟩
    · rintro ⟨η, hX, hs'⟩
      have hη := cocycle_eq_of_mem C hX
      simpa [indΓ, hη] using hs'
  rw [hpre]
  refine MeasurableSet.iUnion fun η => ?_
  exact ((C.mpΛ η).measurable.comp (C.mpΓ γ).measurable) (C.measurable_XΛ.inter hs)

lemma measurePreserving_indΓ (γ : Fin b → ℤ) :
    MeasurePreserving (indΓ C γ) (μ.restrict C.XΛ) (μ.restrict C.XΛ) := by
  refine ⟨measurable_indΓ C γ, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_indΓ C γ) hs,
      Measure.restrict_apply ((measurable_indΓ C γ) hs),
      Measure.restrict_apply hs]
  have hL : indΓ C γ ⁻¹' s ∩ C.XΛ =
      ⋃ η : Fin a → ℤ, C.XΛ ∩ (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' (C.XΛ ∩ s) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hωs, hωX⟩
      exact ⟨cocycle C γ ω, hωX, indΓ_mem C γ ω, hωs⟩
    · rintro ⟨η, hωX, hX, hs'⟩
      have hη := cocycle_eq_of_mem C hX
      exact ⟨by simpa [indΓ, hη] using hs', hωX⟩
  have hL_disj : Pairwise (Function.onFun Disjoint fun η : Fin a → ℤ =>
      C.XΛ ∩ (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' (C.XΛ ∩ s)) := by
    intro η₁ η₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩⟩
    exact hne ((cocycle_eq_of_mem C h1).symm.trans (cocycle_eq_of_mem C h2))
  have hL_meas : ∀ η : Fin a → ℤ, MeasurableSet
      (C.XΛ ∩ (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' (C.XΛ ∩ s)) := fun η =>
    C.measurable_XΛ.inter (((C.mpΛ η).measurable.comp (C.mpΓ γ).measurable) (C.measurable_XΛ.inter hs))
  rw [hL, measure_iUnion hL_disj hL_meas]
  have h_eq : ∀ η : Fin a → ℤ,
      μ (C.XΛ ∩ (fun ω => C.actΛ η (C.actΓ γ ω)) ⁻¹' (C.XΛ ∩ s)) =
      μ ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = -η}) := by
    intro η
    let T : Ω → Ω := fun ω => C.actΛ η (C.actΓ γ ω)
    have hT : MeasurePreserving T μ μ := (C.mpΛ η).comp (C.mpΓ γ)
    have hset : C.XΛ ∩ T ⁻¹' (C.XΛ ∩ s) =
        T ⁻¹' ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = -η}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, T]
      rw [cocycle_eq_iff]
      have hcancel : C.actΛ (-η) (C.actΓ (-γ) (C.actΛ η (C.actΓ γ ω))) = ω := by
        rw [C.comm, actΓ_neg, actΛ_neg]
      rw [hcancel]
      tauto
    rw [hset]
    refine hT.measure_preimage ?_
    refine ((hs.inter C.measurable_XΛ).inter ?_).nullMeasurableSet
    exact (measurable_cocycle C (-γ)) (MeasurableSet.singleton (-η))
  simp_rw [h_eq]
  have h_reidx : (∑' η : Fin a → ℤ, μ ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = -η})) =
      ∑' η : Fin a → ℤ, μ ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = η}) :=
    (Equiv.neg (Fin a → ℤ)).tsum_eq fun η => μ ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = η})
  rw [h_reidx]
  have hR_disj : Pairwise (Function.onFun Disjoint fun η : Fin a → ℤ =>
      (s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = η}) := by
    intro η₁ η₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro y ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact hne (h1.symm.trans h2)
  have hR_meas : ∀ η : Fin a → ℤ, MeasurableSet ((s ∩ C.XΛ) ∩ {y | cocycle C (-γ) y = η}) :=
    fun η => (hs.inter C.measurable_XΛ).inter ((measurable_cocycle C (-γ)) (MeasurableSet.singleton η))
  rw [← measure_iUnion hR_disj hR_meas]
  congr 1
  ext y
  simp [Set.mem_iUnion]

lemma exists_finset_XΛ_cover :
    ∃ F : Finset (Fin b → ℤ), (3 / 4 : ENNReal) * μ C.XΛ ≤
      μ (C.XΛ ∩ ⋃ δ ∈ F, C.actΓ δ ⁻¹' C.XΓ) := by
  let pieces : (Fin b → ℤ) → Set Ω := fun δ => C.XΛ ∩ C.actΓ δ ⁻¹' C.XΓ
  have h_part : C.XΛ = ⋃ δ : Fin b → ℤ, pieces δ := by
    ext ω
    simp only [pieces, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hω
      obtain ⟨δ, hδ, _⟩ := C.domΓ ω
      exact ⟨δ, hω, hδ⟩
    · rintro ⟨δ, hω, _⟩
      exact hω
  have h_disj : Pairwise (Function.onFun Disjoint pieces) := by
    intro δ₁ δ₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact hne ((C.domΓ ω).unique h1 h2)
  have h_meas : ∀ δ, MeasurableSet (pieces δ) := fun δ =>
    C.measurable_XΛ.inter ((C.mpΓ δ).measurable C.measurable_XΓ)
  have h_sum : μ C.XΛ = ∑' δ : Fin b → ℤ, μ (pieces δ) := by
    rw [h_part]
    exact measure_iUnion h_disj h_meas
  have h_ne_top : (∑' δ : Fin b → ℤ, μ (pieces δ)) ≠ ⊤ := by
    rw [← h_sum]
    exact C.lt_top_XΛ.ne
  have h_lt : (3 / 4 : ENNReal) * μ C.XΛ < ∑' δ : Fin b → ℤ, μ (pieces δ) := by
    rw [← h_sum]
    refine ENNReal.mul_lt_of_lt_div ?_
    rw [ENNReal.div_self C.pos_XΛ.ne' C.lt_top_XΛ.ne]
    have h34 : (3 / 4 : ENNReal) = ENNReal.ofReal (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ENNReal) = (3 : ENNReal) / (4 : ENNReal) from rfl,
          ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h34, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  rw [ENNReal.tsum_eq_iSup_sum] at h_lt
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp h_lt
  refine ⟨F, hF.le.trans ?_⟩
  have h_sub_disj : (↑F : Set (Fin b → ℤ)).PairwiseDisjoint pieces :=
    fun δ₁ _ δ₂ _ hne => h_disj hne
  rw [← measure_biUnion_finset h_sub_disj fun δ _ => h_meas δ]
  apply measure_mono
  intro ω
  simp [pieces]

end Coupling

lemma exists_subadd_upgrade {b a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : MECoupling b a Ω μ) {p c₀ : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hc₀_pos : 0 < c₀) (S : Finset (Fin b → ℤ)) (hS_ne : S.Nonempty)
    (h_norm_int : ∀ s ∈ S,
      ∫⁻ x in C.XΛ, ENNReal.ofReal (((l1Norm (cocycle C s x) : ℝ) / c₀) ^ p) ∂μ < ⊤) :
    ∃ ψ : ℝ → ℝ,
      ψ 0 = 0 ∧
      (∀ {t : ℝ}, 0 ≤ t → 0 ≤ ψ t) ∧
      MonotoneOn ψ (Set.Ici 0) ∧
      (∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ψ (u + v) ≤ ψ u + ψ v) ∧
      Measurable ψ ∧
      (∀ s ∈ S, ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ < ⊤) ∧
      (∀ K : ℕ, 0 < K → ∃ tK : ℝ, 1 ≤ tK ∧ (K + 1 : ℝ) * tK ^ p ≤ ψ tK) := by
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hp_le_one : p ≤ 1 := hp_lt_one.le
  have h_am_exists : ∀ m : ℕ, ∃ a_m : ℝ, 0 < a_m ∧ a_m ≤ (1 / 2 : ℝ) ^ (m + 1) ∧
      ∀ s ∈ S,
        ∫⁻ x in C.XΛ, ENNReal.ofReal (min (a_m * ((l1Norm (cocycle C s x) : ℝ) / c₀))
          (((l1Norm (cocycle C s x) : ℝ) / c₀) ^ p)) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
    intro m
    have h_tendsto_s : ∀ s ∈ S, ∃ N : ℕ, 1 ≤ N ∧
        ∫⁻ x in C.XΛ, ENNReal.ofReal (min ((1 / (N : ℝ)) * ((l1Norm (cocycle C s x) : ℝ) / c₀))
          (((l1Norm (cocycle C s x) : ℝ) / c₀) ^ p)) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
      intro s hs
      let u : Ω → ℝ := fun x => (l1Norm (cocycle C s x) : ℝ) / c₀
      have hu_meas : Measurable u :=
        ((measurable_fin_int fun η : Fin a → ℤ => (l1Norm η : ℝ)).comp
          (measurable_cocycle C s)).div_const c₀
      let fn : ℕ → Ω → ENNReal := fun n x =>
        ENNReal.ofReal (min ((1 / ((n + 1 : ℕ) : ℝ)) * u x) ((u x) ^ p))
      have hfn_meas : ∀ n, AEMeasurable (fn n) (μ.restrict C.XΛ) := by
        intro n
        refine Measurable.aemeasurable ?_
        exact (((hu_meas.const_mul _).min (hu_meas.pow_const p)).ennreal_ofReal)
      have hfn_anti : ∀ᵐ x ∂(μ.restrict C.XΛ), Antitone fun n => fn n x := by
        refine ae_of_all _ fun x i j hij => ?_
        apply ENNReal.ofReal_le_ofReal
        refine min_le_min_right _ ?_
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) hc₀_pos.le)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hfn_0 : ∫⁻ x in C.XΛ, fn 0 x ∂μ ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) (h_norm_int s hs))
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      have hfn_lim : ∀ᵐ x ∂(μ.restrict C.XΛ),
          Tendsto (fun n => fn n x) atTop (nhds 0) := by
        refine ae_of_all _ fun x => ?_
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have h1 : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * u x) atTop (nhds 0) := by
          have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          simpa [one_div] using hinv.mul_const (u x)
        have h2 : Tendsto (fun n : ℕ => min ((1 / ((n + 1 : ℕ) : ℝ)) * u x) ((u x) ^ p))
            atTop (nhds (min 0 ((u x) ^ p))) :=
          h1.min tendsto_const_nhds
        have hmin0 : min 0 ((u x) ^ p) = 0 :=
          min_eq_left (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hc₀_pos.le) p)
        rwa [hmin0] at h2
      have h_lint := lintegral_tendsto_of_tendsto_of_antitone hfn_meas hfn_anti hfn_0 hfn_lim
      simp only [lintegral_zero] at h_lint
      have h_pos_eps : (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
        rw [ENNReal.ofReal_pos]
        positivity
      obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.mp h_lint) _ h_pos_eps
      refine ⟨n₀ + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      simpa [fn, u] using hn₀ n₀ le_rfl
    choose N_fn hN_pos hN_le using h_tendsto_s
    let M0 : ℕ := max (2 ^ (m + 1)) (S.sup' hS_ne fun s => if hs : s ∈ S then N_fn s hs else 1)
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨1 / (M0 : ℝ), by positivity, ?_, fun s hs => ?_⟩
    · rw [one_div]
      have hpow : (2 : ℝ) ^ (m + 1) ≤ (M0 : ℝ) := by
        exact_mod_cast le_max_left (2 ^ (m + 1)) _
      have h1 : ((M0 : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
        inv_anti₀ (by positivity) hpow
      simpa [inv_pow, one_div] using h1
    · have hNM : N_fn s hs ≤ M0 := by
        refine le_trans ?_ (le_max_right _ _)
        have hsup : (if hs' : s ∈ S then N_fn s hs' else 1) ≤
            S.sup' hS_ne fun s' => if hs' : s' ∈ S then N_fn s' hs' else 1 :=
          Finset.le_sup' (fun s' => if hs' : s' ∈ S then N_fn s' hs' else 1) hs
        simpa [dif_pos hs] using hsup
      refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_min_right _ ?_))
        (hN_le s hs)
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) hc₀_pos.le)
      exact one_div_le_one_div_of_le (by exact_mod_cast hN_pos s hs) (by exact_mod_cast hNM)
  choose a_fn ha_pos ha_le ha_int using h_am_exists
  let ψ : ℝ → ℝ := fun t => t ^ p + ∑' m : ℕ, min (a_fn m * t) (t ^ p)
  have hψ_summable : ∀ {t : ℝ}, 0 ≤ t → Summable fun m : ℕ => min (a_fn m * t) (t ^ p) := by
    intro t ht
    refine Summable.of_norm_bounded (g := fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * t) ?_ ?_
    · exact (summable_geometric_two.comp_injective Nat.succ_injective).mul_right t
    · intro m
      have hmin_nonneg : 0 ≤ min (a_fn m * t) (t ^ p) :=
        le_min (mul_nonneg (ha_pos m).le ht) (Real.rpow_nonneg ht p)
      rw [Real.norm_of_nonneg hmin_nonneg]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (ha_le m) ht)
  have hψ_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ ψ t := by
    intro t ht
    exact add_nonneg (Real.rpow_nonneg ht p) (tsum_nonneg fun m =>
      le_min (mul_nonneg (ha_pos m).le ht) (Real.rpow_nonneg ht p))
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    intro u hu v hv huv
    refine add_le_add (Real.rpow_le_rpow hu huv hp_nonneg) ?_
    refine Summable.tsum_le_tsum (fun m => ?_) (hψ_summable hu) (hψ_summable hv)
    exact min_le_min (mul_le_mul_of_nonneg_left huv (ha_pos m).le)
      (Real.rpow_le_rpow hu huv hp_nonneg)
  have hψ_subadd : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ψ (u + v) ≤ ψ u + ψ v := by
    intro u v hu hv
    have hφ_sub : (u + v) ^ p ≤ u ^ p + v ^ p :=
      subadditive_of_concaveOn (Real.concaveOn_rpow hp_nonneg hp_le_one)
        (Real.zero_rpow hp_pos.ne') hu hv
    have hm_sub : ∀ m : ℕ, min (a_fn m * (u + v)) ((u + v) ^ p) ≤
        min (a_fn m * u) (u ^ p) + min (a_fn m * v) (v ^ p) := by
      intro m
      have hc_lin : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => a_fn m * x) := by
        refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => ?_⟩
        simp only [smul_eq_mul]
        exact le_of_eq (by ring)
      have hc_min : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => min (a_fn m * x) (x ^ p)) :=
        concaveOn_min hc_lin (Real.concaveOn_rpow hp_nonneg hp_le_one)
      have h0 : min (a_fn m * (0 : ℝ)) ((0 : ℝ) ^ p) = 0 := by
        simp [Real.zero_rpow hp_pos.ne']
      exact subadditive_of_concaveOn hc_min h0 hu hv
    have hsum_sub : ∑' m : ℕ, min (a_fn m * (u + v)) ((u + v) ^ p) ≤
        ∑' m : ℕ, min (a_fn m * u) (u ^ p) + ∑' m : ℕ, min (a_fn m * v) (v ^ p) := by
      rw [← (hψ_summable hu).tsum_add (hψ_summable hv)]
      exact Summable.tsum_le_tsum hm_sub (hψ_summable (add_nonneg hu hv))
        ((hψ_summable hu).add (hψ_summable hv))
    dsimp [ψ]
    linarith
  have hψ_meas : Measurable ψ := by
    have hpow : Measurable (fun t : ℝ => t ^ p) := measurable_id.pow_const p
    have hm : ∀ m : ℕ, Measurable (fun t : ℝ => min (a_fn m * t) (t ^ p)) := fun m =>
      (measurable_const.mul measurable_id).min hpow
    exact hpow.add (Measurable.tsum hm)
  have hψ_int : ∀ s ∈ S,
      ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ < ⊤ := by
    intro s hs
    let u : Ω → ℝ := fun x => (l1Norm (cocycle C s x) : ℝ) / c₀
    have hu_nonneg : ∀ x, 0 ≤ u x := fun x => div_nonneg (Nat.cast_nonneg _) hc₀_pos.le
    have hu_meas : Measurable u :=
      ((measurable_fin_int fun η : Fin a → ℤ => (l1Norm η : ℝ)).comp
        (measurable_cocycle C s)).div_const c₀
    have h_eq : (fun x => ENNReal.ofReal (ψ (u x))) =
        fun x => ENNReal.ofReal ((u x) ^ p) +
          ∑' m : ℕ, ENNReal.ofReal (min (a_fn m * u x) ((u x) ^ p)) := by
      ext x
      have h1 : 0 ≤ (u x) ^ p := Real.rpow_nonneg (hu_nonneg x) p
      have h2 : 0 ≤ ∑' m : ℕ, min (a_fn m * u x) ((u x) ^ p) :=
        tsum_nonneg fun m => le_min (mul_nonneg (ha_pos m).le (hu_nonneg x)) h1
      dsimp [ψ]
      rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_tsum_of_nonneg
        (fun m => le_min (mul_nonneg (ha_pos m).le (hu_nonneg x)) h1) (hψ_summable (hu_nonneg x))]
    change ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ (u x)) ∂μ < ⊤
    rw [h_eq, lintegral_add_left ((hu_meas.pow_const p).ennreal_ofReal)]
    refine ENNReal.add_lt_top.mpr ⟨h_norm_int s hs, ?_⟩
    rw [lintegral_tsum fun m =>
      (((hu_meas.const_mul _).min (hu_meas.pow_const p)).ennreal_ofReal).aemeasurable]
    have h_geom_sum : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))) ≤ 1 := by
      have hsum_real : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) :=
        summable_geometric_two.comp_injective Nat.succ_injective
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_real, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have htsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_two]
        norm_num
      linarith
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ha_int m s hs)
      (lt_of_le_of_lt h_geom_sum ENNReal.one_lt_top)
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    simp [Real.zero_rpow hp_pos.ne']
  refine ⟨ψ, hψ0, @hψ_nonneg, hψ_mono, @hψ_subadd, hψ_meas, hψ_int, ?_⟩
  intro K hK_pos
  let a_min : ℝ := (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK_pos⟩ a_fn
  have ha_min_pos : 0 < a_min := by
    obtain ⟨m₀, _, hm₀_eq⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr hK_pos⟩ a_fn
    dsimp [a_min]
    rw [hm₀_eq]
    exact ha_pos m₀
  let tK : ℝ := max 1 ((1 / a_min) ^ (1 / (1 - p)))
  have htK_ge1 : 1 ≤ tK := le_max_left _ _
  have htK_pow : ∀ m ∈ Finset.range K, tK ^ p ≤ a_fn m * tK := by
    intro m hm
    have hm_ge : a_min ≤ a_fn m := Finset.inf'_le a_fn hm
    have htK_pos : 0 < tK := lt_of_lt_of_le zero_lt_one htK_ge1
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hpow_ge : 1 / a_min ≤ tK ^ (1 - p) := by
      have hbase : (1 / a_min) ^ (1 / (1 - p)) ≤ tK := le_max_right _ _
      have hpow := Real.rpow_le_rpow (by positivity) hbase h1mp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mp_pos.ne', Real.rpow_one] at hpow
    have h_eq : tK = tK ^ (1 - p) * tK ^ p := by
      rw [← Real.rpow_add htK_pos]
      simp
    calc
      tK ^ p = 1 * tK ^ p := (one_mul _).symm
      _ ≤ (a_fn m * tK ^ (1 - p)) * tK ^ p := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htK_pos.le p)
        calc
          (1 : ℝ) = a_min * (1 / a_min) := by field_simp
          _ ≤ a_fn m * tK ^ (1 - p) :=
            mul_le_mul hm_ge hpow_ge (by positivity) (ha_pos m).le
      _ = a_fn m * (tK ^ (1 - p) * tK ^ p) := by ring
      _ = a_fn m * tK := by rw [← h_eq]
  refine ⟨tK, htK_ge1, ?_⟩
  have hsumm : Summable fun m : ℕ => min (a_fn m * tK) (tK ^ p) :=
    hψ_summable (zero_le_one.trans htK_ge1)
  have hfin_le : ∑ m ∈ Finset.range K, min (a_fn m * tK) (tK ^ p) ≤
      ∑' m : ℕ, min (a_fn m * tK) (tK ^ p) :=
    hsumm.sum_le_tsum (Finset.range K) fun m _ =>
      le_min (mul_nonneg (ha_pos m).le (zero_le_one.trans htK_ge1))
        (Real.rpow_nonneg (zero_le_one.trans htK_ge1) p)
  have hfin_eq : ∑ m ∈ Finset.range K, min (a_fn m * tK) (tK ^ p) = (K : ℝ) * tK ^ p := by
    have hcongr : ∑ m ∈ Finset.range K, min (a_fn m * tK) (tK ^ p) =
        ∑ _m ∈ Finset.range K, tK ^ p :=
      Finset.sum_congr rfl fun m hm => min_eq_right (htK_pow m hm)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [ψ]
  linarith

lemma exists_lin_bound {b a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : MECoupling b a Ω μ) {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (ψ : ℝ → ℝ) (hψ0 : ψ 0 = 0) (hψ_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ ψ t)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_subadd : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ψ (u + v) ≤ ψ u + ψ v)
    (hψ_meas : Measurable ψ)
    (hψ_int : ∀ j : Fin b,
      (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C (Pi.single j (1 : ℤ)) x) : ℝ) / c₀)) ∂μ < ⊤) ∧
      (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C (-Pi.single j (1 : ℤ)) x) : ℝ) / c₀)) ∂μ < ⊤)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (γ : Fin b → ℤ), l1Norm γ ≤ n →
      ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀)) ∂μ ≤
        (n : ENNReal) * (ENNReal.ofReal B * μ C.XΛ) := by
  let posGens : Finset (Fin b → ℤ) := Finset.univ.image fun j : Fin b => Pi.single j (1 : ℤ)
  let negGens : Finset (Fin b → ℤ) := Finset.univ.image fun j : Fin b => -Pi.single j (1 : ℤ)
  let S : Finset (Fin b → ℤ) := posGens ∪ negGens
  have hS_int : ∀ s ∈ S,
      ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ < ⊤ := by
    intro s hs
    rcases Finset.mem_union.mp hs with hpos | hneg
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpos
      exact (hψ_int j).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hneg
      exact (hψ_int j).2
  let B : ℝ := 1 + (∑ s ∈ S,
    (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ).toReal) /
      (μ C.XΛ).toReal
  have hμXΛ_pos : 0 < (μ C.XΛ).toReal :=
    ENNReal.toReal_pos C.pos_XΛ.ne' C.lt_top_XΛ.ne
  have hB_pos : 0 < B := by
    have hsum_nonneg : 0 ≤ ∑ s ∈ S,
        (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    dsimp [B]
    positivity
  have h_gen_le : ∀ s ∈ S,
      ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ ≤
        ENNReal.ofReal B * μ C.XΛ := by
    intro s hs
    have hne : ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ ≠ ⊤ :=
      (hS_int s hs).ne
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_toReal C.lt_top_XΛ.ne,
        ← ENNReal.ofReal_mul hB_pos.le]
    apply ENNReal.ofReal_le_ofReal
    have hsingle : (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) ∂μ).toReal ≤
        ∑ s' ∈ S,
          (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s' x) : ℝ) / c₀)) ∂μ).toReal :=
      Finset.single_le_sum (f := fun s' =>
        (∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C s' x) : ℝ) / c₀)) ∂μ).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hs
    dsimp [B]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hμXΛ_pos.ne']
    linarith
  refine ⟨B, hB_pos, fun n => ?_⟩
  induction n with
  | zero =>
    intro γ hγ
    have hγ0 : γ = 0 := by
      ext i
      have hi : (γ i).natAbs = 0 := by
        have h1 : (γ i).natAbs ≤ ∑ j : Fin b, (γ j).natAbs :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (γ j).natAbs) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (h1.trans hγ)
      exact Int.natAbs_eq_zero.mp hi
    subst hγ0
    have h_ae0 : ∀ᵐ x ∂(μ.restrict C.XΛ),
        ENNReal.ofReal (ψ ((l1Norm (cocycle C 0 x) : ℝ) / c₀)) = 0 := by
      filter_upwards [ae_restrict_mem C.measurable_XΛ] with x hx
      have hc0 : cocycle C 0 x = 0 := by
        apply cocycle_eq_of_mem
        rwa [C.actΓ_zero, C.actΛ_zero]
      simp [hc0, l1Norm_zero, hψ0]
    rw [lintegral_congr_ae h_ae0, lintegral_zero]
    simp
  | succ n ih =>
    intro γ hγ
    rcases le_or_gt (l1Norm γ) n with hle | hgt
    · refine (ih γ hle).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      exact_mod_cast Nat.le_succ n
    · have hpos_norm : 0 < l1Norm γ := Nat.lt_of_le_of_lt (Nat.zero_le n) hgt
      have hj_ex : ∃ j : Fin b, γ j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : l1Norm γ = 0 := by simp [l1Norm, hall]
        omega
      obtain ⟨j, hj⟩ := hj_ex
      let s : Fin b → ℤ := if 0 < γ j then Pi.single j (1 : ℤ) else -Pi.single j (1 : ℤ)
      have hs_mem : s ∈ S := by
        dsimp [s, S, posGens, negGens]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hstep_norm : l1Norm (γ - s) ≤ n := by
        have hrest : ∑ i ∈ Finset.univ.erase j, (γ i - s i).natAbs =
            ∑ i ∈ Finset.univ.erase j, (γ i).natAbs := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          dsimp [s]
          split_ifs <;> simp [Pi.single_eq_of_ne hij]
        have hdecr : l1Norm (γ - s) + 1 = l1Norm γ := by
          simp only [l1Norm, Pi.sub_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ (fun i => (γ i).natAbs) (Finset.mem_univ j), hrest]
          dsimp [s]
          split_ifs with hpos
          · simp only [Pi.single_eq_same]
            have hj_eq : (γ j - 1).natAbs + 1 = (γ j).natAbs := by omega
            omega
          · simp only [Pi.neg_apply, Pi.single_eq_same, sub_neg_eq_add]
            have hj_eq : (γ j + 1).natAbs + 1 = (γ j).natAbs := by omega
            omega
        omega
      have hγ_eq : γ = (γ - s) + s := (sub_add_cancel γ s).symm
      have hpoint : ∀ x : Ω, ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀)) ≤
          ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀)) +
            ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) := by
        intro x
        have h1 : cocycle C γ x = cocycle C (γ - s) (indΓ C s x) + cocycle C s x := by
          conv_lhs => rw [hγ_eq, cocycle_add]
        have h2 : (l1Norm (cocycle C γ x) : ℝ) / c₀ ≤
            (l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀ +
              (l1Norm (cocycle C s x) : ℝ) / c₀ := by
          rw [← add_div, h1]
          exact div_le_div_of_nonneg_right (by exact_mod_cast l1Norm_add_le _ _) hc₀_pos.le
        have h3 : ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀) ≤
            ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀) +
              ψ ((l1Norm (cocycle C s x) : ℝ) / c₀) := by
          refine (hψ_mono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) h2).trans
            (hψ_subadd (by positivity) (by positivity))
        calc
          ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀))
              ≤ ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀) +
                  ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) := ENNReal.ofReal_le_ofReal h3
          _ = ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀)) +
                ENNReal.ofReal (ψ ((l1Norm (cocycle C s x) : ℝ) / c₀)) :=
            ENNReal.ofReal_add (hψ_nonneg (by positivity)) (hψ_nonneg (by positivity))
      have hf1_meas : Measurable (fun x => ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) x) : ℝ) / c₀))) :=
        (hψ_meas.comp (((measurable_fin_int fun η : Fin a → ℤ => (l1Norm η : ℝ)).comp
          (measurable_cocycle C (γ - s))).div_const c₀)).ennreal_ofReal
      have hcomp_eq : ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀)) ∂μ =
          ∫⁻ y in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) y) : ℝ) / c₀)) ∂μ :=
        (measurePreserving_indΓ C s).lintegral_comp hf1_meas
      refine (lintegral_mono hpoint).trans ?_
      have hmeas_comp : Measurable (fun x =>
          ENNReal.ofReal (ψ ((l1Norm (cocycle C (γ - s) (indΓ C s x)) : ℝ) / c₀))) :=
        hf1_meas.comp (measurable_indΓ C s)
      rw [lintegral_add_left hmeas_comp, hcomp_eq]
      calc
        _ ≤ (n : ENNReal) * (ENNReal.ofReal B * μ C.XΛ) + ENNReal.ofReal B * μ C.XΛ :=
          add_le_add (ih (γ - s) hstep_norm) (h_gen_le s hs_mem)
        _ = ((n + 1 : ℕ) : ENNReal) * (ENNReal.ofReal B * μ C.XΛ) := by
          push_cast
          ring

end OMAArxiv241107689

open OMAArxiv241107689 OMA.S_arxiv_2411_07689 MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2411_07689.main) := by
  rintro ⟨k, l, hk, hl, Ω, _, μ, C, hC⟩
  let b : ℕ := k + l
  let p : ℝ := (k : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := Nat.add_pos_left hk l
  have hp_pos : 0 < p := by
    dsimp [p, b]
    positivity
  have hp_lt_one : p < 1 := by
    dsimp [p, b]
    rw [div_lt_one (by exact_mod_cast hb_pos)]
    exact_mod_cast Nat.lt_add_of_pos_right hl
  have hp_nonneg : 0 ≤ p := hp_pos.le
  -- Finite generating set S = {± e_i} of Fin b → ℤ
  let posGens : Finset (Fin b → ℤ) := Finset.univ.image fun j : Fin b => Pi.single j (1 : ℤ)
  let negGens : Finset (Fin b → ℤ) := Finset.univ.image fun j : Fin b => -Pi.single j (1 : ℤ)
  let S : Finset (Fin b → ℤ) := posGens ∪ negGens
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hb_pos⟩ 1, Finset.mem_union_left _ ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- Normalize scaling constant c₀ across S
  have hc_exists : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s ∈ S,
      ∫⁻ x in C.XΛ, ENNReal.ofReal (((l1Norm (cocycle C s x) : ℝ) / c₀) ^ p) ∂μ < ⊤ := by
    choose c_fn hc_pos hc_int using hC
    let c₀ : ℝ := S.sup' hS_ne c_fn
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨s₀, hs₀⟩ := hS_ne
      exact (hc_pos s₀).trans_le (Finset.le_sup' c_fn hs₀)
    refine ⟨c₀, hc₀_pos, fun s hs => ?_⟩
    have hcs_le : c_fn s ≤ c₀ := Finset.le_sup' c_fn hs
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hc_int s)
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow
    · positivity
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hc_pos s) hcs_le
    · exact hp_nonneg
  obtain ⟨c₀, hc₀_pos, h_norm_int⟩ := hc_exists
  obtain ⟨ψ, hψ0, hψ_nonneg, hψ_mono, hψ_subadd, hψ_meas, hψ_int, htK_fn⟩ :=
    exists_subadd_upgrade C hp_pos hp_lt_one hc₀_pos S hS_ne h_norm_int
  obtain ⟨B, hB_pos, h_lin_bound⟩ := exists_lin_bound C hc₀_pos ψ hψ0 hψ_nonneg hψ_mono hψ_subadd hψ_meas
    fun j => ⟨hψ_int _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      hψ_int _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  -- Fundamental domain finite cover F and contradiction via K and t_K
  obtain ⟨F, hF⟩ := exists_finset_XΛ_cover C
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * B * (b : ℝ)) * (4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k + 1))
  have hK_pos : 0 < K := by
    have hpos : (0 : ℝ) < (2 * B * (b : ℝ)) * (4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k + 1) := by
      positivity
    exact_mod_cast hpos.trans hK
  obtain ⟨tK, htK_ge1, hψ_tK⟩ := htK_fn K hK_pos
  have htK_pos : 0 < tK := lt_of_lt_of_le zero_lt_one htK_ge1
  have hψ_tK_pos : 0 < ψ tK := by
    have : 0 < (K + 1 : ℝ) * tK ^ p := by positivity
    exact lt_of_lt_of_le this hψ_tK
  let n : ℕ := Nat.floor (ψ tK / (2 * B))
  let q : ℕ := n / b
  let R : ℕ := Nat.floor (c₀ * tK)
  let S_G : Finset (Fin b → ℤ) := posBoxFinset b q
  let P_F : Finset (Fin b → ℤ) := (S_G ×ˢ F).image fun pair => pair.2 - pair.1
  let U : Set Ω := ⋃ η ∈ boxFinset k R, C.actΛ η ⁻¹' C.XΛ
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun η _ => (C.mpΛ η).measurable C.measurable_XΛ
  have hU_bound : μ U ≤ (((2 * R + 1) ^ k : ℕ) : ENNReal) * μ C.XΛ := by
    refine (measure_biUnion_finset_le (boxFinset k R) fun η => C.actΛ η ⁻¹' C.XΛ).trans ?_
    have hpiece : ∀ η : Fin k → ℤ, μ (C.actΛ η ⁻¹' C.XΛ) = μ C.XΛ := fun η =>
      (C.mpΛ η).measure_preimage C.measurable_XΛ.nullMeasurableSet
    simp_rw [hpiece, Finset.sum_const, nsmul_eq_mul, card_boxFinset]
    exact le_rfl
  let Z_F : Set Ω := C.XΛ ∩ ⋃ δ ∈ F, C.actΓ δ ⁻¹' C.XΓ
  have hZF_meas : MeasurableSet Z_F :=
    C.measurable_XΛ.inter (Finset.measurableSet_biUnion _ fun δ _ => (C.mpΓ δ).measurable C.measurable_XΓ)
  -- For every γ ∈ S_G, μ(A_γ ∩ Z_F) ≥ 1/4 * μ(XΛ) and translates fit in U ∩ (δ - γ)⁻¹ XΓ
  have hγ_lower : ∀ γ ∈ S_G,
      (1 / 4 : ENNReal) * μ C.XΛ ≤
        ∑ δ ∈ F, μ (U ∩ C.actΓ (δ - γ) ⁻¹' C.XΓ) := by
    intro γ hγ
    have hl1_le_n : l1Norm γ ≤ n := by
      have h1 : l1Norm γ ≤ b * q := l1Norm_le_of_mem_posBoxFinset hγ
      exact h1.trans (Nat.mul_div_le n b)
    let A_γ : Set Ω := C.XΛ ∩ {x | l1Norm (cocycle C γ x) ≤ R}
    have hA_meas : MeasurableSet A_γ := by
      refine C.measurable_XΛ.inter ?_
      have hset : {x | l1Norm (cocycle C γ x) ≤ R} =
          (fun x => l1Norm (cocycle C γ x)) ⁻¹' {m : ℕ | m ≤ R} := rfl
      rw [hset]
      exact ((measurable_fin_int (l1Norm (d := k))).comp
        (measurable_cocycle C γ)) MeasurableSet.of_discrete
    have hA_sub : A_γ ⊆ C.XΛ := Set.inter_subset_left
    have hA_compl_le : μ (C.XΛ \ A_γ) ≤ (1 / 2 : ENNReal) * μ C.XΛ := by
      have h_sub_ge : C.XΛ \ A_γ ⊆ {x ∈ C.XΛ | ENNReal.ofReal (ψ tK) ≤
          ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀))} := by
        intro x ⟨hxX, hxnA⟩
        refine ⟨hxX, ENNReal.ofReal_le_ofReal (hψ_mono (Set.mem_Ici.mpr (le_trans zero_le_one htK_ge1))
          (Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hc₀_pos.le)) ?_)⟩
        have hx_gt : R < l1Norm (cocycle C γ x) := by
          by_contra hle
          exact hxnA ⟨hxX, Nat.not_lt.mp hle⟩
        have hx_real : c₀ * tK < (l1Norm (cocycle C γ x) : ℝ) := by
          have hfl := Nat.lt_of_floor_lt hx_gt
          exact hfl
        exact (lt_div_iff₀' hc₀_pos).mpr hx_real |>.le
      have h_markov : ENNReal.ofReal (ψ tK) * μ (C.XΛ \ A_γ) ≤
          ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀)) ∂μ := by
        have h_meas_psi : Measurable (fun x => ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀))) :=
          (hψ_meas.comp (((measurable_fin_int fun η : Fin k → ℤ => (l1Norm η : ℝ)).comp
            (measurable_cocycle C γ)).div_const c₀)).ennreal_ofReal
        have h1 := mul_meas_ge_le_lintegral₀ (μ := μ.restrict C.XΛ)
          h_meas_psi.aemeasurable (ENNReal.ofReal (ψ tK))
        calc
          ENNReal.ofReal (ψ tK) * μ (C.XΛ \ A_γ)
              ≤ ENNReal.ofReal (ψ tK) * (μ.restrict C.XΛ) {x | ENNReal.ofReal (ψ tK) ≤
                  ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀))} := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [Measure.restrict_apply']
            · refine measure_mono fun x hx => ?_
              obtain ⟨hxX, hxge⟩ := h_sub_ge hx
              exact ⟨hxge, hxX⟩
            · exact C.measurable_XΛ
          _ ≤ ∫⁻ x in C.XΛ, ENNReal.ofReal (ψ ((l1Norm (cocycle C γ x) : ℝ) / c₀)) ∂μ := h1
      have hhalf_eq : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ENNReal) = (1 : ENNReal) / (2 : ENNReal) from rfl,
            ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      have hn_le : (n : ENNReal) * ENNReal.ofReal B ≤ (1 / 2 : ENNReal) * ENNReal.ofReal (ψ tK) := by
        have hn_real : (n : ℝ) * B ≤ (1 / 2 : ℝ) * ψ tK := by
          have hfl : (n : ℝ) * (2 * B) ≤ ψ tK :=
            (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
          linarith
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            hhalf_eq, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hn_real
      have h_tot : ENNReal.ofReal (ψ tK) * μ (C.XΛ \ A_γ) ≤
          ENNReal.ofReal (ψ tK) * ((1 / 2 : ENNReal) * μ C.XΛ) := by
        calc
          ENNReal.ofReal (ψ tK) * μ (C.XΛ \ A_γ)
              ≤ (n : ENNReal) * (ENNReal.ofReal B * μ C.XΛ) := h_markov.trans (h_lin_bound n γ hl1_le_n)
          _ = ((n : ENNReal) * ENNReal.ofReal B) * μ C.XΛ := by ring
          _ ≤ ((1 / 2 : ENNReal) * ENNReal.ofReal (ψ tK)) * μ C.XΛ :=
            mul_le_mul_of_nonneg_right hn_le zero_le
          _ = ENNReal.ofReal (ψ tK) * ((1 / 2 : ENNReal) * μ C.XΛ) := by ring
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hψ_tK_pos).ne'
        ENNReal.ofReal_ne_top).mp h_tot
    have hA_ge : (1 / 2 : ENNReal) * μ C.XΛ ≤ μ A_γ := by
      have hsplit : μ A_γ + μ (C.XΛ \ A_γ) = μ C.XΛ := by
        simpa [Set.inter_eq_right.mpr hA_sub] using measure_inter_add_sdiff C.XΛ hA_meas
      have hne : μ (C.XΛ \ A_γ) ≠ ⊤ :=
        ((measure_mono (Set.sdiff_subset : C.XΛ \ A_γ ⊆ C.XΛ)).trans_lt C.lt_top_XΛ).ne
      have h12 : (1 / 2 : ENNReal) * μ C.XΛ + (1 / 2 : ENNReal) * μ C.XΛ = μ C.XΛ := by
        rw [← add_mul, ENNReal.add_halves, one_mul]
      have hle : (1 / 2 : ENNReal) * μ C.XΛ + μ (C.XΛ \ A_γ) ≤ μ A_γ + μ (C.XΛ \ A_γ) := by
        rw [hsplit]
        calc
          (1 / 2 : ENNReal) * μ C.XΛ + μ (C.XΛ \ A_γ)
              ≤ (1 / 2 : ENNReal) * μ C.XΛ + (1 / 2 : ENNReal) * μ C.XΛ := by gcongr
          _ = μ C.XΛ := h12
      exact ENNReal.le_of_add_le_add_right hne hle
    have hAZ_ge : (1 / 4 : ENNReal) * μ C.XΛ ≤ μ (A_γ ∩ Z_F) := by
      have huni : μ (A_γ ∪ Z_F) + μ (A_γ ∩ Z_F) = μ A_γ + μ Z_F :=
        measure_union_add_inter A_γ hZF_meas
      have huni_le : μ (A_γ ∪ Z_F) ≤ μ C.XΛ :=
        measure_mono (Set.union_subset hA_sub Set.inter_subset_left)
      have hsum_ge : (1 / 4 : ENNReal) * μ C.XΛ + μ C.XΛ ≤ μ A_γ + μ Z_F := by
        have h14_coef : (1 / 4 : ENNReal) + 1 = (1 / 2 : ENNReal) + (3 / 4 : ENNReal) := by
          have hc1 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
            rw [show (1 / 4 : ENNReal) = (1 : ENNReal) / (4 : ENNReal) from rfl,
                ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          have hc2 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [show (1 / 2 : ENNReal) = (1 : ENNReal) / (2 : ENNReal) from rfl,
                ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          have hc3 : (3 / 4 : ENNReal) = ENNReal.ofReal (3 / 4 : ℝ) := by
            rw [show (3 / 4 : ENNReal) = (3 : ENNReal) / (4 : ENNReal) from rfl,
                ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          rw [hc1, hc2, hc3, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        have h14 : (1 / 4 : ENNReal) * μ C.XΛ + μ C.XΛ =
            (1 / 2 : ENNReal) * μ C.XΛ + (3 / 4 : ENNReal) * μ C.XΛ := by
          calc
            (1 / 4 : ENNReal) * μ C.XΛ + μ C.XΛ = ((1 / 4 : ENNReal) + 1) * μ C.XΛ := by
              rw [add_mul, one_mul]
            _ = ((1 / 2 : ENNReal) + (3 / 4 : ENNReal)) * μ C.XΛ := by rw [h14_coef]
            _ = (1 / 2 : ENNReal) * μ C.XΛ + (3 / 4 : ENNReal) * μ C.XΛ := by rw [add_mul]
        rw [h14]
        exact add_le_add hA_ge hF
      have hadd : (1 / 4 : ENNReal) * μ C.XΛ + μ (A_γ ∪ Z_F) ≤
          μ (A_γ ∩ Z_F) + μ (A_γ ∪ Z_F) := by
        rw [add_comm (μ (A_γ ∩ Z_F)), huni]
        calc
          (1 / 4 : ENNReal) * μ C.XΛ + μ (A_γ ∪ Z_F)
              ≤ (1 / 4 : ENNReal) * μ C.XΛ + μ C.XΛ := by gcongr
          _ ≤ μ A_γ + μ Z_F := hsum_ge
      have hne_uni : μ (A_γ ∪ Z_F) ≠ ⊤ := (huni_le.trans_lt C.lt_top_XΛ).ne
      exact ENNReal.le_of_add_le_add_right hne_uni hadd
    have h_part_AZ : A_γ ∩ Z_F = ⋃ δ ∈ F, (A_γ ∩ C.actΓ δ ⁻¹' C.XΓ) := by
      ext ω
      simp [Z_F, Set.mem_inter_iff, Set.mem_iUnion]
      tauto
    have h_disj_AZ : (↑F : Set (Fin b → ℤ)).PairwiseDisjoint (fun δ => A_γ ∩ C.actΓ δ ⁻¹' C.XΓ) := by
      intro δ₁ _ δ₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact hne ((C.domΓ ω).unique h1 h2)
    have h_meas_AZ : ∀ δ ∈ F, MeasurableSet (A_γ ∩ C.actΓ δ ⁻¹' C.XΓ) := fun δ _ =>
      hA_meas.inter ((C.mpΓ δ).measurable C.measurable_XΓ)
    refine hAZ_ge.trans ?_
    rw [h_part_AZ, measure_biUnion_finset h_disj_AZ h_meas_AZ]
    refine Finset.sum_le_sum fun δ _ => ?_
    have h_pre_eq : μ (A_γ ∩ C.actΓ δ ⁻¹' C.XΓ) =
        μ (C.actΓ γ ⁻¹' (C.actΓ (-γ) ⁻¹' (A_γ ∩ C.actΓ δ ⁻¹' C.XΓ))) := by
      have hset : C.actΓ γ ⁻¹' (C.actΓ (-γ) ⁻¹' (A_γ ∩ C.actΓ δ ⁻¹' C.XΓ)) =
          A_γ ∩ C.actΓ δ ⁻¹' C.XΓ := by
        ext ω
        simp [actΓ_neg]
      rw [hset]
    rw [h_pre_eq, (C.mpΓ γ).measure_preimage ?_]
    · refine measure_mono fun ω hω => ?_
      simp only [Set.mem_preimage, Set.mem_inter_iff] at hω
      have hx_l1 : l1Norm (cocycle C γ (C.actΓ (-γ) ω)) ≤ R := hω.1.2
      have hδ : C.actΓ δ (C.actΓ (-γ) ω) ∈ C.XΓ := hω.2
      refine ⟨?_, ?_⟩
      · refine Set.mem_iUnion.mpr ⟨cocycle C γ (C.actΓ (-γ) ω),
          Set.mem_iUnion.mpr ⟨mem_boxFinset_of_l1Norm_le hx_l1, ?_⟩⟩
        have hspec := cocycle_spec C γ (C.actΓ (-γ) ω)
        rwa [actΓ_pos_neg] at hspec
      · change C.actΓ (δ - γ) ω ∈ C.XΓ
        have h_act : C.actΓ (δ - γ) ω = C.actΓ δ (C.actΓ (-γ) ω) := by
          rw [sub_eq_add_neg, C.actΓ_add]
        rwa [h_act]
    · exact ((C.mpΓ (-γ)).measurable (hA_meas.inter ((C.mpΓ δ).measurable C.measurable_XΓ))).nullMeasurableSet
  -- Combine over S_G × F and fiber over ζ = δ - γ ∈ P_F
  have h_sum_left : ((S_G.card : ℕ) : ENNReal) * ((1 / 4 : ENNReal) * μ C.XΛ) ≤
      ∑ γ ∈ S_G, ∑ δ ∈ F, μ (U ∩ C.actΓ (δ - γ) ⁻¹' C.XΓ) := by
    calc
      ((S_G.card : ℕ) : ENNReal) * ((1 / 4 : ENNReal) * μ C.XΛ)
          = ∑ _γ ∈ S_G, (1 / 4 : ENNReal) * μ C.XΛ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ S_G, ∑ δ ∈ F, μ (U ∩ C.actΓ (δ - γ) ⁻¹' C.XΓ) :=
        Finset.sum_le_sum hγ_lower
  have h_sum_prod : (∑ γ ∈ S_G, ∑ δ ∈ F, μ (U ∩ C.actΓ (δ - γ) ⁻¹' C.XΓ)) =
      ∑ p ∈ S_G ×ˢ F, μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ) :=
    (Finset.sum_product S_G F (fun p : (Fin b → ℤ) × (Fin b → ℤ) =>
      μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ))).symm
  have h_fiber : (∑ p ∈ S_G ×ˢ F, μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ)) =
      ∑ ζ ∈ P_F, ∑ p ∈ S_G ×ˢ F with p.2 - p.1 = ζ, μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
  have h_fiber_le : (∑ ζ ∈ P_F, ∑ p ∈ S_G ×ˢ F with p.2 - p.1 = ζ,
      μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ)) ≤
      (F.card : ENNReal) * ∑ ζ ∈ P_F, μ (U ∩ C.actΓ ζ ⁻¹' C.XΓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ζ _ => ?_
    have hcongr : ∑ p ∈ S_G ×ˢ F with p.2 - p.1 = ζ, μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ) =
        ∑ _p ∈ (S_G ×ˢ F).filter (fun p => p.2 - p.1 = ζ), μ (U ∩ C.actΓ ζ ⁻¹' C.XΓ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hcard_le : ((S_G ×ˢ F).filter fun p => p.2 - p.1 = ζ).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      · intro p₁ hp₁ p₂ hp₂ hsnd
        have h1 : p₁.2 - p₁.1 = ζ := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.2 - p₂.1 = ζ := (Finset.mem_filter.mp hp₂).2
        have h1_eq : p₁.1 = p₁.2 - ζ := by rw [← h1]; abel
        have h2_eq : p₂.1 = p₂.2 - ζ := by rw [← h2]; abel
        have hfst : p₁.1 = p₂.1 := h1_eq.trans (by rw [hsnd]; exact h2_eq.symm)
        exact Prod.ext hfst hsnd
    exact_mod_cast hcard_le
  have h_PF_disj : (↑P_F : Set (Fin b → ℤ)).PairwiseDisjoint (fun ζ => U ∩ C.actΓ ζ ⁻¹' C.XΓ) := by
    intro ζ₁ _ ζ₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact hne ((C.domΓ ω).unique h1 h2)
  have h_PF_meas : ∀ ζ ∈ P_F, MeasurableSet (U ∩ C.actΓ ζ ⁻¹' C.XΓ) := fun ζ _ =>
    hU_meas.inter ((C.mpΓ ζ).measurable C.measurable_XΓ)
  have h_sum_PF_le : (∑ ζ ∈ P_F, μ (U ∩ C.actΓ ζ ⁻¹' C.XΓ)) ≤ μ U := by
    rw [← measure_biUnion_finset h_PF_disj h_PF_meas]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  have h_final_ennreal : ((S_G.card : ℕ) : ENNReal) * ((1 / 4 : ENNReal) * μ C.XΛ) ≤
      (F.card : ENNReal) * ((((2 * R + 1) ^ k : ℕ) : ENNReal) * μ C.XΛ) := by
    calc
      ((S_G.card : ℕ) : ENNReal) * ((1 / 4 : ENNReal) * μ C.XΛ)
          ≤ ∑ γ ∈ S_G, ∑ δ ∈ F, μ (U ∩ C.actΓ (δ - γ) ⁻¹' C.XΓ) := h_sum_left
      _ = ∑ ζ ∈ P_F, ∑ p ∈ S_G ×ˢ F with p.2 - p.1 = ζ, μ (U ∩ C.actΓ (p.2 - p.1) ⁻¹' C.XΓ) := by
        rw [h_sum_prod, h_fiber]
      _ ≤ (F.card : ENNReal) * ∑ ζ ∈ P_F, μ (U ∩ C.actΓ ζ ⁻¹' C.XΓ) := h_fiber_le
      _ ≤ (F.card : ENNReal) * μ U := mul_le_mul_of_nonneg_left h_sum_PF_le (by positivity)
      _ ≤ (F.card : ENNReal) * ((((2 * R + 1) ^ k : ℕ) : ENNReal) * μ C.XΛ) :=
        mul_le_mul_of_nonneg_left hU_bound (by positivity)
  have h_cancel : ((S_G.card : ℕ) : ENNReal) * (1 / 4 : ENNReal) ≤
      (F.card : ENNReal) * (((2 * R + 1) ^ k : ℕ) : ENNReal) := by
    refine (ENNReal.mul_le_mul_iff_left C.pos_XΛ.ne' C.lt_top_XΛ.ne).mp ?_
    simpa [mul_assoc] using h_final_ennreal
  have h_real_ineq : ((q + 1 : ℕ) : ℝ) ^ b ≤
      4 * (F.card : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ k := by
    have hcardG : S_G.card = (q + 1) ^ b := card_posBoxFinset b q
    rw [hcardG] at h_cancel
    have h_toReal := ENNReal.toReal_mono (by finiteness) h_cancel
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_toReal
    have h14 : (1 / 4 : ENNReal).toReal = 1 / 4 := by norm_num
    rw [h14] at h_toReal
    push_cast at h_toReal ⊢
    linarith
  -- Lower bound LHS by ((K + 1) / (2 * B * b))^b * tK^k and upper bound RHS by 4 * F.card * (2 * c₀ + 1)^k * tK^k
  have h_q_lb : ψ tK / (2 * B * (b : ℝ)) < ((q + 1 : ℕ) : ℝ) := by
    have h_div_lt : ψ tK / (2 * B) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h_nat : n + 1 ≤ b * (q + 1) := by
      have hdiv := Nat.div_add_mod n b
      have hmod := Nat.mod_lt n hb_pos
      dsimp [q]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h_nat_real : (n : ℝ) + 1 ≤ (b : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    have hb_real_pos : (0 : ℝ) < b := by exact_mod_cast hb_pos
    rw [div_lt_iff₀ (by positivity)]
    calc
      ψ tK = (ψ tK / (2 * B)) * (2 * B) := by field_simp
      _ < ((n : ℝ) + 1) * (2 * B) := mul_lt_mul_of_pos_right h_div_lt (by positivity)
      _ ≤ ((b : ℝ) * ((q + 1 : ℕ) : ℝ)) * (2 * B) :=
        mul_le_mul_of_nonneg_right h_nat_real (by positivity)
      _ = ((q + 1 : ℕ) : ℝ) * (2 * B * (b : ℝ)) := by ring
  have h_lhs_pow : ((K + 1 : ℝ) / (2 * B * (b : ℝ))) ^ b * tK ^ k ≤ ((q + 1 : ℕ) : ℝ) ^ b := by
    have htKp_b : (tK ^ p) ^ b = tK ^ k := by
      rw [← Real.rpow_natCast (tK ^ p) b, ← Real.rpow_mul htK_pos.le, ← Real.rpow_natCast tK k]
      congr 1
      dsimp [p]
      field_simp
    have h_base : ((K + 1 : ℝ) / (2 * B * (b : ℝ))) * tK ^ p ≤ ((q + 1 : ℕ) : ℝ) := by
      have h1 : (K + 1 : ℝ) * tK ^ p / (2 * B * (b : ℝ)) ≤ ψ tK / (2 * B * (b : ℝ)) :=
        div_le_div_of_nonneg_right hψ_tK (by positivity)
      calc
        ((K + 1 : ℝ) / (2 * B * (b : ℝ))) * tK ^ p
            = (K + 1 : ℝ) * tK ^ p / (2 * B * (b : ℝ)) := by ring
        _ ≤ ψ tK / (2 * B * (b : ℝ)) := h1
        _ ≤ ((q + 1 : ℕ) : ℝ) := h_q_lb.le
    calc
      ((K + 1 : ℝ) / (2 * B * (b : ℝ))) ^ b * tK ^ k
          = ((K + 1 : ℝ) / (2 * B * (b : ℝ))) ^ b * (tK ^ p) ^ b := by rw [htKp_b]
      _ = (((K + 1 : ℝ) / (2 * B * (b : ℝ))) * tK ^ p) ^ b := by rw [← mul_pow]
      _ ≤ ((q + 1 : ℕ) : ℝ) ^ b := pow_le_pow_left₀ (by positivity) h_base b
  have h_rhs_pow : 4 * (F.card : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ k ≤
      4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k * tK ^ k := by
    have hR_le : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * c₀ + 1) * tK := by
      have hfl : (R : ℝ) ≤ c₀ * tK := Nat.floor_le (by positivity)
      push_cast
      nlinarith
    have hpow : ((2 * R + 1 : ℕ) : ℝ) ^ k ≤ ((2 * c₀ + 1) * tK) ^ k :=
      pow_le_pow_left₀ (by positivity) hR_le k
    rw [mul_pow] at hpow
    calc
      4 * (F.card : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ k
          ≤ 4 * (F.card : ℝ) * ((2 * c₀ + 1) ^ k * tK ^ k) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k * tK ^ k := by ring
  have h_cancel_tK : ((K + 1 : ℝ) / (2 * B * (b : ℝ))) ^ b ≤
      4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k := by
    have h1 := h_lhs_pow.trans (h_real_ineq.trans h_rhs_pow)
    exact le_of_mul_le_mul_right h1 (pow_pos htK_pos k)
  have h_ratio_gt : 4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k + 1 < (K + 1 : ℝ) / (2 * B * (b : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_ratio_ge1 : 1 ≤ (K + 1 : ℝ) / (2 * B * (b : ℝ)) := by
    have : (0 : ℝ) ≤ 4 * (F.card : ℝ) * (2 * c₀ + 1) ^ k := by positivity
    linarith
  have h_pow_ge_self : (K + 1 : ℝ) / (2 * B * (b : ℝ)) ≤
      ((K + 1 : ℝ) / (2 * B * (b : ℝ))) ^ b := by
    simpa using pow_le_pow_right₀ h_ratio_ge1 hb_pos
  linarith
