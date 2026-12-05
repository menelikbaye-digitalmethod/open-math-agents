import OMAStatements.S_mo_103548

namespace OMA.P_mo_103548

noncomputable abbrev W : Type := (Cardinal.aleph 1).ord.ToType

noncomputable instance instTopW : TopologicalSpace W := Preorder.topology W
instance instOrderTopW : OrderTopology W := ⟨rfl⟩

instance instNoMaxW : NoMaxOrder W := by
  refine ⟨fun x => ?_⟩
  let o : Ordinal.{0} := (Ordinal.ToType.toOrd x).1
  have ho_lt : o < (Cardinal.aleph 1).ord := (Ordinal.ToType.toOrd x).2
  have ho_card : o.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord]
    exact ho_lt
  have hsucc_card : (o + 1).card < Cardinal.aleph 1 := by
    rw [Cardinal.lt_aleph_one_iff, Ordinal.card_add_one]
    exact Cardinal.add_le_aleph0.mpr ⟨ho_card, Cardinal.one_lt_aleph0.le⟩
  have hsucc_lt : o + 1 < (Cardinal.aleph 1).ord := Cardinal.lt_ord.mpr hsucc_card
  refine ⟨Ordinal.ToType.mk ⟨o + 1, hsucc_lt⟩, ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  change (Ordinal.ToType.toOrd x) < ⟨o + 1, hsucc_lt⟩
  exact Subtype.mk_lt_mk.mpr (lt_add_of_pos_right o zero_lt_one)

lemma isCompact_Iic_W (x : W) : IsCompact (Set.Iic x) := by
  by_contra hx
  obtain ⟨y, hy, hy_min⟩ := wellFounded_lt.has_min {y : W | ¬ IsCompact (Set.Iic y)} ⟨x, hx⟩
  apply hy
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  classical
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_Iic.mpr le_rfl))
  by_cases hmin : ∃ l, l < y
  · obtain ⟨l, hl, hIoc⟩ := exists_Ioc_subset_of_mem_nhds ((hU i₀).mem_nhds hi₀) hmin
    have hcomp_l : IsCompact (Set.Iic l) := by
      by_contra hl_nc
      exact hy_min l hl_nc hl
    rw [isCompact_iff_finite_subcover] at hcomp_l
    obtain ⟨t, ht⟩ := hcomp_l U hU (fun z hz => hcov (Set.mem_Iic.mpr (hz.trans hl.le)))
    refine ⟨insert i₀ t, fun z hz => ?_⟩
    rcases le_or_gt z l with hzl | hlz
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (ht hzl)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hzi⟩
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hIoc ⟨hlz, hz⟩⟩
  · push Not at hmin
    refine ⟨{i₀}, fun z hz => ?_⟩
    have hzy : z = y := le_antisymm hz (hmin z)
    subst hzy
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, hi₀⟩

lemma isBounded_W_prod (f : C(W × (ℕ → Bool), ℂ)) : Bornology.IsBounded (Set.range f) := by
  by_contra hnb
  have hnb_norm : ¬ BddAbove (Set.range fun p => ‖f p‖) := by
    intro ⟨M, hM⟩
    apply hnb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, fun _ ⟨p, hp⟩ => hp ▸ hM ⟨p, rfl⟩⟩
  have hex : ∀ n : ℕ, ∃ p : W × (ℕ → Bool), (n : ℝ) < ‖f p‖ := by
    intro n
    by_contra h
    push Not at h
    exact hnb_norm ⟨n, fun _ ⟨p, hp⟩ => hp ▸ h p⟩
  choose p hp using hex
  let β : Ordinal.{0} := ⨆ n : ℕ, (Ordinal.ToType.toOrd (p n).1).1
  have hβ_lt : β < (Cardinal.aleph 1).ord := by
    rw [Cardinal.lt_ord, Cardinal.lt_aleph_one_iff]
    have hcard : ∀ n : ℕ, ((Ordinal.ToType.toOrd (p n).1).1).card ≤ Cardinal.aleph0 := by
      intro n
      rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord]
      exact (Ordinal.ToType.toOrd (p n).1).2
    calc β.card ≤ Cardinal.sum (fun n : ℕ => ((Ordinal.ToType.toOrd (p n).1).1).card) :=
          Ordinal.card_iSup_le_sum_card _
      _ ≤ Cardinal.sum (fun _ : ℕ => Cardinal.aleph0) := Cardinal.sum_le_sum _ _ hcard
      _ = Cardinal.aleph0 * Cardinal.aleph0 := by simp [Cardinal.sum_const]
      _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
  let βW : W := Ordinal.ToType.mk ⟨β, hβ_lt⟩
  have hp_le : ∀ n : ℕ, (p n).1 ≤ βW := by
    intro n
    rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun m => (Ordinal.ToType.toOrd (p m).1).1) n)
  let Cset : Set (W × (ℕ → Bool)) := Set.Iic βW ×ˢ Set.univ
  have hC_comp : IsCompact Cset := (isCompact_Iic_W βW).prod isCompact_univ
  have hbdd : BddAbove ((fun q => ‖f q‖) '' Cset) :=
    hC_comp.bddAbove_image f.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : p n ∈ Cset := ⟨hp_le n, Set.mem_univ _⟩
  have hle : ‖f (p n)‖ ≤ M := hM ⟨p n, hmem, rfl⟩
  linarith [hp n]

end OMA.P_mo_103548

open OMA.P_mo_103548 in
theorem OMA.solution : type_of% @OMA.S_mo_103548.main := by
  let K : Type := W × (ℕ → Bool)
  have ht35W : T35Space W := inferInstance
  have hlocW : LocallyCompactSpace W := by
    have : WeaklyLocallyCompactSpace W :=
      ⟨fun x => ⟨Set.Iic x, isCompact_Iic_W x, ?_⟩⟩
    · exact WeaklyLocallyCompactSpace.locallyCompactSpace
    · rw [show Set.Iic x = Set.Iio (Order.succ x) from
        Set.ext fun y => by simp only [Set.mem_Iic, Set.mem_Iio, Order.lt_succ_iff]]
      exact isOpen_Iio.mem_nhds (Order.lt_succ x)
  have ht35K : T35Space K := inferInstance
  have hlocK : LocallyCompactSpace K := inferInstance
  refine ⟨K, inferInstance, ht35K, hlocK, isBounded_W_prod, ?_⟩
  intro hfin
  let g : ℕ → C(K, ℂ) := fun n =>
    ⟨fun p => if p.2 n then (1 : ℂ) else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
        ((continuous_apply n).comp continuous_snd)⟩
  let v : ℕ → C(K, ℂ) ⧸ OMA.S_mo_103548.C0Sub K :=
    fun n => Submodule.Quotient.mk (g n)
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have hmem : (∑ i ∈ s, c i • g i) ∈ OMA.S_mo_103548.C0Sub K := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (OMA.S_mo_103548.C0Sub K).mkQ (∑ i ∈ s, c i • g i) = 0
      rw [map_sum]
      simpa [v] using hc
    have hvanish : ∀ (ε : ℝ), 0 < ε → ∃ α : W, ∀ x : ℕ → Bool,
        ‖∑ i ∈ s, c i * (if x i then (1 : ℂ) else 0)‖ < ε := by
      intro ε hε
      have hev := Filter.tendsto_def.mp hmem (Metric.ball (0 : ℂ) ε)
        (Metric.ball_mem_nhds (0 : ℂ) hε)
      rw [Filter.mem_cocompact] at hev
      obtain ⟨F, hF_comp, hF_out⟩ := hev
      have hF1_comp : IsCompact (Prod.fst '' F) := hF_comp.image continuous_fst
      have hcov : Prod.fst '' F ⊆ ⋃ y : W, Set.Iio (Order.succ y) := by
        intro w _
        exact Set.mem_iUnion.mpr ⟨w, Order.lt_succ w⟩
      obtain ⟨T, hT⟩ := isCompact_iff_finite_subcover.mp hF1_comp (fun y => Set.Iio (Order.succ y))
        (fun _ => isOpen_Iio) hcov
      have hW0 : 0 < (Cardinal.aleph 1).ord :=
        Cardinal.ord_pos.mpr (Cardinal.aleph0_lt_aleph.mpr zero_lt_one).pos
      let w0 : W := Ordinal.ToType.mk ⟨0, hW0⟩
      let α : W := if hTne : T.Nonempty then Order.succ (T.sup' hTne id) else w0
      refine ⟨α, fun x => ?_⟩
      have hnot : (α, x) ∉ F := by
        intro hmemF
        have h1 : α ∈ Prod.fst '' F := ⟨(α, x), hmemF, rfl⟩
        obtain ⟨y, hyT, hy⟩ := Set.mem_iUnion₂.mp (hT h1)
        have hTne : T.Nonempty := ⟨y, hyT⟩
        have hα_eq : α = Order.succ (T.sup' hTne id) := dif_pos hTne
        have hle : y ≤ T.sup' hTne id := Finset.le_sup' id hyT
        have hlt : α < Order.succ y := hy
        rw [Order.lt_succ_iff] at hlt
        have hlt2 : Order.succ (T.sup' hTne id) ≤ T.sup' hTne id :=
          (hα_eq ▸ hlt).trans hle
        exact not_lt_of_ge hlt2 (Order.lt_succ _)
      have hball : (∑ i ∈ s, c i • g i) (α, x) ∈ Metric.ball (0 : ℂ) ε :=
        hF_out hnot
      rw [Metric.mem_ball, dist_zero_right] at hball
      simpa [g, smul_eq_mul] using hball
    have hzero : ∀ x : ℕ → Bool, (∑ i ∈ s, c i * (if x i then (1 : ℂ) else 0)) = 0 := by
      intro x
      by_contra hne
      have hpos : 0 < ‖∑ i ∈ s, c i * (if x i then (1 : ℂ) else 0)‖ := norm_pos_iff.mpr hne
      obtain ⟨_, hlt⟩ := hvanish _ hpos
      exact lt_irrefl _ (hlt x)
    have hj_eval := hzero (fun k => decide (k = j))
    have hsingle : (∑ i ∈ s, c i * (if decide (i = j) then (1 : ℂ) else 0)) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hnot
        exact absurd hj hnot
    exact hsingle ▸ hj_eval
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℂ (C(K, ℂ) ⧸ OMA.S_mo_103548.C0Sub K) :=
    hli.cardinal_le_rank
  have hlt : Module.rank ℂ (C(K, ℂ) ⧸ OMA.S_mo_103548.C0Sub K) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℂ _
  rw [Cardinal.mk_nat] at hcard
  exact not_lt_of_ge hcard hlt
