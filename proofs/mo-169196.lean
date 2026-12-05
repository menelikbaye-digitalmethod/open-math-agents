import OMAStatements.S_mo_169196

namespace OMA.P_mo_169196

theorem unif_subgroup {G : Type _} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type _} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DistribMulAction G V] [ContinuousSMul G V] (U : AddSubgroup V) (hU : IsOpen (U : Set V))
    (v : V) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ s : G, ∀ t ∈ K, (s * t) • v - s • v ∈ U := by
  let K : Subgroup G :=
    { carrier := {t | ∀ s : G, (s * t) • v - s • v ∈ U}
      one_mem' := fun s => by simp
      mul_mem' := by
        intro a b ha hb s
        have h1 := ha s
        have h2 := hb (s * a)
        have e : (s * (a * b)) • v - s • v
            = ((s * a * b) • v - (s * a) • v) + ((s * a) • v - s • v) := by
          rw [mul_assoc]; abel
        rw [e]; exact U.add_mem h2 h1
      inv_mem' := by
        intro a ha s
        have h1 := ha (s * a⁻¹)
        have e : (s * a⁻¹) • v - s • v = -((s * a⁻¹ * a) • v - (s * a⁻¹) • v) := by
          rw [inv_mul_cancel_right]; abel
        rw [e]; exact U.neg_mem h1 }
  refine ⟨K, ?_, fun s t ht => ht s⟩
  have hcont : Continuous (fun q : G × G => (q.1 * q.2) • v - q.1 • v) := by fun_prop
  obtain ⟨u, w, hu, hw, hsu, htw, huw⟩ := generalized_tube_lemma (isCompact_univ (X := G))
    (isCompact_singleton (x := (1 : G))) (hU.preimage hcont) (by
      rintro ⟨a, b⟩ ⟨-, hb⟩
      simp only [Set.mem_singleton_iff] at hb
      simp [hb])
  refine Subgroup.isOpen_of_mem_nhds K (g := 1) (Filter.mem_of_superset (hw.mem_nhds (htw rfl)) ?_)
  intro t ht s
  exact huw (Set.mk_mem_prod (hsu (Set.mem_univ s)) ht)

theorem avg {p : ℕ} [Fact p.Prime] {H : Type _} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H]
    [DistribMulAction H (ℕ → PadicInt p)] [ContinuousSMul H (ℕ → PadicInt p)]
    (hcop : ∀ K : Subgroup H, IsOpen (K : Set H) → Nat.Coprime p K.index)
    (v : ℕ → PadicInt p) (hv : ∀ h : H, (p : PadicInt p) ∣ (h • v) 0 - 1)
    (U : AddSubgroup (ℕ → PadicInt p)) (hU : IsOpen (U : Set (ℕ → PadicInt p))) :
    ∃ y : ℕ → PadicInt p, ‖y 0‖ = 1 ∧ ∀ h : H, h • y - y ∈ U := by
  obtain ⟨K, hKo, hK⟩ := unif_subgroup (G := H) U hU v
  have : Finite (H ⧸ K) := K.quotient_finite_of_isOpen hKo
  let _ : Fintype (H ⧸ K) := Fintype.ofFinite _
  refine ⟨∑ c : H ⧸ K, (c.out : H) • v, ?_, ?_⟩
  · have h1 : (p : PadicInt p) ∣
        (∑ c : H ⧸ K, (c.out : H) • v) 0 - (Fintype.card (H ⧸ K) : PadicInt p) := by
      have e : (∑ c : H ⧸ K, (c.out : H) • v) 0 - (Fintype.card (H ⧸ K) : PadicInt p)
          = ∑ c : H ⧸ K, (((c.out : H) • v) 0 - 1) := by
        rw [Finset.sum_apply, Finset.sum_sub_distrib]; simp
      rw [e]; exact Finset.dvd_sum fun c _ => hv _
    by_contra hne
    have hlt : ‖(∑ c : H ⧸ K, (c.out : H) • v) 0‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) hne
    rw [PadicInt.norm_lt_one_iff_dvd] at hlt
    have h2 : (p : PadicInt p) ∣ (Fintype.card (H ⧸ K) : PadicInt p) := by
      have := dvd_sub hlt h1
      simpa using this
    rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff] at h2
    have h3 := hcop K hKo
    rw [Subgroup.index, Nat.card_eq_fintype_card] at h3
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd h3 h2)
  · intro h
    have e1 : ∑ c : H ⧸ K, (c.out : H) • v = ∑ c : H ⧸ K, ((h • c).out : H) • v :=
      (Equiv.sum_comp (MulAction.toPerm h) (fun c : H ⧸ K => (c.out : H) • v)).symm
    have e2 : h • (∑ c : H ⧸ K, (c.out : H) • v) - ∑ c : H ⧸ K, (c.out : H) • v
        = ∑ c : H ⧸ K, ((h * c.out) • v - ((h • c).out : H) • v) := by
      rw [Finset.sum_sub_distrib, ← e1, Finset.smul_sum]; simp only [mul_smul]
    rw [e2]
    refine U.sum_mem fun c _ => ?_
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul K (h * c.out)
    have hc : h • c = ((h * c.out : H) : H ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [hc, ht]
    have h4 := hK (h * c.out) t t.2
    have e : (h * c.out) • v - (h * c.out * (t : H)) • v
        = -((h * c.out * t) • v - (h * c.out) • v) := by abel
    rw [e]; exact U.neg_mem h4

def Ubase (p : ℕ) [Fact p.Prime] (n : ℕ) : AddSubgroup (ℕ → PadicInt p) where
  carrier := {x | ∀ i < n, (p : PadicInt p) ^ n ∣ x i}
  zero_mem' := fun _ _ => dvd_zero _
  add_mem' := fun ha hb i hi => dvd_add (ha i hi) (hb i hi)
  neg_mem' := fun ha i hi => (dvd_neg).mpr (ha i hi)

theorem Ubase_open (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsOpen (Ubase p n : Set (ℕ → PadicInt p)) := by
  have e : (Ubase p n : Set (ℕ → PadicInt p)) = ⋂ i ∈ Finset.range n,
      (fun x : ℕ → PadicInt p => x i) ⁻¹' (Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ)))) := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rfl
  rw [e]
  exact isOpen_biInter_finset fun i _ => (IsUltrametricDist.isOpen_closedBall _
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).preimage
    (continuous_apply i)

theorem Ubase_sep (p : ℕ) [Fact p.Prime] (x : ℕ → PadicInt p) (hx : ∀ n, x ∈ Ubase p n) :
    x = 0 := by
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [Pi.zero_apply, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (le_max_left n (i + 1))).trans
    (hx (max n (i + 1)) i (by omega))

theorem not_top (p : ℕ) [Fact p.Prime] (s : Finset (ℕ → PadicInt p)) :
    (AddSubgroup.closure (s : Set (ℕ → PadicInt p))).topologicalClosure ≠ ⊤ := by
  classical
  intro htop
  let m := s.card + 1
  let F : (ℕ → PadicInt p) →+ (Fin m → ZMod p) :=
    { toFun := fun x i => PadicInt.toZMod (x i)
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp }
  let S : AddSubgroup (ℕ → PadicInt p) :=
    (Submodule.span (ZMod p) ((s.image F : Finset (Fin m → ZMod p)) :
      Set (Fin m → ZMod p))).toAddSubgroup.comap F
  have hUS : Ubase p m ≤ S := by
    intro x hx
    have h0 : F x = 0 := by
      funext i
      have hd : (p : PadicInt p) ∣ x i :=
        (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (hx i i.2)
      have hk : x i ∈ RingHom.ker (PadicInt.toZMod : PadicInt p →+* ZMod p) := by
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.mem_span_singleton.mpr hd
      exact hk
    show F x ∈ Submodule.span (ZMod p) _
    rw [h0]; exact Submodule.zero_mem _
  have hSo : IsOpen (S : Set (ℕ → PadicInt p)) := AddSubgroup.isOpen_mono hUS (Ubase_open p m)
  have hsS : AddSubgroup.closure (s : Set (ℕ → PadicInt p)) ≤ S := by
    rw [AddSubgroup.closure_le]
    intro x hx
    show F x ∈ Submodule.span (ZMod p) _
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem F hx))
  have hle := AddSubgroup.topologicalClosure_minimal _ hsS (AddSubgroup.isClosed_of_isOpen S hSo)
  rw [htop] at hle
  have hspan : Submodule.span (ZMod p) ((s.image F : Finset (Fin m → ZMod p)) :
      Set (Fin m → ZMod p)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have hx := hle (AddSubgroup.mem_top
      (fun j : ℕ => if h : j < m then (((a ⟨j, h⟩).val : ℕ) : PadicInt p) else 0))
    have hF : F (fun j : ℕ => if h : j < m then (((a ⟨j, h⟩).val : ℕ) : PadicInt p) else 0)
        = a := by
      funext i
      show PadicInt.toZMod (if h : (i : ℕ) < m then (((a ⟨i, h⟩).val : ℕ) : PadicInt p) else 0)
        = a i
      rw [dif_pos i.2]; simp
    rw [← hF]; exact hx
  have h1 := finrank_span_finset_le_card (R := ZMod p) (s.image F)
  have h2 : Module.finrank (ZMod p) (Fin m → ZMod p) = m := by simp
  have h3 : Set.finrank (ZMod p) ((s.image F : Finset (Fin m → ZMod p)) :
      Set (Fin m → ZMod p)) = m := by
    rw [Set.finrank, hspan, finrank_top, h2]
  have h4 := Finset.card_image_le (s := s) (f := F)
  omega

theorem fixed_vec {p : ℕ} [Fact p.Prime] {H : Type _} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H]
    [DistribMulAction H (ℕ → PadicInt p)] [ContinuousSMul H (ℕ → PadicInt p)]
    (hcop : ∀ K : Subgroup H, IsOpen (K : Set H) → Nat.Coprime p K.index)
    (v : ℕ → PadicInt p) (hv : ∀ h : H, (p : PadicInt p) ∣ (h • v) 0 - 1) :
    ∃ x : ℕ → PadicInt p, ‖x 0‖ = 1 ∧ ∀ h : H, h • x = x := by
  let t : ℕ → Set (ℕ → PadicInt p) :=
    fun n => {x | ‖x 0‖ = 1 ∧ ∀ h : H, h • x - x ∈ Ubase p n}
  have hcl : ∀ n, IsClosed (t n) := by
    intro n
    have e : t n = {x | ‖x 0‖ = 1} ∩
        ⋂ h : H, (fun x => h • x - x) ⁻¹' (Ubase p n : Set (ℕ → PadicInt p)) := by
      ext x; simp [t]
    rw [e]
    exact IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun h => IsClosed.preimage (by fun_prop)
        (AddSubgroup.isClosed_of_isOpen _ (Ubase_open p n)))
  have htd : ∀ n, t (n + 1) ⊆ t n := by
    intro n x hx
    refine ⟨hx.1, fun h i hi => ?_⟩
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (hx.2 h i (Nat.lt_succ_of_lt hi))
  have htn : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨y, hy1, hy2⟩ := avg hcop v hv (Ubase p n) (Ubase_open p n)
    exact ⟨y, hy1, hy2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hx
  refine ⟨x, (hx 0).1, fun h => ?_⟩
  exact sub_eq_zero.mp (Ubase_sep p (h • x - x) fun n => (hx n).2 h)

theorem helper (p : ℕ) [Fact p.Prime] (G : Type _) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [DistribMulAction G (ℕ → PadicInt p)] [ContinuousSMul G (ℕ → PadicInt p)]
    (hcop : ∀ U : Subgroup G, IsOpen (U : Set G) → Nat.Coprime p U.index) :
    ∃ W : Submodule (PadicInt p) (ℕ → PadicInt p),
      IsClosed (W : Set (ℕ → PadicInt p)) ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ g : G, ∀ x ∈ W, g • x ∈ W) ∧
      ∃ s : Finset (ℕ → PadicInt p),
        (AddSubgroup.closure (s : Set (ℕ → PadicInt p))).topologicalClosure =
          W.toAddSubgroup := by
  classical
  obtain ⟨H, hHo, hH⟩ := unif_subgroup (G := G) (Ubase p 1) (Ubase_open p 1)
    (fun _ => (1 : PadicInt p))
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hHo).isCompact
  have hcopH : ∀ K : Subgroup H, IsOpen (K : Set H) → Nat.Coprime p K.index := by
    intro K hK
    have ho : IsOpen ((K.map H.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]; exact hHo.isOpenMap_subtype_val _ hK
    have h6 := hcop _ ho
    rw [Subgroup.index_map_subtype] at h6
    exact Nat.Coprime.coprime_mul_right_right h6
  have hv : ∀ h : H, (p : PadicInt p) ∣
      (h • (fun _ => (1 : PadicInt p)) : ℕ → PadicInt p) 0 - 1 := by
    intro h
    have h7 := hH 1 h h.2 0 Nat.zero_lt_one
    simpa [Subgroup.smul_def] using h7
  obtain ⟨x, hx1, hxfix⟩ := fixed_vec hcopH _ hv
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hHo
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have key : ∀ g : G, ((g : G ⧸ H).out : G) • x = g • x := by
    intro g
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [ht, mul_smul]; congr 1; exact hxfix t
  let s : Finset (ℕ → PadicInt p) := Finset.univ.image fun c : G ⧸ H => (c.out : G) • x
  have hs : ∀ g : G, g • x ∈ s :=
    fun g => Finset.mem_image.mpr ⟨(g : G ⧸ H), Finset.mem_univ _, key g⟩
  let A : AddSubgroup (ℕ → PadicInt p) :=
    (AddSubgroup.closure (s : Set (ℕ → PadicInt p))).topologicalClosure
  have hAcl : IsClosed (A : Set (ℕ → PadicInt p)) := AddSubgroup.isClosed_topologicalClosure _
  have hsmul : ∀ (a : PadicInt p), ∀ w ∈ A, a • w ∈ A := by
    intro a w hw
    refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
    · exact hAcl.preimage (by fun_prop)
    · intro n
      simpa [Nat.cast_smul_eq_nsmul] using A.nsmul_mem hw n
  have hG : ∀ g : G, ∀ w ∈ A, g • w ∈ A := by
    intro g w hw
    apply map_mem_closure (continuous_const_smul g) hw
    change AddSubgroup.closure _ ≤ (AddSubgroup.closure _).comap
      (DistribSMul.toAddMonoidHom (ℕ → PadicInt p) g)
    rw [AddSubgroup.closure_le]
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
    apply AddSubgroup.subset_closure
    show g • ((c.out : G) • x) ∈ s
    rw [← mul_smul]
    exact hs _
  refine ⟨{ carrier := A, add_mem' := A.add_mem, zero_mem' := A.zero_mem, smul_mem' := hsmul },
    hAcl, ?_, ?_, hG, s, rfl⟩
  swap
  · intro htop
    apply not_top p s
    show A = ⊤
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ (⊤ : Submodule (PadicInt p) (ℕ → PadicInt p)) := Submodule.mem_top
    rw [← htop] at hw
    exact hw
  intro hbot
  have hxA : x ∈ A := AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (by
    have h9 := hs 1
    rwa [one_smul] at h9))
  have hxb : x ∈ (⊥ : Submodule (PadicInt p) (ℕ → PadicInt p)) := by
    rw [← hbot]; exact hxA
  exact hx0 ((Submodule.mem_bot _).mp hxb)

end OMA.P_mo_169196

theorem OMA.solution : type_of% @OMA.S_mo_169196.main := by
  intro p _ G _ _ _ _ _ _ _ _ _ hcop
  exact OMA.P_mo_169196.helper p G hcop
