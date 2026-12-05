import OMAStatements.S_mo_339825

/-!
# Disproof of MathOverflow 339825

Counterexample: `A = (ZMod 3)[x, y]_(x, y)`, `R_ex = A[z]/(z^2 + x^4 + y^4)` realized as
`QuadraticAlgebra A (-(x^4 + y^4)) 0`, with `G_ex = Multiplicative (ZMod 2)` acting by
conjugation `z ↦ -z`. Then `R_ex` is a normal Noetherian local domain of Krull dimension 2
and residue characteristic 3, its invariant ring `R_ex^G ≅ A` is regular (hence has rational
singularities), while `R_ex` does not have rational singularities.
-/

namespace OMA_mo_339825_Proof

namespace Part2A

open IsLocalRing


/-! ### Section 2A: Every regular local ring is an integral domain -/

lemma quotient_spanFinrank_maximalIdeal_le_of_not_mem_sq
    {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {a : B} (ha : a ∈ maximalIdeal B) (ha2 : a ∉ maximalIdeal B ^ 2)
    {n : ℕ} (hdim : (maximalIdeal B).spanFinrank = n + 1) :
    letI : Nontrivial (B ⧸ Ideal.span {a}) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        intro h
        have h1 : Ideal.span {a} ≤ maximalIdeal B :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
        rw [h] at h1
        exact (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp h1))
    letI : IsLocalRing (B ⧸ Ideal.span {a}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {a})) Ideal.Quotient.mk_surjective
    (maximalIdeal (B ⧸ Ideal.span {a})).spanFinrank ≤ n := by
  let I : Ideal B := Ideal.span {a}
  have hI_le : I ≤ maximalIdeal B := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hI_le))
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have : IsLocalRing (B ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let k := ResidueField B
  let m := maximalIdeal B
  have hfin : Module.finrank k (CotangentSpace B) = n + 1 := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hdim]
  let v0 : CotangentSpace B := m.toCotangent ⟨a, ha⟩
  have hv0 : v0 ≠ 0 := by
    intro h0
    rw [Ideal.toCotangent_eq_zero] at h0
    exact ha2 h0
  let S0 : Submodule k (CotangentSpace B) := Submodule.span k {v0}
  let V := CotangentSpace B ⧸ S0
  have hfin_S0 : Module.finrank k S0 = 1 := finrank_span_singleton hv0
  have hfin_V : Module.finrank k V = n := by
    have hadd := Submodule.finrank_quotient_add_finrank S0
    change Module.finrank k V + Module.finrank k S0 = Module.finrank k (CotangentSpace B) at hadd
    rw [hfin, hfin_S0] at hadd
    omega
  let e : Module.Basis (Fin n) k V := Module.finBasisOfFinrankEq k V hfin_V
  have hlift : ∀ i : Fin n, ∃ c : m, S0.mkQ (m.toCotangent c) = e i := by
    intro i
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective S0 (e i)
    obtain ⟨c, rfl⟩ := Ideal.toCotangent_surjective m w
    exact ⟨c, hw⟩
  choose c hc using hlift
  let J : Ideal B := Ideal.span (insert a (Set.range fun i => (c i : B)))
  have hJ_le : J ≤ m := by
    rw [Ideal.span_le, Set.insert_subset_iff]
    exact ⟨ha, by rintro _ ⟨i, rfl⟩; exact (c i).2⟩
  have hm_le_sup : m ≤ J ⊔ m • m := by
    intro x hx
    let qx : V := S0.mkQ (m.toCotangent ⟨x, hx⟩)
    have hqx : qx = ∑ i : Fin n, e.repr qx i • e i := (e.sum_repr qx).symm
    have hcoeff : ∀ i : Fin n, ∃ r : B, residue B r = e.repr qx i :=
      fun i => residue_surjective _
    choose r hr using hcoeff
    have hdiff_mem : m.toCotangent ⟨x, hx⟩ - ∑ i : Fin n, e.repr qx i • m.toCotangent (c i) ∈ S0 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change S0.mkQ (m.toCotangent ⟨x, hx⟩ - ∑ i : Fin n, e.repr qx i • m.toCotangent (c i)) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hc]
      rw [← hqx, sub_self]
    rw [Submodule.mem_span_singleton] at hdiff_mem
    obtain ⟨t0, ht0⟩ := hdiff_mem
    obtain ⟨r0, hr0⟩ := residue_surjective t0
    have hsmul : ∀ (rb : B) (y : m), (residue B rb) • m.toCotangent y =
        m.toCotangent ⟨rb * y.1, m.mul_mem_left rb y.2⟩ := by
      intro rb y
      have h1 : (residue B rb) • m.toCotangent y = rb • m.toCotangent y := rfl
      rw [h1, ← map_smul]
      rfl
    have hsum_mem : r0 * a + ∑ i : Fin n, r i * (c i : B) ∈ m :=
      m.add_mem (m.mul_mem_left r0 ha) (Submodule.sum_mem _ fun i _ => m.mul_mem_left (r i) (c i).2)
    have htoCot_eq : m.toCotangent ⟨x, hx⟩ = m.toCotangent ⟨r0 * a + ∑ i : Fin n, r i * (c i : B), hsum_mem⟩ := by
      have hsub : m.toCotangent ⟨x, hx⟩ = t0 • v0 + ∑ i : Fin n, e.repr qx i • m.toCotangent (c i) := by
        rw [ht0, sub_add_cancel]
      rw [hsub, ← hr0, hsmul]
      have hsum_eq : ∑ i : Fin n, e.repr qx i • m.toCotangent (c i) =
          m.toCotangent ⟨∑ i : Fin n, r i * (c i : B),
            Submodule.sum_mem _ fun i _ => m.mul_mem_left (r i) (c i).2⟩ := by
        have h1 : ∀ i, e.repr qx i • m.toCotangent (c i) =
            m.toCotangent ⟨r i * (c i : B), m.mul_mem_left (r i) (c i).2⟩ := fun i => by
          rw [← hr i, hsmul]
        simp_rw [h1, ← map_sum]
        congr 1
        apply Subtype.ext
        simp
      rw [hsum_eq, ← map_add]
      rfl
    have hsub_sq : x - (r0 * a + ∑ i : Fin n, r i * (c i : B)) ∈ m ^ 2 := by
      have h0 : m.toCotangent (⟨x, hx⟩ - ⟨r0 * a + ∑ i : Fin n, r i * (c i : B), hsum_mem⟩) = 0 := by
        rw [map_sub, htoCot_eq, sub_self]
      rw [Ideal.toCotangent_eq_zero] at h0
      exact h0
    have hlin_J : r0 * a + ∑ i : Fin n, r i * (c i : B) ∈ J :=
      J.add_mem (J.mul_mem_left r0 (Ideal.subset_span (Set.mem_insert a _)))
        (Submodule.sum_mem _ fun i _ =>
          J.mul_mem_left (r i) (Ideal.subset_span (Set.mem_insert_of_mem a ⟨i, rfl⟩)))
    have hx_eq : x = (r0 * a + ∑ i : Fin n, r i * (c i : B)) +
        (x - (r0 * a + ∑ i : Fin n, r i * (c i : B))) := by ring
    rw [hx_eq]
    rw [sq, ← smul_eq_mul] at hsub_sq
    exact Submodule.add_mem_sup hlin_J hsub_sq
  have hm_eq_J : m = J := by
    refine le_antisymm ?_ hJ_le
    have hfg : m.FG := IsNoetherian.noetherian m
    have hjac : m ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hm_le_sup
  have hmaxQ : maximalIdeal (B ⧸ I) = m.map (Ideal.Quotient.mk I) := by
    have hprime : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hI_le)
    exact (IsLocalRing.eq_maximalIdeal hprime).symm
  rw [hmaxQ, hm_eq_J, Ideal.map_span]
  have himg : Ideal.Quotient.mk I '' insert a (Set.range fun i => (c i : B)) =
      insert (0 : B ⧸ I) (Set.range fun i => Ideal.Quotient.mk I (c i : B)) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    have ha0 : Ideal.Quotient.mk I a = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton a))
    rw [ha0]; rfl
  rw [himg, Ideal.span_insert_zero]
  classical
  let sfin : Finset (B ⧸ I) := Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk I (c i : B))
  have hsfin_eq : (sfin : Set (B ⧸ I)) = Set.range fun i : Fin n => Ideal.Quotient.mk I (c i : B) := by
    ext x; simp [sfin]
  rw [← hsfin_eq]
  calc (Ideal.span (sfin : Set (B ⧸ I))).spanFinrank
      ≤ sfin.card := by
        rw [← Set.ncard_coe_finset]
        exact Submodule.spanFinrank_span_le_ncard_of_finite sfin.finite_toSet
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem regularLocalRing_isDomain_aux :
    ∀ (d : ℕ) (B : Type*) [CommRing B] [IsRegularLocalRing B],
      (maximalIdeal B).spanFinrank = d → IsDomain B := by
  intro d
  induction d with
  | zero =>
    intro B _ _ hd
    have hfg : (maximalIdeal B).FG := IsNoetherian.noetherian _
    have hfin := Submodule.FG.finite_generators hfg
    have hcard : hfin.toFinset.card = 0 := by
      rw [← Set.ncard_eq_toFinset_card (hs := hfin), Submodule.FG.generators_ncard hfg, hd]
    have hempty : (maximalIdeal B).generators = ∅ := by
      rw [← hfin.coe_toFinset, Finset.card_eq_zero.mp hcard, Finset.coe_empty]
    have hbot : maximalIdeal B = ⊥ := by
      rw [← Submodule.span_generators (maximalIdeal B), hempty, Submodule.span_empty]
    let : Field B := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    infer_instance
  | succ n ih =>
    intro B _ _ hd
    let m := maximalIdeal B
    have hdimB : ringKrullDim B = (n + 1 : ℕ) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have h0 : (maximalIdeal B).spanFinrank = 0 := by
        change m.spanFinrank = 0; rw [hbot]; simp
      omega
    have hm_not_le_sq : ¬ m ≤ m ^ 2 := by
      intro hle
      rw [sq, ← smul_eq_mul] at hle
      have hjac : m ≤ Ideal.jacobson ⊥ := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hm_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian m)
        hle hjac)
    have hm_not_le_min : ∀ p ∈ minimalPrimes B, ¬ m ≤ p := by
      intro p hp hle
      have : p.IsPrime := hp.isPrime
      have hp_eq : p = m := ((maximalIdeal.isMaximal B).eq_of_le hp.isPrime.ne_top hle).symm
      have hheight0 : m.height = 0 := by
        rw [← hp_eq, Ideal.height_eq_zero_iff]
        exact hp
      have hdim0 : ringKrullDim B = 0 := by
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hheight0]
        rfl
      rw [hdim0] at hdimB
      have : (0 : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := hdimB
      norm_cast at this
    let S : Set (Ideal B) := insert (m ^ 2) (minimalPrimes B)
    have hS_fin : S.Finite := (minimalPrimes.finite_of_isNoetherianRing B).insert (m ^ 2)
    have hnot_sub : ¬ (m : Set B) ⊆ ⋃ J ∈ S, (J : Set B) := by
      rw [Ideal.subset_union_prime_finite hS_fin (m ^ 2) (m ^ 2) (fun J hJ h1 _ => by
        rcases Set.mem_insert_iff.mp hJ with rfl | hmin
        · exact absurd rfl h1
        · exact hmin.isPrime)]
      rintro ⟨J, hJ, hle⟩
      rcases Set.mem_insert_iff.mp hJ with rfl | hmin
      · exact hm_not_le_sq hle
      · exact hm_not_le_min J hmin hle
    rw [Set.not_subset] at hnot_sub
    obtain ⟨a, ha_m, ha_not⟩ := hnot_sub
    simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at ha_not
    have ha_not_sq : a ∉ m ^ 2 := fun h => ha_not (m ^ 2) (Set.mem_insert _ _) h
    have ha_not_min : ∀ p ∈ minimalPrimes B, a ∉ p :=
      fun p hp h => ha_not p (Set.mem_insert_of_mem _ hp) h
    let I : Ideal B := Ideal.span {a}
    have hI_le : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_m)
    have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hI_le))
    let Q := B ⧸ I
    have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    have : IsLocalRing Q :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hspanQ : (maximalIdeal Q).spanFinrank ≤ n :=
      quotient_spanFinrank_maximalIdeal_le_of_not_mem_sq ha_m ha_not_sq hd
    have hdimQ_ge : (n : WithBot ℕ∞) ≤ ringKrullDim Q := by
      have hkr := Ideal.height_le_ringKrullDim_quotient_add_one (r := a) (p := m) ha_m
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdimB] at hkr
      have hQ_fin : (ringKrullDim Q) ≠ ⊥ ∧ (ringKrullDim Q) ≠ ⊤ :=
        finiteRingKrullDim_iff_ne_bot_and_top.mp inferInstance
      obtain ⟨q, hq⟩ : ∃ q : ℕ, ringKrullDim Q = (q : WithBot ℕ∞) := by
        cases h : ringKrullDim Q with
        | bot => exact absurd h hQ_fin.1
        | coe e =>
          cases e with
          | top => exact absurd h hQ_fin.2
          | coe q => exact ⟨q, rfl⟩
      rw [hq] at hkr ⊢
      have hnat : n + 1 ≤ q + 1 := by exact_mod_cast hkr
      exact_mod_cast (show n ≤ q by omega)
    have hdimQ_le : ringKrullDim Q ≤ ((maximalIdeal Q).spanFinrank : WithBot ℕ∞) :=
      ringKrullDim_le_spanFinrank_maximalIdeal Q
    have hspanQ_eq : (maximalIdeal Q).spanFinrank = n := by
      have h1 : (n : WithBot ℕ∞) ≤ ((maximalIdeal Q).spanFinrank : WithBot ℕ∞) :=
        hdimQ_ge.trans hdimQ_le
      have h2 : n ≤ (maximalIdeal Q).spanFinrank := by exact_mod_cast h1
      omega
    have hregQ : IsRegularLocalRing Q :=
      IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Q (by rw [hspanQ_eq]; exact hdimQ_ge)
    have hdomQ : IsDomain Q := ih Q hspanQ_eq
    have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdomQ
    obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal B)) (J := I) bot_le
    have hP_prime : P.IsPrime := hP_min.isPrime
    have ha_not_P : a ∉ P := ha_not_min P hP_min
    have hP_le_smul : P ≤ I • P := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hP_le hx)
      have hr : r ∈ P := (hP_prime.mem_or_mem hx).resolve_right ha_not_P
      rw [mul_comm]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton a)) hr
    have hP_bot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I P (IsNoetherian.noetherian P) hP_le_smul
        (hI_le.trans (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
    have hbot_prime : (⊥ : Ideal B).IsPrime := hP_bot ▸ hP_prime
    exact IsDomain.of_bot_isPrime B

theorem regularLocalRing_isDomain (B : Type*) [CommRing B] [IsRegularLocalRing B] :
    IsDomain B :=
  regularLocalRing_isDomain_aux (maximalIdeal B).spanFinrank B rfl

/-! ### Section 2B: `MvPowerSeries (Fin 2) L` properties and Fermat descent -/

theorem mvPowerSeriesFin2_isLocalRing (L : Type*) [Field L] :
    IsLocalRing (MvPowerSeries (Fin 2) L) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => by
    by_cases h : MvPowerSeries.constantCoeff f = 0
    · right
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, h, sub_zero]
      exact isUnit_one
    · left
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.mpr h

lemma mvPowerSeriesFin2_maximalIdeal (L : Type*) [Field L] :
    letI := mvPowerSeriesFin2_isLocalRing L
    maximalIdeal (MvPowerSeries (Fin 2) L) =
      Ideal.span {MvPowerSeries.X 0, MvPowerSeries.X 1} := by
  have := mvPowerSeriesFin2_isLocalRing L
  ext f
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]
  constructor
  · intro hf
    let g0 : MvPowerSeries (Fin 2) L := fun d => MvPowerSeries.coeff (d + Finsupp.single 0 1) f
    let g1 : MvPowerSeries (Fin 2) L := fun d =>
      if d 0 = 0 then MvPowerSeries.coeff (d + Finsupp.single 1 1) f else 0
    have hdecomp : f = MvPowerSeries.X 0 * g0 + MvPowerSeries.X 1 * g1 := by
      ext d
      let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
      let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
      rw [map_add, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
        MvPowerSeries.coeff_monomial_mul]
      simp only [one_mul]
      change MvPowerSeries.coeff d f =
        (if e0 ≤ d then MvPowerSeries.coeff (d - e0) g0 else 0) +
        (if e1 ≤ d then MvPowerSeries.coeff (d - e1) g1 else 0)
      by_cases h0 : d 0 = 0
      · have hnot0 : ¬ (e0 ≤ d) := by
          intro hle
          have := hle 0
          simp [e0, h0] at this
        rw [if_neg hnot0, zero_add]
        by_cases h1 : d 1 = 0
        · have hnot1 : ¬ (e1 ≤ d) := by
            intro hle
            have := hle 1
            simp [e1, h1] at this
          rw [if_neg hnot1]
          have hd0 : d = 0 := by
            ext i; fin_cases i <;> [exact h0; exact h1]
          rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff, hf]
        · have hle1 : e1 ≤ d := by
            intro i; fin_cases i
            · simp [e1]
            · simp [e1]; omega
          rw [if_pos hle1]
          have hsub0 : (d - e1) 0 = 0 := by
            simp [e1, h0]
          change MvPowerSeries.coeff d f =
            if (d - e1) 0 = 0 then MvPowerSeries.coeff (d - e1 + e1) f else 0
          rw [if_pos hsub0, tsub_add_cancel_of_le hle1]
      · have hle0 : e0 ≤ d := by
          intro i; fin_cases i
          · simp [e0]; omega
          · simp [e0]
        rw [if_pos hle0]
        have hpart0 : MvPowerSeries.coeff (d - e0) g0 = MvPowerSeries.coeff d f := by
          change MvPowerSeries.coeff (d - e0 + e0) f = _
          rw [tsub_add_cancel_of_le hle0]
        have hpart1 : (if e1 ≤ d then MvPowerSeries.coeff (d - e1) g1 else 0) = 0 := by
          split_ifs with hle1
          · change (if (d - e1) 0 = 0 then _ else 0) = 0
            have hne : (d - e1) 0 ≠ 0 := by simp [e1, h0]
            rw [if_neg hne]
          · rfl
        rw [hpart0, hpart1, add_zero]
    rw [hdecomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right g0 _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right g1 _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro hf
    have hle : Ideal.span ({MvPowerSeries.X 0, MvPowerSeries.X 1} : Set (MvPowerSeries (Fin 2) L)) ≤
        RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := L)) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker]
    exact hle hf

lemma ringKrullDim_mvPowerSeriesFin2_le_two (L : Type*) [Field L] :
    ringKrullDim (MvPowerSeries (Fin 2) L) ≤ 2 := by
  have := mvPowerSeriesFin2_isLocalRing L
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (MvPowerSeries (Fin 2) L)
  have h2 : (maximalIdeal (MvPowerSeries (Fin 2) L)).spanFinrank ≤ 2 := by
    rw [mvPowerSeriesFin2_maximalIdeal L]
    calc (Ideal.span ({MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1} :
            Set (MvPowerSeries (Fin 2) L))).spanFinrank
        ≤ ({MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1} :
            Set (MvPowerSeries (Fin 2) L)).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (by simp)
      _ ≤ 2 := by
          calc ({MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1} :
                  Set (MvPowerSeries (Fin 2) L)).ncard
              ≤ ({MvPowerSeries.X (1 : Fin 2)} : Set (MvPowerSeries (Fin 2) L)).ncard + 1 :=
                Set.ncard_insert_le _ _
            _ = 2 := by simp
  exact h1.trans (by exact_mod_cast h2)

lemma uniqueFactorizationMonoid_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [CommRing B] [IsDomain B] (e : A ≃+* B) :
    UniqueFactorizationMonoid B := by
  refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun P hP_ne hP_prime => ?_
  let Q : Ideal A := P.comap e.toRingHom
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    apply hP_ne
    ext b
    simp only [Ideal.mem_bot]
    constructor
    · intro hb
      have hmem : e.symm b ∈ Q := by
        change e (e.symm b) ∈ P
        simpa using hb
      rw [hbot, Ideal.mem_bot] at hmem
      simpa using congrArg e hmem
    · rintro rfl; exact P.zero_mem
  obtain ⟨p, hpQ, hp_prime⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp inferInstance Q hQ_ne hQ_prime
  refine ⟨e p, hpQ, ?_⟩
  refine ⟨by simp [hp_prime.ne_zero],
    fun hu => hp_prime.not_isUnit (by simpa using hu.map e.symm.toRingHom),
    fun a b ⟨c, hc⟩ => ?_⟩
  have hdvd : p ∣ e.symm a * e.symm b := ⟨e.symm c, by
    have := congrArg e.symm hc
    simpa [map_mul] using this⟩
  rcases hp_prime.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact ⟨e k, by have := congrArg e hk; simpa [map_mul] using this⟩
  · right; exact ⟨e k, by have := congrArg e hk; simpa [map_mul] using this⟩

noncomputable def powerSeriesMapRingEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : PowerSeries A ≃+* PowerSeries B where
  toFun := PowerSeries.map e.toRingHom
  invFun := PowerSeries.map e.symm.toRingHom
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp
  map_mul' f g := map_mul (PowerSeries.map e.toRingHom) f g
  map_add' f g := map_add (PowerSeries.map e.toRingHom) f g

instance mvPowerSeriesFin2_isDomain (L : Type*) [Field L] :
    IsDomain (MvPowerSeries (Fin 2) L) :=
  NoZeroDivisors.to_isDomain _

theorem mvPowerSeriesFin2_ufm (L : Type*) [Field L] :
    UniqueFactorizationMonoid (MvPowerSeries (Fin 2) L) := by
  let e0 : MvPowerSeries (Fin 0) L ≃+* L := (MvPowerSeries.isEmptyEquiv (Fin 0) L).toRingEquiv
  let e1 : MvPowerSeries (Fin 1) L ≃+* PowerSeries L :=
    (MvPowerSeries.finSuccEquiv L 0).toRingEquiv.trans (powerSeriesMapRingEquiv e0)
  let e2 : MvPowerSeries (Fin 2) L ≃+* PowerSeries (PowerSeries L) :=
    (MvPowerSeries.finSuccEquiv L 1).toRingEquiv.trans (powerSeriesMapRingEquiv e1)
  have _ : IsPrincipalIdealRing (PowerSeries L) := inferInstance
  have _ : UniqueFactorizationMonoid (PowerSeries (PowerSeries L)) := inferInstance
  exact uniqueFactorizationMonoid_of_ringEquiv e2.symm

lemma ufm_dvd_of_pow_two_dvd_pow_two {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {d z : R} (h : d ^ 2 ∣ z ^ 2) : d ∣ z := by
  by_cases hd : d = 0
  · subst hd
    rw [zero_pow two_ne_zero, zero_dvd_iff] at h
    exact (eq_zero_of_pow_eq_zero h).symm ▸ dvd_zero 0
  suffices ∀ n : ℕ, ∀ d' z' : R, d' ≠ 0 →
      (UniqueFactorizationMonoid.factors d').card ≤ n → d' ^ 2 ∣ z' ^ 2 → d' ∣ z' by
    exact this _ d z hd le_rfl h
  intro n
  induction n with
  | zero =>
    intro d' z' hd' hcard _
    have hfz : UniqueFactorizationMonoid.factors d' = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hd'
    rw [hfz, Multiset.prod_zero, one_mul] at hu
    exact (hu ▸ u.isUnit).dvd
  | succ n ih =>
    intro d' z' hd' hcard hdiv
    by_cases hfz : UniqueFactorizationMonoid.factors d' = 0
    · obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hd'
      rw [hfz, Multiset.prod_zero, one_mul] at hu
      exact (hu ▸ u.isUnit).dvd
    · obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfz
      have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      obtain ⟨d1, hd1⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hp_mem
      have hd1_ne : d1 ≠ 0 := right_ne_zero_of_mul (hd1 ▸ hd')
      have hp_dvd_z2 : p ∣ z' ^ 2 :=
        (dvd_pow_self p two_ne_zero).trans ((pow_dvd_pow_of_dvd ⟨d1, hd1⟩ 2).trans hdiv)
      obtain ⟨z1, hz1⟩ := hp_prime.dvd_of_dvd_pow hp_dvd_z2
      have hdiv1 : d1 ^ 2 ∣ z1 ^ 2 := by
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hp_prime.ne_zero) ?_⟩
        calc p ^ 2 * z1 ^ 2 = z' ^ 2 := by rw [hz1, mul_pow]
          _ = d' ^ 2 * k := hk
          _ = p ^ 2 * (d1 ^ 2 * k) := by rw [hd1, mul_pow, mul_assoc]
      have hcard_lt : (UniqueFactorizationMonoid.factors d1).card <
          (UniqueFactorizationMonoid.factors d').card := by
        have hfac := UniqueFactorizationMonoid.factors_mul hp_irr.ne_zero hd1_ne
        rw [← hd1] at hfac
        have hce : (UniqueFactorizationMonoid.factors d').card =
            (UniqueFactorizationMonoid.factors p).card +
            (UniqueFactorizationMonoid.factors d1).card := by
          rw [← Multiset.card_add]
          exact Multiset.card_eq_card_of_rel hfac
        have hp_pos : 0 < (UniqueFactorizationMonoid.factors p).card := by
          by_contra h0
          have hpz : UniqueFactorizationMonoid.factors p = 0 :=
            Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
          obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp_irr.ne_zero
          rw [hpz, Multiset.prod_zero, one_mul] at hu
          exact hp_irr.not_isUnit (hu ▸ u.isUnit)
        omega
      obtain ⟨q, hq⟩ := ih d1 z1 hd1_ne (by omega) hdiv1
      exact ⟨q, by rw [hz1, hd1, hq]; ring⟩

lemma ufm_factor_square_of_coprime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b c : R} (ha : a ≠ 0) (_hb : b ≠ 0)
    (heq : a * b = c ^ 2)
    (hcop : ∀ p : R, Irreducible p → p ∣ a → p ∣ b → False) :
    ∃ u s : R, IsUnit u ∧ a = u * s ^ 2 := by
  suffices ∀ n : ℕ, ∀ a' c' : R, a' ≠ 0 →
      (UniqueFactorizationMonoid.factors a').card ≤ n →
      a' * b = c' ^ 2 →
      (∀ p : R, Irreducible p → p ∣ a' → p ∣ b → False) →
      ∃ u s : R, IsUnit u ∧ a' = u * s ^ 2 by
    exact this _ a c ha le_rfl heq hcop
  intro n
  induction n with
  | zero =>
    intro a' _ ha' hcard _ _
    have hfz : UniqueFactorizationMonoid.factors a' = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha'
    rw [hfz, Multiset.prod_zero, one_mul] at hu
    exact ⟨a', 1, hu ▸ u.isUnit, by ring⟩
  | succ n ih =>
    intro a' c' ha' hcard heq' hcop'
    by_cases hfz : UniqueFactorizationMonoid.factors a' = 0
    · obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha'
      rw [hfz, Multiset.prod_zero, one_mul] at hu
      exact ⟨a', 1, hu ▸ u.isUnit, by ring⟩
    · obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfz
      have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      obtain ⟨a1, ha1⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hp_mem
      have hp_ndvd_b : ¬ p ∣ b := fun h => hcop' p hp_irr ⟨a1, ha1⟩ h
      have hp_dvd_c : p ∣ c' :=
        hp_prime.dvd_of_dvd_pow ⟨a1 * b, by rw [← heq', ha1]; ring⟩
      obtain ⟨c1, hc1⟩ := hp_dvd_c
      have ha1_eq : a1 * b = p * c1 ^ 2 := by
        apply mul_left_cancel₀ hp_prime.ne_zero
        calc p * (a1 * b) = a' * b := by rw [ha1, mul_assoc]
          _ = c' ^ 2 := heq'
          _ = p * (p * c1 ^ 2) := by rw [hc1]; ring
      have hp_dvd_a1 : p ∣ a1 :=
        (hp_prime.dvd_or_dvd ⟨c1 ^ 2, ha1_eq⟩).resolve_right hp_ndvd_b
      obtain ⟨a2, ha2⟩ := hp_dvd_a1
      have ha2_ne : a2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha2; rw [ha2, mul_zero] at ha1; exact ha' ha1
      have ha2_eq : a2 * b = c1 ^ 2 := by
        apply mul_left_cancel₀ hp_prime.ne_zero
        calc p * (a2 * b) = a1 * b := by rw [ha2, mul_assoc]
          _ = p * c1 ^ 2 := ha1_eq
      have hcard_lt : (UniqueFactorizationMonoid.factors a2).card <
          (UniqueFactorizationMonoid.factors a').card := by
        have ha1_ne : a1 ≠ 0 := right_ne_zero_of_mul (ha1 ▸ ha')
        have hfac1 := UniqueFactorizationMonoid.factors_mul hp_irr.ne_zero ha1_ne
        rw [← ha1] at hfac1
        have hfac2 := UniqueFactorizationMonoid.factors_mul hp_irr.ne_zero ha2_ne
        rw [← ha2] at hfac2
        have hce1 : (UniqueFactorizationMonoid.factors a').card =
            (UniqueFactorizationMonoid.factors p).card +
            (UniqueFactorizationMonoid.factors a1).card := by
          rw [← Multiset.card_add]; exact Multiset.card_eq_card_of_rel hfac1
        have hce2 : (UniqueFactorizationMonoid.factors a1).card =
            (UniqueFactorizationMonoid.factors p).card +
            (UniqueFactorizationMonoid.factors a2).card := by
          rw [← Multiset.card_add]; exact Multiset.card_eq_card_of_rel hfac2
        have hp_pos : 0 < (UniqueFactorizationMonoid.factors p).card := by
          by_contra h0
          have hpz : UniqueFactorizationMonoid.factors p = 0 :=
            Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
          obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp_irr.ne_zero
          rw [hpz, Multiset.prod_zero, one_mul] at hu
          exact hp_irr.not_isUnit (hu ▸ u.isUnit)
        omega
      have hcop2 : ∀ q : R, Irreducible q → q ∣ a2 → q ∣ b → False := fun q hq hqa2 hqb =>
        hcop' q hq (hqa2.trans ⟨p ^ 2, by rw [ha1, ha2]; ring⟩) hqb
      obtain ⟨u, s2, hu, hs2⟩ := ih a2 c1 ha2_ne (by omega) ha2_eq hcop2
      exact ⟨u, p * s2, hu, by rw [ha1, ha2, hs2]; ring⟩

lemma ufm_exists_coprime_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ d x1 y1 : R, d ≠ 0 ∧ x1 ≠ 0 ∧ y1 ≠ 0 ∧ x = d * x1 ∧ y = d * y1 ∧
      ∀ p : R, Irreducible p → p ∣ x1 → p ∣ y1 → False := by
  suffices ∀ n : ℕ, ∀ x' y' : R, x' ≠ 0 → y' ≠ 0 →
      (UniqueFactorizationMonoid.factors y').card ≤ n →
      ∃ d x1 y1 : R, d ≠ 0 ∧ x1 ≠ 0 ∧ y1 ≠ 0 ∧ x' = d * x1 ∧ y' = d * y1 ∧
        ∀ p : R, Irreducible p → p ∣ x1 → p ∣ y1 → False by
    exact this _ x y hx hy le_rfl
  intro n
  induction n with
  | zero =>
    intro x' y' hx' hy' hcard
    refine ⟨1, x', y', one_ne_zero, hx', hy', (one_mul _).symm, (one_mul _).symm,
      fun p hp _ hpy => ?_⟩
    have hfz : UniqueFactorizationMonoid.factors y' = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hy'
    rw [hfz, Multiset.prod_zero, one_mul] at hu
    exact hp.not_isUnit (isUnit_of_dvd_unit hpy (hu ▸ u.isUnit))
  | succ n ih =>
    intro x' y' hx' hy' hcard
    by_cases hcom : ∃ p : R, Irreducible p ∧ p ∣ x' ∧ p ∣ y'
    · obtain ⟨p, hp, ⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := hcom
      have hx2_ne : x2 ≠ 0 := right_ne_zero_of_mul (hx2 ▸ hx')
      have hy2_ne : y2 ≠ 0 := right_ne_zero_of_mul (hy2 ▸ hy')
      have hcard_lt : (UniqueFactorizationMonoid.factors y2).card <
          (UniqueFactorizationMonoid.factors y').card := by
        have hfac := UniqueFactorizationMonoid.factors_mul hp.ne_zero hy2_ne
        rw [← hy2] at hfac
        have hce : (UniqueFactorizationMonoid.factors y').card =
            (UniqueFactorizationMonoid.factors p).card +
            (UniqueFactorizationMonoid.factors y2).card := by
          rw [← Multiset.card_add]; exact Multiset.card_eq_card_of_rel hfac
        have hp_pos : 0 < (UniqueFactorizationMonoid.factors p).card := by
          by_contra h0
          have hpz : UniqueFactorizationMonoid.factors p = 0 :=
            Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
          obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp.ne_zero
          rw [hpz, Multiset.prod_zero, one_mul] at hu
          exact hp.not_isUnit (hu ▸ u.isUnit)
        omega
      obtain ⟨d, x1, y1, hd0, hx10, hy10, hxeq, hyeq, hcop⟩ := ih x2 y2 hx2_ne hy2_ne (by omega)
      refine ⟨p * d, x1, y1, mul_ne_zero hp.ne_zero hd0, hx10, hy10, ?_, ?_, hcop⟩
      · rw [hx2, hxeq, mul_assoc]
      · rw [hy2, hyeq, mul_assoc]
    · exact ⟨1, x', y', one_ne_zero, hx', hy', (one_mul _).symm, (one_mul _).symm,
        fun p hp hpx hpy => hcom ⟨p, hp, hpx, hpy⟩⟩

abbrev Ω3 := AlgebraicClosure (ZMod 3)
abbrev PΩ := MvPowerSeries (Fin 2) Ω3

lemma three_eq_zero_Ω3 : (3 : Ω3) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) Ω3) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

lemma two_ne_zero_Ω3 : (2 : Ω3) ≠ 0 := by
  intro h
  have h1 : (2 : ZMod 3) = 0 := by
    apply (algebraMap (ZMod 3) Ω3).injective
    rw [map_ofNat, map_zero]; exact h
  exact absurd h1 (by decide)

lemma mvPowerSeries_isUnit_sq_Ω3 (u : PΩ) (hu : IsUnit u) : ∃ v : PΩ, v ^ 2 = u := by
  let R0 := MvPolynomial (Fin 2) Ω3
  let I0 : Ideal R0 := MvPolynomial.idealOfVars (Fin 2) Ω3
  let e : PΩ ≃ₐ[R0] AdicCompletion I0 R0 := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) Ω3
  let Ahat := AdicCompletion I0 R0
  let Ihat : Ideal Ahat := I0.map (algebraMap R0 Ahat)
  have hfg : I0.FG := IsNoetherian.noetherian I0
  have : IsAdicComplete Ihat Ahat := AdicCompletion.isAdicComplete_self I0 hfg
  have : HenselianRing Ahat Ihat := IsAdicComplete.henselianRing Ahat Ihat
  let c : Ω3 := MvPowerSeries.constantCoeff u
  have hc : c ≠ 0 := isUnit_iff_ne_zero.mp (MvPowerSeries.isUnit_iff_constantCoeff.mp hu)
  let poly : Polynomial Ω3 := Polynomial.X ^ 2 - Polynomial.C c
  have hdeg : poly.degree ≠ 0 := by
    rw [show poly.degree = 2 from Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) c]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root poly hdeg
  have hr2 : r ^ 2 = c := by
    have : r ^ 2 - c = 0 := by simpa [poly] using hr
    exact sub_eq_zero.mp this
  have hr0 : r ≠ 0 := fun h => hc (by rw [← hr2, h]; ring)
  let f : Polynomial Ahat := Polynomial.X ^ 2 - Polynomial.C (e u)
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C (e u) two_ne_zero
  let a0 : Ahat := e (MvPowerSeries.C r)
  have hfeval : f.eval a0 ∈ Ihat := by
    have hsub_zero : MvPowerSeries.constantCoeff (MvPowerSeries.C r ^ 2 - u) = 0 := by
      rw [map_sub, map_pow, MvPowerSeries.constantCoeff_C, hr2, sub_self]
    have hmem_m : MvPowerSeries.C r ^ 2 - u ∈
        Ideal.span ({MvPowerSeries.X 0, MvPowerSeries.X 1} : Set PΩ) := by
      let := mvPowerSeriesFin2_isLocalRing Ω3
      rw [← mvPowerSeriesFin2_maximalIdeal Ω3, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff, hsub_zero]
      exact not_isUnit_zero
    have hfeq : f.eval a0 = e (MvPowerSeries.C r ^ 2 - u) := by
      simp [f, a0, map_sub, map_pow]
    rw [hfeq]
    have hspan_map : (Ideal.span ({MvPowerSeries.X 0, MvPowerSeries.X 1} : Set PΩ)).map
        e.toRingHom ≤ Ihat := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, (rfl | rfl), rfl⟩
      · have hx : e (MvPowerSeries.X (0 : Fin 2)) = algebraMap R0 Ahat (MvPolynomial.X 0) := by
          rw [← MvPolynomial.coe_X]
          exact e.commutes (MvPolynomial.X (0 : Fin 2) : R0)
        rw [show e.toRingHom (MvPowerSeries.X 0) = e (MvPowerSeries.X 0) from rfl, hx]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
      · have hx : e (MvPowerSeries.X (1 : Fin 2)) = algebraMap R0 Ahat (MvPolynomial.X 1) := by
          rw [← MvPolynomial.coe_X]
          exact e.commutes (MvPolynomial.X (1 : Fin 2) : R0)
        rw [show e.toRingHom (MvPowerSeries.X 1) = e (MvPowerSeries.X 1) from rfl, hx]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨1, rfl⟩)
    exact hspan_map (Ideal.mem_map_of_mem e.toRingHom hmem_m)
  have hfderiv : IsUnit (Ideal.Quotient.mk Ihat (f.derivative.eval a0)) := by
    have hd : f.derivative = 2 * Polynomial.X := by
      simp [f, Polynomial.derivative_sub]; ring
    rw [hd, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hu2r : IsUnit ((2 : Ahat) * a0) := by
      have : (2 : Ahat) * a0 = e (MvPowerSeries.C (2 * r)) := by
        simp [a0, map_mul, map_ofNat]
      rw [this]
      have hcr : IsUnit (MvPowerSeries.C (σ := Fin 2) (2 * r)) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero_Ω3 hr0)
      exact hcr.map e.toRingHom
    exact hu2r.map (Ideal.Quotient.mk Ihat)
  obtain ⟨v', hv', _⟩ := HenselianRing.is_henselian f hf_mon a0 hfeval hfderiv
  refine ⟨(e.symm v' : PΩ), ?_⟩
  have hv2 : v' ^ 2 = e u := by
    have : v' ^ 2 - e u = 0 := by simpa [f, Polynomial.IsRoot] using hv'
    exact sub_eq_zero.mp this
  apply e.injective
  rw [map_pow, AlgEquiv.apply_symm_apply, hv2]

lemma fermat_descent_PΩ :
    ∀ (n : ℕ) (x y z : PΩ),
      x ≠ 0 → y ≠ 0 →
      ¬ IsUnit x → ¬ IsUnit y →
      (∀ p : PΩ, Irreducible p → p ∣ x → p ∣ y → False) →
      z ^ 2 + x ^ 4 + y ^ 4 = 0 →
      min x.order.toNat y.order.toNat ≤ n → False := by
  have : UniqueFactorizationMonoid PΩ := mvPowerSeriesFin2_ufm Ω3
  have h3P : (3 : PΩ) = 0 := by
    rw [← map_ofNat (MvPowerSeries.C (σ := Fin 2) (R := Ω3)) 3, three_eq_zero_Ω3, map_zero]
  -- Pick i ∈ Ω3 with i^2 = -1, and ζ = 1 + i
  have hi_ex : ∃ i : Ω3, i ^ 2 = -1 := by
    let poly : Polynomial Ω3 := Polynomial.X ^ 2 - Polynomial.C (-1 : Ω3)
    have hdeg : poly.degree ≠ 0 := by
      rw [show poly.degree = 2 from Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) (-1 : Ω3)]
      decide
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_root poly hdeg
    have hi' : i ^ 2 - (-1 : Ω3) = 0 := by simpa [poly] using hi
    exact ⟨i, by linear_combination hi'⟩
  obtain ⟨i, hi2⟩ := hi_ex
  have hi_ne0 : i ≠ 0 := fun h => by rw [h] at hi2; norm_num at hi2
  have hi_ne1 : i ≠ 1 := fun h => by
    rw [h] at hi2; exact two_ne_zero_Ω3 (by linear_combination hi2)
  have hi_ne_neg1 : i ≠ -1 := fun h => by
    rw [h] at hi2; exact two_ne_zero_Ω3 (by linear_combination hi2)
  let ζ : Ω3 := 1 + i
  have hζ_ne0 : ζ ≠ 0 := fun h => hi_ne_neg1 (by linear_combination h)
  have hζ2 : ζ ^ 2 = -i := by
    dsimp [ζ]; linear_combination hi2 + i * three_eq_zero_Ω3
  have hζ4 : ζ ^ 4 = -1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = (-i) ^ 2 := by rw [hζ2]
      _ = i ^ 2 := by ring
      _ = -1 := hi2
  let iP : PΩ := MvPowerSeries.C i
  let ζP : PΩ := MvPowerSeries.C ζ
  have hiP2 : iP ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
  have hζP2 : ζP ^ 2 = -iP := by rw [← map_pow, hζ2, map_neg]
  have hunitC : ∀ c : Ω3, c ≠ 0 → IsUnit (MvPowerSeries.C (σ := Fin 2) c) := fun c hc => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr hc
  have hcop_lin : ∀ (x y : PΩ) (a b : Ω3), a ≠ b →
      (∀ p : PΩ, Irreducible p → p ∣ x → p ∣ y → False) →
      ∀ p : PΩ, Irreducible p → p ∣ (x + MvPowerSeries.C a * y) →
        p ∣ (x + MvPowerSeries.C b * y) → False := by
    intro x y a b hab hcop p hp h1 h2
    have hdiff : p ∣ MvPowerSeries.C (a - b) * y := by
      have : MvPowerSeries.C (a - b) * y =
          (x + MvPowerSeries.C a * y) - (x + MvPowerSeries.C b * y) := by
        rw [map_sub]; ring
      rw [this]; exact dvd_sub h1 h2
    have hpy : p ∣ y := by
      obtain ⟨u, hu⟩ := hunitC (a - b) (sub_ne_zero.mpr hab)
      have h1' : p ∣ ((u⁻¹ : PΩˣ) : PΩ) * (MvPowerSeries.C (a - b) * y) := dvd_mul_of_dvd_right hdiff _
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h1'
    have hpx : p ∣ x := by
      have : x = (x + MvPowerSeries.C a * y) - MvPowerSeries.C a * y := by ring
      rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right hpy _)
    exact hcop p hp hpx hpy
  intro n
  induction n with
  | zero =>
    intro x y _ hx hy hxu hyu _ _ hmin
    have hox : 1 ≤ x.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (by by_contra h; exact hxu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))
    have hoy : 1 ≤ y.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (by by_contra h; exact hyu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))
    have hxfin : (x.order.toNat : ENat) = x.order := MvPowerSeries.ne_zero_iff_order_finite.mp hx
    have hyfin : (y.order.toNat : ENat) = y.order := MvPowerSeries.ne_zero_iff_order_finite.mp hy
    have hx1 : 1 ≤ x.order.toNat := by rw [← hxfin] at hox; exact_mod_cast hox
    have hy1 : 1 ≤ y.order.toNat := by rw [← hyfin] at hoy; exact_mod_cast hoy
    omega
  | succ n ih =>
    intro x y z hx hy hxu hyu hcop heq hmin
    let f1 : PΩ := x + MvPowerSeries.C (-ζ) * y
    let f2 : PΩ := x + MvPowerSeries.C ζ * y
    let f3 : PΩ := x + MvPowerSeries.C (-(i * ζ)) * y
    let f4 : PΩ := x + MvPowerSeries.C (i * ζ) * y
    have hprod : f1 * f2 * f3 * f4 = (iP * z) ^ 2 := by
      have hfac : f1 * f2 * f3 * f4 = x ^ 4 + y ^ 4 := by
        have h12 : f1 * f2 = x ^ 2 + iP * y ^ 2 := by
          dsimp [f1, f2]
          rw [map_neg]
          linear_combination -y ^ 2 * hζP2
        have h34 : f3 * f4 = x ^ 2 - iP * y ^ 2 := by
          dsimp [f3, f4]
          rw [map_neg, map_mul]
          linear_combination -y ^ 2 * (iP ^ 2 * hζP2) + y ^ 2 * (iP * hiP2)
        calc f1 * f2 * f3 * f4 = (f1 * f2) * (f3 * f4) := by ring
          _ = (x ^ 2 + iP * y ^ 2) * (x ^ 2 - iP * y ^ 2) := by rw [h12, h34]
          _ = x ^ 4 - iP ^ 2 * y ^ 4 := by ring
          _ = x ^ 4 + y ^ 4 := by rw [hiP2]; ring
      rw [hfac, mul_pow, hiP2]
      linear_combination heq
    have hne_pair : ∀ c : Ω3, c ≠ 0 → x + MvPowerSeries.C c * y ≠ 0 := by
      intro c hc h0
      have hx_eq : x = MvPowerSeries.C (-c) * y := by
        rw [map_neg]; linear_combination h0
      have hy_div_x : y ∣ x := ⟨MvPowerSeries.C (-c), by rw [hx_eq, mul_comm]⟩
      have hfz : UniqueFactorizationMonoid.factors y ≠ 0 := by
        intro h
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hy
        rw [h, Multiset.prod_zero, one_mul] at hu
        exact hyu (hu ▸ u.isUnit)
      obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfz
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
      have hp_y := UniqueFactorizationMonoid.dvd_of_mem_factors hp_mem
      exact hcop p hp_irr (hp_y.trans hy_div_x) hp_y
    have hf1_ne : f1 ≠ 0 := hne_pair (-ζ) (neg_ne_zero.mpr hζ_ne0)
    have hf2_ne : f2 ≠ 0 := hne_pair ζ hζ_ne0
    have hf3_ne : f3 ≠ 0 := hne_pair (-(i * ζ)) (neg_ne_zero.mpr (mul_ne_zero hi_ne0 hζ_ne0))
    have hf4_ne : f4 ≠ 0 := hne_pair (i * ζ) (mul_ne_zero hi_ne0 hζ_ne0)
    have h12_ne : -ζ ≠ ζ := fun h =>
      mul_ne_zero two_ne_zero_Ω3 hζ_ne0 (by linear_combination -h)
    have h13_ne : -ζ ≠ -(i * ζ) := fun h =>
      mul_ne_zero (sub_ne_zero.mpr hi_ne1.symm) hζ_ne0 (by linear_combination -h)
    have h14_ne : -ζ ≠ i * ζ := fun h =>
      mul_ne_zero (sub_ne_zero.mpr hi_ne_neg1) hζ_ne0 (by linear_combination -h)
    have h23_ne : ζ ≠ -(i * ζ) := fun h =>
      mul_ne_zero (sub_ne_zero.mpr hi_ne_neg1) hζ_ne0 (by linear_combination h)
    have h24_ne : ζ ≠ i * ζ := fun h =>
      mul_ne_zero (sub_ne_zero.mpr hi_ne1.symm) hζ_ne0 (by linear_combination h)
    have h34_ne : -(i * ζ) ≠ i * ζ := fun h =>
      mul_ne_zero two_ne_zero_Ω3 (mul_ne_zero hi_ne0 hζ_ne0) (by linear_combination -h)
    have hcop_prod : ∀ {u v w : PΩ},
        (∀ p, Irreducible p → p ∣ u → p ∣ v → False) →
        (∀ p, Irreducible p → p ∣ u → p ∣ w → False) →
        ∀ p, Irreducible p → p ∣ u → p ∣ v * w → False := by
      intro u v w huv huw p hp hpu hpvw
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hpvw with hv | hw
      · exact huv p hp hpu hv
      · exact huw p hp hpu hw
    have hcop1_234 : ∀ p, Irreducible p → p ∣ f1 → p ∣ f2 * f3 * f4 → False :=
      hcop_prod (hcop_prod (hcop_lin x y _ _ h12_ne hcop) (hcop_lin x y _ _ h13_ne hcop))
        (hcop_lin x y _ _ h14_ne hcop)
    have hcop2_134 : ∀ p, Irreducible p → p ∣ f2 → p ∣ f1 * f3 * f4 → False :=
      hcop_prod (hcop_prod (hcop_lin x y _ _ h12_ne.symm hcop) (hcop_lin x y _ _ h23_ne hcop))
        (hcop_lin x y _ _ h24_ne hcop)
    have hcop3_124 : ∀ p, Irreducible p → p ∣ f3 → p ∣ f1 * f2 * f4 → False :=
      hcop_prod (hcop_prod (hcop_lin x y _ _ h13_ne.symm hcop) (hcop_lin x y _ _ h23_ne.symm hcop))
        (hcop_lin x y _ _ h34_ne hcop)
    have hcop4_123 : ∀ p, Irreducible p → p ∣ f4 → p ∣ f1 * f2 * f3 → False :=
      hcop_prod (hcop_prod (hcop_lin x y _ _ h14_ne.symm hcop) (hcop_lin x y _ _ h24_ne.symm hcop))
        (hcop_lin x y _ _ h34_ne.symm hcop)
    have hsq_of : ∀ (a b : PΩ), a ≠ 0 → b ≠ 0 → a * b = (iP * z) ^ 2 →
        (∀ p, Irreducible p → p ∣ a → p ∣ b → False) → ∃ w : PΩ, w ^ 2 = a := by
      intro a b ha hb hab hc
      obtain ⟨u, s, hu, rfl⟩ := ufm_factor_square_of_coprime ha hb hab hc
      obtain ⟨v, rfl⟩ := mvPowerSeries_isUnit_sq_Ω3 u hu
      exact ⟨v * s, by ring⟩
    obtain ⟨w1, hw1⟩ := hsq_of f1 (f2 * f3 * f4) hf1_ne (mul_ne_zero (mul_ne_zero hf2_ne hf3_ne) hf4_ne)
      (by rw [← hprod]; ring) hcop1_234
    obtain ⟨w2, hw2⟩ := hsq_of f2 (f1 * f3 * f4) hf2_ne (mul_ne_zero (mul_ne_zero hf1_ne hf3_ne) hf4_ne)
      (by rw [← hprod]; ring) hcop2_134
    obtain ⟨w3, hw3⟩ := hsq_of f3 (f1 * f2 * f4) hf3_ne (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf4_ne)
      (by rw [← hprod]; ring) hcop3_124
    obtain ⟨w4, hw4⟩ := hsq_of f4 (f1 * f2 * f3) hf4_ne (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne)
      (by rw [← hprod]; ring) hcop4_123
    have hw1_ne : w1 ≠ 0 := fun h => hf1_ne (by rw [← hw1, h]; ring)
    have hw2_ne : w2 ≠ 0 := fun h => hf2_ne (by rw [← hw2, h]; ring)
    have hx_c0 : MvPowerSeries.constantCoeff x = 0 := by
      by_contra h; exact hxu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    have hy_c0 : MvPowerSeries.constantCoeff y = 0 := by
      by_contra h; exact hyu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    have hw1_nu : ¬ IsUnit w1 := by
      intro hu
      have hc0 : MvPowerSeries.constantCoeff (w1 ^ 2) = 0 := by
        rw [hw1]; simp [f1, hx_c0, hy_c0]
      rw [map_pow] at hc0
      exact (isUnit_iff_ne_zero.mp (MvPowerSeries.isUnit_iff_constantCoeff.mp hu))
        (eq_zero_of_pow_eq_zero hc0)
    have hw2_nu : ¬ IsUnit w2 := by
      intro hu
      have hc0 : MvPowerSeries.constantCoeff (w2 ^ 2) = 0 := by
        rw [hw2]; simp [f2, hx_c0, hy_c0]
      rw [map_pow] at hc0
      exact (isUnit_iff_ne_zero.mp (MvPowerSeries.isUnit_iff_constantCoeff.mp hu))
        (eq_zero_of_pow_eq_zero hc0)
    have hsum_w : w1 ^ 2 + w2 ^ 2 = -x := by
      rw [hw1, hw2]; dsimp [f1, f2]; rw [map_neg]; linear_combination x * h3P
    have hdiff_w : w1 ^ 2 - w2 ^ 2 = ζP * y := by
      rw [hw1, hw2]; dsimp [f1, f2]; rw [map_neg]; linear_combination -ζP * y * h3P
    have hcop_w : ∀ p : PΩ, Irreducible p → p ∣ w1 → p ∣ w2 → False := by
      intro p hp hp1 hp2
      have hpx : p ∣ x := by
        have hneg : p ∣ -x := by
          rw [← hsum_w]
          exact dvd_add (hp1.trans (dvd_pow_self _ two_ne_zero))
            (hp2.trans (dvd_pow_self _ two_ne_zero))
        exact dvd_neg.mp hneg
      have hpy : p ∣ y := by
        have h1 : p ∣ ζP * y := by
          rw [← hdiff_w]
          exact dvd_sub (hp1.trans (dvd_pow_self _ two_ne_zero))
            (hp2.trans (dvd_pow_self _ two_ne_zero))
        obtain ⟨u, hu⟩ := hunitC ζ hζ_ne0
        have h2 : p ∣ ((u⁻¹ : PΩˣ) : PΩ) * (ζP * y) := dvd_mul_of_dvd_right h1 _
        dsimp only [ζP] at h2
        rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2
      exact hcop p hp hpx hpy
    have heq_w : (w3 * w4) ^ 2 + w1 ^ 4 + w2 ^ 4 = 0 := by
      have h34 : (w3 * w4) ^ 2 = x ^ 2 - iP * y ^ 2 := by
        rw [mul_pow, hw3, hw4]; dsimp [f3, f4]
        rw [map_neg, map_mul]
        linear_combination -y ^ 2 * (iP ^ 2 * hζP2) + y ^ 2 * (iP * hiP2)
      have hx2 : x ^ 2 = w1 ^ 4 - w1 ^ 2 * w2 ^ 2 + w2 ^ 4 := by
        have : (-x) ^ 2 = (w1 ^ 2 + w2 ^ 2) ^ 2 := congrArg (· ^ 2) hsum_w.symm
        linear_combination this + w1 ^ 2 * w2 ^ 2 * h3P
      have hy2 : -iP * y ^ 2 = w1 ^ 4 + w1 ^ 2 * w2 ^ 2 + w2 ^ 4 := by
        have : (ζP * y) ^ 2 = (w1 ^ 2 - w2 ^ 2) ^ 2 := congrArg (· ^ 2) hdiff_w.symm
        linear_combination this - y ^ 2 * hζP2 - w1 ^ 2 * w2 ^ 2 * h3P
      linear_combination h34 + hx2 + hy2 + (w1 ^ 4 + w2 ^ 4) * h3P
    -- Order strictly drops!
    have hord_le : min w1.order.toNat w2.order.toNat ≤ n := by
      have hw1_fin : (w1.order.toNat : ENat) = w1.order :=
        MvPowerSeries.ne_zero_iff_order_finite.mp hw1_ne
      have hw2_fin : (w2.order.toNat : ENat) = w2.order :=
        MvPowerSeries.ne_zero_iff_order_finite.mp hw2_ne
      have hx_fin : (x.order.toNat : ENat) = x.order :=
        MvPowerSeries.ne_zero_iff_order_finite.mp hx
      have hy_fin : (y.order.toNat : ENat) = y.order :=
        MvPowerSeries.ne_zero_iff_order_finite.mp hy
      have hw1_sq : (w1 ^ 2).order = w1.order + w1.order := by
        rw [sq, MvPowerSeries.order_mul]
      have hw2_sq : (w2 ^ 2).order = w2.order + w2.order := by
        rw [sq, MvPowerSeries.order_mul]
      have hle_x : min (w1 ^ 2).order (w2 ^ 2).order ≤ x.order := by
        have h1 := MvPowerSeries.min_order_le_add (f := w1 ^ 2) (g := w2 ^ 2)
        rwa [hsum_w, MvPowerSeries.order_neg] at h1
      have hle_y : min (w1 ^ 2).order (w2 ^ 2).order ≤ y.order := by
        have h1 := MvPowerSeries.min_order_le_add (f := w1 ^ 2) (g := -(w2 ^ 2))
        rw [MvPowerSeries.order_neg, ← sub_eq_add_neg, hdiff_w, MvPowerSeries.order_mul] at h1
        have hζ_ord : ζP.order = 0 := by
          by_contra h
          exact hζ_ne0 (by
            simpa [ζP] using MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
        rwa [hζ_ord, zero_add] at h1
      have h2x : 2 * min w1.order.toNat w2.order.toNat ≤ x.order.toNat := by
        rw [hw1_sq, hw2_sq, ← hw1_fin, ← hw2_fin, ← hx_fin, ← Nat.cast_add, ← Nat.cast_add] at hle_x
        rcases min_le_iff.mp hle_x with h | h <;> (rw [Nat.cast_le] at h; omega)
      have h2y : 2 * min w1.order.toNat w2.order.toNat ≤ y.order.toNat := by
        rw [hw1_sq, hw2_sq, ← hw1_fin, ← hw2_fin, ← hy_fin, ← Nat.cast_add, ← Nat.cast_add] at hle_y
        rcases min_le_iff.mp hle_y with h | h <;> (rw [Nat.cast_le] at h; omega)
      have hw1_pos : 1 ≤ w1.order.toNat := by
        have h1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
          by_contra h
          exact hw1_nu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))
        rw [← hw1_fin] at h1; exact_mod_cast h1
      have hw2_pos : 1 ≤ w2.order.toNat := by
        have h1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
          by_contra h
          exact hw2_nu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))
        rw [← hw2_fin] at h1; exact_mod_cast h1
      omega
    exact ih w1 w2 (w3 * w4) hw1_ne hw2_ne hw1_nu hw2_nu hcop_w heq_w hord_le

lemma mvPowerSeries_dvd_or_dvd_Ω3 (x y z : PΩ) (hx : x ≠ 0) (heq : z ^ 2 + x ^ 4 + y ^ 4 = 0) :
    x ∣ y ∨ y ∣ x := by
  let : UniqueFactorizationMonoid PΩ := mvPowerSeriesFin2_ufm Ω3
  by_cases hy : y = 0
  · left; exact hy.symm ▸ dvd_zero x
  obtain ⟨d, x1, y1, hd0, hx10, hy10, hxeq, hyeq, hcop⟩ := ufm_exists_coprime_factor hx hy
  have hd2_dvd_z : d ^ 2 ∣ z := by
    apply ufm_dvd_of_pow_two_dvd_pow_two
    refine ⟨-(x1 ^ 4 + y1 ^ 4), ?_⟩
    rw [hxeq, hyeq] at heq
    linear_combination heq
  obtain ⟨z1, hz1⟩ := hd2_dvd_z
  have heq1 : z1 ^ 2 + x1 ^ 4 + y1 ^ 4 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hd0)
    rw [mul_zero]
    rw [hxeq, hyeq, hz1] at heq
    linear_combination heq
  by_cases hx1u : IsUnit x1
  · left
    obtain ⟨u, hu⟩ := hx1u
    refine ⟨((u⁻¹ : PΩˣ) : PΩ) * y1, ?_⟩
    rw [hxeq, hyeq, ← hu]; ring_nf
    rw [mul_assoc (d * y1), Units.mul_inv, mul_one]
  · by_cases hy1u : IsUnit y1
    · right
      obtain ⟨u, hu⟩ := hy1u
      refine ⟨((u⁻¹ : PΩˣ) : PΩ) * x1, ?_⟩
      rw [hxeq, hyeq, ← hu]; ring_nf
      rw [mul_assoc (d * x1), Units.mul_inv, mul_one]
    · exact absurd (fermat_descent_PΩ _ x1 y1 z1 hx10 hy10 hx1u hy1u hcop heq1 le_rfl) id

/-! ### Section 2C: Completion isomorphism `MvPowerSeries (Fin 2) L ≃+* Bhat` -/

lemma exists_coeffField_section (B : Type*) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [Algebra (ZMod 3) B] [Finite (ResidueField B)] :
    let Bhat := AdicCompletion (maximalIdeal B) B
    let rL : Bhat →+* ResidueField B :=
      (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective B)).symm.toRingHom.comp
        (residue Bhat)
    ∃ ι : ResidueField B →+* Bhat, rL.comp ι = RingHom.id (ResidueField B) := by
  classical
  let Bhat := AdicCompletion (maximalIdeal B) B
  let L := ResidueField B
  let : Fintype L := Fintype.ofFinite L
  let eRes := (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective B)).symm
  let rL : Bhat →+* L := eRes.toRingHom.comp (residue Bhat)
  have hrL_surj : Function.Surjective rL :=
    eRes.surjective.comp residue_surjective
  have : HenselianRing Bhat (maximalIdeal Bhat) :=
    IsAdicComplete.henselianRing Bhat (maximalIdeal Bhat)
  have : HenselianLocalRing Bhat := by
    refine ⟨fun f hf a0 h1 h2 => ?_⟩
    have hu : IsUnit (Ideal.Quotient.mk (maximalIdeal Bhat) (f.derivative.eval a0)) :=
      h2.map (Ideal.Quotient.mk (maximalIdeal Bhat))
    exact HenselianRing.is_henselian (I := maximalIdeal Bhat) f hf a0 h1 hu
  -- Algebraic structure of ZMod 3 on L and Bhat
  let : Algebra (ZMod 3) L := ((residue B).comp (algebraMap (ZMod 3) B)).toAlgebra
  let : Algebra (ZMod 3) Bhat :=
    ((algebraMap B Bhat).comp (algebraMap (ZMod 3) B)).toAlgebra
  have hrL_zmod : ∀ c : ZMod 3, rL (algebraMap (ZMod 3) Bhat c) = algebraMap (ZMod 3) L c := by
    intro c
    have h1 : ∀ z : ZMod 3, rL (algebraMap (ZMod 3) Bhat z) =
        (rL.comp (algebraMap (ZMod 3) Bhat)) z := fun _ => rfl
    rw [h1]
    have huniq : rL.comp (algebraMap (ZMod 3) Bhat) = algebraMap (ZMod 3) L :=
      Subsingleton.elim _ _
    rw [huniq]
  -- Pick generator u of cyclic group Lˣ
  obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := Lˣ)
  let P : Polynomial (ZMod 3) := minpoly (ZMod 3) (u : L)
  have hu_int : IsIntegral (ZMod 3) (u : L) := Algebra.IsIntegral.isIntegral (u : L)
  have hP_mon : P.Monic := minpoly.monic hu_int
  have hP_dvd : P ∣ Polynomial.X ^ (Fintype.card L - 1) - 1 := by
    apply minpoly.dvd (ZMod 3) (u : L)
    simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
    have hcard : (u : L) ^ (Fintype.card L - 1) = 1 := by
      have h1 : u ^ Fintype.card Lˣ = 1 := pow_card_eq_one
      rw [Fintype.card_units] at h1
      exact congrArg Units.val h1
    rw [hcard, sub_self]
  -- Show P'(u) ≠ 0 in L because card L is divisible by 3!
  have h3L : (3 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) L) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have hcard_dvd : (Fintype.card L : L) = 0 := by
    have hcard_pow : Fintype.card L = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) L :=
      Module.card_eq_pow_finrank (K := ZMod 3) (V := L)
    have hpos : 0 < Module.finrank (ZMod 3) L := Module.finrank_pos
    rw [hcard_pow, ZMod.card 3]
    push_cast
    rw [h3L, zero_pow hpos.ne']
  have hP'_ne : Polynomial.aeval (u : L) P.derivative ≠ 0 := by
    obtain ⟨Q, hQ⟩ := hP_dvd
    have hd := congrArg Polynomial.derivative hQ
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_mul] at hd
    have hev := congrArg (Polynomial.aeval (u : L)) hd
    simp only [map_mul, map_add, map_pow, map_natCast, Polynomial.aeval_X] at hev
    have hP0 : Polynomial.aeval (u : L) P = 0 := minpoly.aeval (ZMod 3) (u : L)
    rw [hP0, zero_mul, add_zero] at hev
    intro h0
    rw [h0, zero_mul] at hev
    have hq_pos : 1 ≤ Fintype.card L := Fintype.card_pos
    have hcast : ((Fintype.card L - 1 : ℕ) : L) = -1 := by
      have h1 : ((Fintype.card L - 1 : ℕ) : L) + ((1 : ℕ) : L) = (Fintype.card L : L) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hq_pos]
      rw [Nat.cast_one, hcard_dvd] at h1
      linear_combination h1
    rw [hcast] at hev
    have hu_pow_ne : (u : L) ^ (Fintype.card L - 1 - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero u)
    exact hu_pow_ne (by linear_combination -hev)
  -- Apply Hensel's lemma to P mapped to Bhat[X]
  let Phat : Polynomial Bhat := P.map (algebraMap (ZMod 3) Bhat)
  have hPhat_mon : Phat.Monic := hP_mon.map _
  have hcomp : rL.comp (algebraMap (ZMod 3) Bhat) = algebraMap (ZMod 3) L :=
    Subsingleton.elim _ _
  have hPhat_root : Phat.eval₂ rL (u : L) = 0 := by
    rw [Polynomial.eval₂_map, hcomp]
    exact minpoly.aeval (ZMod 3) (u : L)
  have hPhat_deriv : Phat.derivative.eval₂ rL (u : L) ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, hcomp]
    exact hP'_ne
  have hHens3 := ((HenselianLocalRing.TFAE Bhat).out 0 2).mp (inferInstance : HenselianLocalRing Bhat)
  obtain ⟨α, hα_root, hα_res⟩ :=
    hHens3 rL hrL_surj Phat hPhat_mon (u : L) hPhat_root hPhat_deriv
  -- Build L →+* Bhat via (ZMod 3)[X] / (P) ≃+* L
  let evL : Polynomial (ZMod 3) →ₐ[ZMod 3] L := Polynomial.aeval (u : L)
  have hevL_surj : Function.Surjective evL := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · let yu : Lˣ := Units.mk0 y hy
      obtain ⟨k, hk⟩ := hu_gen yu
      have hk' : ∃ m : ℕ, u ^ m = yu := by
        have hpos : (0 : ℤ) < Fintype.card Lˣ := Nat.cast_pos.mpr Fintype.card_pos
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hpos.ne')
        refine ⟨m, ?_⟩
        rw [← zpow_natCast, ← hm]
        have hdiv := Int.emod_add_mul_ediv k (Fintype.card Lˣ)
        have hord : u ^ (Fintype.card Lˣ : ℤ) = 1 := by
          rw [zpow_natCast]; exact pow_card_eq_one
        calc u ^ (k % Fintype.card Lˣ)
            = u ^ (k % Fintype.card Lˣ) * (u ^ (Fintype.card Lˣ : ℤ)) ^ (k / Fintype.card Lˣ) := by
              rw [hord, one_zpow, mul_one]
          _ = u ^ (k % Fintype.card Lˣ + Fintype.card Lˣ * (k / Fintype.card Lˣ)) := by
              rw [← zpow_mul, ← zpow_add]
          _ = u ^ k := by rw [hdiv]
          _ = yu := hk
      obtain ⟨m, hm⟩ := hk'
      refine ⟨Polynomial.X ^ m, ?_⟩
      simp only [evL, map_pow, Polynomial.aeval_X]
      exact congrArg Units.val hm
  have hker_evL : RingHom.ker evL.toRingHom = Ideal.span {P} := by
    ext q
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact ⟨fun h => minpoly.dvd (ZMod 3) (u : L) h, fun ⟨s, hs⟩ => by
      change Polynomial.aeval (u : L) q = 0
      rw [hs, map_mul, minpoly.aeval, zero_mul]⟩
  let eL : (Polynomial (ZMod 3) ⧸ Ideal.span {P}) ≃+* L :=
    (Ideal.quotEquivOfEq hker_evL.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := evL.toRingHom) hevL_surj)
  let evB : Polynomial (ZMod 3) →+* Bhat :=
    Polynomial.eval₂RingHom (algebraMap (ZMod 3) Bhat) α
  have hP_ker : Ideal.span {P} ≤ RingHom.ker evB := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change P.eval₂ (algebraMap (ZMod 3) Bhat) α = 0
    rw [← Polynomial.eval_map]
    exact hα_root
  let ψ : (Polynomial (ZMod 3) ⧸ Ideal.span {P}) →+* Bhat :=
    Ideal.Quotient.lift (Ideal.span {P}) evB (fun q hq => hP_ker hq)
  let ι : L →+* Bhat := ψ.comp eL.symm.toRingHom
  refine ⟨ι, ?_⟩
  ext y
  obtain ⟨q, rfl⟩ := hevL_surj y
  have heq_eL : eL.symm (evL q) = Ideal.Quotient.mk (Ideal.span {P}) q := by
    apply eL.injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  change rL (ψ (eL.symm (evL q))) = evL q
  rw [heq_eL]
  change rL (evB q) = Polynomial.aeval (u : L) q
  rw [show evB q = q.eval₂ (algebraMap (ZMod 3) Bhat) α from rfl,
    Polynomial.hom_eval₂, hcomp, hα_res]
  rfl

lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (hIJ : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hIJ

lemma adicCompletion_ringEquiv_mvPowerSeries_fin2
    (B : Type*) [CommRing B] [IsRegularLocalRing B] [Algebra (ZMod 3) B]
    (hdim : ringKrullDim B = 2) [Finite (ResidueField B)] :
    Nonempty (MvPowerSeries (Fin 2) (ResidueField B) ≃+* AdicCompletion (maximalIdeal B) B) := by
  let m := maximalIdeal B
  let Bhat := AdicCompletion m B
  let L := ResidueField B
  let mhat := maximalIdeal Bhat
  have hmhat_eq : mhat = m.map (algebraMap B Bhat) := AdicCompletion.maximalIdeal_eq_map
  have hfg : m.FG := IsNoetherian.noetherian m
  have hspan2 : m.spanFinrank = 2 := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)
    rw [hdim] at this
    exact_mod_cast this
  -- Pick 2 generators s, t of m
  have hgen_card : m.generators.ncard = 2 := by rw [Submodule.FG.generators_ncard hfg, hspan2]
  obtain ⟨s, t, _, hst_gen⟩ := Set.ncard_eq_two.mp hgen_card
  have hm_span : m = Ideal.span {s, t} := by
    rw [← Submodule.span_generators m, hst_gen]
  have hs_m : s ∈ m := hm_span ▸ Ideal.subset_span (Set.mem_insert _ _)
  have ht_m : t ∈ m := hm_span ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let sh : Bhat := algebraMap B Bhat s
  let th : Bhat := algebraMap B Bhat t
  have hmhat_span : mhat = Ideal.span {sh, th} := by
    have hmap : Ideal.map (algebraMap B Bhat) m = Ideal.map (algebraMap B Bhat) (Ideal.span {s, t}) :=
      congrArg (Ideal.map (algebraMap B Bhat)) hm_span
    rw [hmhat_eq, hmap, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hsh_m : sh ∈ mhat := hmhat_span ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hth_m : th ∈ mhat := hmhat_span ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  -- Coefficient field section ι : L →+* Bhat
  let eRes := (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective B)).symm
  let rL : Bhat →+* L := eRes.toRingHom.comp (residue Bhat)
  obtain ⟨ι, hι⟩ := exists_coeffField_section B
  have hker_rL : RingHom.ker rL = mhat := by
    ext x
    change eRes (residue Bhat x) = 0 ↔ x ∈ mhat
    rw [map_eq_zero_iff eRes eRes.injective]
    exact IsLocalRing.residue_eq_zero_iff x
  -- Polynomial map φ0 : MvPolynomial (Fin 2) L →+* Bhat
  let φ0 : MvPolynomial (Fin 2) L →+* Bhat := MvPolynomial.eval₂Hom ι ![sh, th]
  have hφ0_ideal : ∀ n : ℕ, (MvPolynomial.idealOfVars (Fin 2) L) ^ n ≤ (mhat ^ n).comap φ0 := by
    intro n
    have h1 : MvPolynomial.idealOfVars (Fin 2) L ≤ mhat.comap φ0 := by
      rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      fin_cases i
      · simpa [φ0] using hsh_m
      · simpa [φ0] using hth_m
    calc (MvPolynomial.idealOfVars (Fin 2) L) ^ n
        ≤ (mhat.comap φ0) ^ n := ideal_pow_mono h1 n
      _ ≤ (mhat ^ n).comap φ0 := by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact ideal_pow_mono Ideal.map_comap_le n
  -- Kernel of AdicCompletion.eval m B n equals mhat ^ n!
  have hker_eval : ∀ n : ℕ, ∀ x : Bhat, AdicCompletion.eval m B n x = 0 ↔ x ∈ mhat ^ n := by
    intro n x
    have h1 := AdicCompletion.pow_smul_top_eq_ker_eval (M := B) (n := n) hfg
    rw [← LinearMap.mem_ker, ← h1]
    have h3 : (m ^ n • (⊤ : Submodule B Bhat)) = Submodule.restrictScalars B (mhat ^ n) := by
      rw [hmhat_eq, ← Ideal.map_pow, ← Ideal.smul_top_eq_map]
    rw [← Submodule.mem_toAddSubmonoid, h3]
    rfl
  -- Construct Φ : MvPowerSeries (Fin 2) L →+* Bhat
  let Φfun : MvPowerSeries (Fin 2) L → Bhat := fun f =>
    ⟨fun n => AdicCompletion.eval m B n (φ0 (f.truncTotal n)), by
      intro k n hkn
      have hdiff : f.truncTotal n - f.truncTotal k ∈ MvPolynomial.idealOfVars (Fin 2) L ^ k :=
        MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hkn le_rfl f
      have hdiff_mhat : φ0 (f.truncTotal n) - φ0 (f.truncTotal k) ∈ mhat ^ k := by
        rw [← map_sub]; exact hφ0_ideal k hdiff
      have h0 : AdicCompletion.eval m B k (φ0 (f.truncTotal n) - φ0 (f.truncTotal k)) = 0 :=
        (hker_eval k _).mpr hdiff_mhat
      rw [map_sub, sub_eq_zero] at h0
      have htrans := (φ0 (f.truncTotal n)).2 hkn
      exact htrans.trans h0⟩
  have hΦ_eval : ∀ (f : MvPowerSeries (Fin 2) L) (n : ℕ),
      AdicCompletion.eval m B n (Φfun f) = AdicCompletion.eval m B n (φ0 (f.truncTotal n)) :=
    fun _ _ => rfl
  let Φ : MvPowerSeries (Fin 2) L →+* Bhat :=
    { toFun := Φfun
      map_one' := by
        ext n
        by_cases hn : n = 0
        · subst hn
          have : Subsingleton (B ⧸ (m ^ 0 • (⊤ : Submodule B B))) := by
            rw [pow_zero, Ideal.one_eq_top, smul_eq_mul, Ideal.top_mul]
            exact Submodule.Quotient.subsingleton_iff.mpr rfl
          exact Subsingleton.elim _ _
        · change AdicCompletion.eval m B n (φ0 ((1 : MvPowerSeries (Fin 2) L).truncTotal n)) =
            AdicCompletion.eval m B n 1
          rw [MvPowerSeries.truncTotal_one hn, map_one]
      map_mul' := fun f g => by
        ext n
        change AdicCompletion.eval m B n (φ0 ((f * g).truncTotal n)) =
          AdicCompletion.eval m B n (Φfun f * Φfun g)
        have hmul1 : AdicCompletion.eval m B n (φ0 ((f * g).truncTotal n)) =
            AdicCompletion.eval m B n (φ0 (f.truncTotal n) * φ0 (g.truncTotal n)) := by
          rw [← map_mul φ0, ← sub_eq_zero, ← map_sub (AdicCompletion.eval m B n),
            ← map_sub φ0, hker_eval]
          exact hφ0_ideal n (MvPowerSeries.truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars f g)
        have hmul2 : φ0 (f.truncTotal n) - Φfun f ∈ mhat ^ n := by
          rw [← hker_eval, map_sub, sub_eq_zero, hΦ_eval]
        have hmul3 : φ0 (g.truncTotal n) - Φfun g ∈ mhat ^ n := by
          rw [← hker_eval, map_sub, sub_eq_zero, hΦ_eval]
        rw [hmul1, ← sub_eq_zero, ← map_sub, hker_eval]
        have hident : φ0 (f.truncTotal n) * φ0 (g.truncTotal n) - Φfun f * Φfun g =
            (φ0 (f.truncTotal n) - Φfun f) * φ0 (g.truncTotal n) +
            Φfun f * (φ0 (g.truncTotal n) - Φfun g) := by ring
        rw [hident]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmul2) (Ideal.mul_mem_left _ _ hmul3)
      map_zero' := by
        ext n
        change AdicCompletion.eval m B n (φ0 ((0 : MvPowerSeries (Fin 2) L).truncTotal n)) =
          AdicCompletion.eval m B n 0
        rw [map_zero, map_zero]
      map_add' := fun f g => by
        ext n
        change AdicCompletion.eval m B n (φ0 ((f + g).truncTotal n)) =
          AdicCompletion.eval m B n (Φfun f + Φfun g)
        rw [map_add, map_add, map_add, map_add, hΦ_eval, hΦ_eval] }
  -- Surjectivity of Φ: approximate x ∈ Bhat by homogeneous polynomials p_k of degree k
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    -- Any element of mhat ^ n is a Bhat-linear combination of sh^a * th^b with a + b = n
    have hmhat_pow : ∀ n : ℕ, ∀ y ∈ mhat ^ n,
        ∃ coeff : Fin (n + 1) → Bhat,
          y = ∑ k : Fin (n + 1), coeff k * (sh ^ k.1 * th ^ (n - k.1)) := by
      intro n
      induction n with
      | zero =>
        intro y _
        exact ⟨fun _ => y, by simp⟩
      | succ n ih =>
        intro y hy
        have hy' : y ∈ mhat ^ n * Ideal.span ({sh, th} : Set Bhat) := by
          rwa [← hmhat_span, ← pow_succ]
        -- Every element of (mhat^n) * span {sh, th} is a sum of a*sh + b*th with a, b ∈ mhat^n
        have hmem_add : ∀ z ∈ mhat ^ n * Ideal.span ({sh, th} : Set Bhat),
            ∃ u v : Bhat, u ∈ mhat ^ n ∧ v ∈ mhat ^ n ∧ z = u * sh + v * th := by
          intro z hz
          rw [← smul_eq_mul] at hz
          refine Submodule.smul_induction_on hz ?_ ?_
          · intro a ha b hb
            rw [Ideal.mem_span_pair] at hb
            obtain ⟨c1, c2, rfl⟩ := hb
            exact ⟨a * c1, a * c2, Ideal.mul_mem_right c1 _ ha, Ideal.mul_mem_right c2 _ ha, by
              rw [smul_eq_mul]; ring⟩
          · rintro z1 z2 ⟨u1, v1, hu1, hv1, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩
            exact ⟨u1 + u2, v1 + v2, Ideal.add_mem _ hu1 hu2, Ideal.add_mem _ hv1 hv2, by ring⟩
        obtain ⟨u, v, hu, hv, rfl⟩ := hmem_add y hy'
        obtain ⟨cu, hcu⟩ := ih u hu
        obtain ⟨cv, hcv⟩ := ih v hv
        let coeff : Fin (n + 2) → Bhat := fun k =>
          (if h1 : 0 < k.1 then cu ⟨k.1 - 1, by omega⟩ else 0) +
          (if h2 : k.1 < n + 1 then cv ⟨k.1, h2⟩ else 0)
        refine ⟨coeff, ?_⟩
        rw [hcu, hcv, Finset.sum_mul, Finset.sum_mul]
        have hsum1 : ∑ k : Fin (n + 2),
            (if h1 : 0 < k.1 then cu ⟨k.1 - 1, by omega⟩ else 0) * (sh ^ k.1 * th ^ (n + 1 - k.1)) =
            ∑ j : Fin (n + 1), cu j * (sh ^ j.1 * th ^ (n - j.1)) * sh := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
          have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
          rw [hsub, pow_succ]; ring
        have hsum2 : ∑ k : Fin (n + 2),
            (if h2 : k.1 < n + 1 then cv ⟨k.1, h2⟩ else 0) * (sh ^ k.1 * th ^ (n + 1 - k.1)) =
            ∑ j : Fin (n + 1), cv j * (sh ^ j.1 * th ^ (n - j.1)) * th := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
          have hsub : n + 1 - j.1 = (n - j.1) + 1 := by omega
          rw [hsub, pow_succ]; ring
        simp_rw [coeff, add_mul, Finset.sum_add_distrib]
        rw [hsum1, hsum2]
    -- One approximation step: given y ∈ mhat ^ n, produce homogeneous poly p of degree n with y - φ0 p ∈ mhat^(n+1)
    have hstep : ∀ n : ℕ, ∀ y ∈ mhat ^ n,
        ∃ p : MvPolynomial (Fin 2) L,
          (∀ d : Fin 2 →₀ ℕ, MvPolynomial.coeff d p ≠ 0 → d.degree = n) ∧
          y - φ0 p ∈ mhat ^ (n + 1) := by
      intro n y hy
      obtain ⟨c, hc⟩ := hmhat_pow n y hy
      let p : MvPolynomial (Fin 2) L :=
        ∑ k : Fin (n + 1),
          MvPolynomial.monomial (Finsupp.single 0 k.1 + Finsupp.single 1 (n - k.1)) (rL (c k))
      refine ⟨p, ?_, ?_⟩
      · intro d hd
        dsimp only [p] at hd
        have hsum_c : MvPolynomial.coeff d
            (∑ k : Fin (n + 1),
              MvPolynomial.monomial (Finsupp.single 0 k.1 + Finsupp.single 1 (n - k.1)) (rL (c k))) =
            ∑ k : Fin (n + 1), MvPolynomial.coeff d
              (MvPolynomial.monomial (Finsupp.single 0 k.1 + Finsupp.single 1 (n - k.1)) (rL (c k))) :=
          map_sum (MvPolynomial.lcoeff L d) _ _
        rw [hsum_c] at hd
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [MvPolynomial.coeff_monomial] at hk
        split_ifs at hk with heq
        · rw [← heq, Finsupp.degree_eq_weight_one, map_add,
              Finsupp.weight_single, Finsupp.weight_single]
          simp only [smul_eq_mul, mul_one]
          omega
        · exact absurd rfl hk
      · have hφp : φ0 p = ∑ k : Fin (n + 1), ι (rL (c k)) * (sh ^ k.1 * th ^ (n - k.1)) := by
          simp only [p, map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_add_index']
          · simp [φ0, Finsupp.prod_single_index]
          · intro _; exact pow_zero _
          · intro _ _ _; exact pow_add _ _ _
        rw [hc, hφp, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [← sub_mul]
        have hdiff_mhat : c k - ι (rL (c k)) ∈ mhat := by
          rw [← hker_rL, RingHom.mem_ker, map_sub]
          have h1 : rL (ι (rL (c k))) = rL (c k) := RingHom.congr_fun hι (rL (c k))
          rw [h1, sub_self]
        have hmon_mhat : sh ^ k.1 * th ^ (n - k.1) ∈ mhat ^ n := by
          have h1 : sh ^ k.1 ∈ mhat ^ k.1 := Ideal.pow_mem_pow hsh_m k.1
          have h2 : th ^ (n - k.1) ∈ mhat ^ (n - k.1) := Ideal.pow_mem_pow hth_m (n - k.1)
          have h3 := Ideal.mul_mem_mul h1 h2
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at h3
          exact h3
        rw [pow_succ']
        exact Ideal.mul_mem_mul hdiff_mhat hmon_mhat
    -- Recursively build sequence of homogeneous polynomials p_n
    let seq : (n : ℕ) → {y : Bhat // y ∈ mhat ^ n} :=
      Nat.rec ⟨x, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩ fun n y =>
        ⟨y.1 - φ0 (hstep n y.1 y.2).choose, (hstep n y.1 y.2).choose_spec.2⟩
    let p : ℕ → MvPolynomial (Fin 2) L := fun n => (hstep n (seq n).1 (seq n).2).choose
    have hp_hom : ∀ n d, MvPolynomial.coeff d (p n) ≠ 0 → d.degree = n :=
      fun n => (hstep n (seq n).1 (seq n).2).choose_spec.1
    have hseq_eq : ∀ n, (seq n).1 = x - ∑ k ∈ Finset.range n, φ0 (p k) := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep_eq : (seq (n + 1)).1 = (seq n).1 - φ0 (p n) := rfl
        rw [hstep_eq, ih]; ring
    let f : MvPowerSeries (Fin 2) L := fun d => MvPolynomial.coeff d (p d.degree)
    refine ⟨f, ?_⟩
    ext n
    change AdicCompletion.eval m B n (φ0 (f.truncTotal n)) = AdicCompletion.eval m B n x
    have htrunc : f.truncTotal n = ∑ k ∈ Finset.range n, p k := by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite]
      have hsum_c : MvPolynomial.coeff d (∑ k ∈ Finset.range n, p k) =
          ∑ k ∈ Finset.range n, MvPolynomial.coeff d (p k) :=
        map_sum (MvPolynomial.lcoeff L d) p (Finset.range n)
      rw [hsum_c]
      by_cases hd : d.degree < n
      · rw [if_pos hd, Finset.sum_eq_single d.degree]
        · rfl
        · intro k _ hk
          by_contra hne
          exact hk (hp_hom k d hne).symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
      · rw [if_neg hd]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        by_contra hne
        have hdk := hp_hom k d hne
        rw [Finset.mem_range] at hk
        omega
    rw [htrunc, map_sum, ← sub_eq_zero, ← map_sub, hker_eval]
    have hneg : ∑ k ∈ Finset.range n, φ0 (p k) - x = -(seq n).1 := by
      rw [hseq_eq n]; ring
    rw [hneg, Ideal.neg_mem_iff]
    exact (seq n).2
  -- Injectivity of Φ via Krull dimension + going down for flat map B → Bhat
  have hΦ_inj : Function.Injective Φ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker
    obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    -- Dimension of Bhat is ≥ 2 via going down from B
    have : Module.Flat B Bhat := AdicCompletion.flat_of_isNoetherian m
    have : Algebra.HasGoingDown B Bhat := Algebra.HasGoingDown.of_flat
    have hmax_over : mhat.LiesOver m := by
      refine ⟨?_⟩
      ext a
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      exact ⟨fun h hu => h (isUnit_of_map_unit (algebraMap B Bhat) a hu),
        fun h hu => h (hu.map (algebraMap B Bhat))⟩
    have hex_lB : ∃ lB : LTSeries (PrimeSpectrum B), lB.length = 2 := by
      by_contra hall
      push Not at hall
      have hle1 : ringKrullDim B ≤ 1 := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        apply WithBot.coe_le_coe.mpr
        refine iSup_le fun l => ?_
        have hle2 : (l.length : WithBot ℕ∞) ≤ 2 := by
          rw [← hdim, ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum B) => (l.length : ℕ∞)) l)
        have hnat2 : l.length ≤ 2 := by exact_mod_cast hle2
        have hne2 : l.length ≠ 2 := hall l
        exact_mod_cast (show l.length ≤ 1 by omega)
      rw [hdim] at hle1
      have : (2 : ℕ) ≤ 1 := by exact_mod_cast hle1
      omega
    obtain ⟨lB, hlB_len2⟩ := hex_lB
    have hlB_last : lB.last.asIdeal = m := by
      by_contra hne
      have hlt : lB.last < ⟨m, inferInstance⟩ :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal lB.last.isPrime.ne_top)
          (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
      let lB' := lB.snoc ⟨m, inferInstance⟩ hlt
      have hle : (lB'.length : WithBot ℕ∞) ≤ 2 := by
        rw [← hdim, ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum B) => (l.length : ℕ∞)) lB')
      have hlen' : lB'.length = 3 := by simp [lB', hlB_len2]
      rw [hlen'] at hle
      have : (3 : ℕ) ≤ 2 := by exact_mod_cast hle
      omega
    have _ : mhat.LiesOver lB.last.asIdeal := by rw [hlB_last]; exact hmax_over
    obtain ⟨lBh, hlBh_len, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown lB mhat
    have hdim_Bh_ge : (2 : WithBot ℕ∞) ≤ ringKrullDim Bhat := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      calc (2 : ℕ∞) = (lBh.length : ℕ∞) := by rw [hlBh_len, hlB_len2]; rfl
        _ ≤ ⨆ l : LTSeries (PrimeSpectrum Bhat), (l.length : ℕ∞) :=
          le_iSup (fun l : LTSeries (PrimeSpectrum Bhat) => (l.length : ℕ∞)) lBh
    -- Meanwhile Φ factors through (MvPowerSeries (Fin 2) L) ⧸ span {g}, whose dim is ≤ 1
    let P_L := MvPowerSeries (Fin 2) L
    let Q := P_L ⧸ Ideal.span {g}
    let Φbar : Q →+* Bhat :=
      Ideal.Quotient.lift (Ideal.span {g}) Φ (fun x hx => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        rw [map_mul, RingHom.mem_ker.mp hg_ker, mul_zero])
    have hΦbar_surj : Function.Surjective Φbar := by
      intro y
      obtain ⟨f, rfl⟩ := hΦ_surj y
      exact ⟨Ideal.Quotient.mk _ f, rfl⟩
    have hdim_le_Q : ringKrullDim Bhat ≤ ringKrullDim Q := by
      rw [ringKrullDim, ringKrullDim]
      exact Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap Φbar) (fun p q hpq =>
          lt_of_le_of_ne (Ideal.comap_mono hpq.le) (fun h =>
            hpq.ne (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ hΦbar_surj
              (congrArg PrimeSpectrum.asIdeal h)))))
    have hdim_Q_le : ringKrullDim Q ≤ 1 := by
      have : Nontrivial Q := Φbar.domain_nontrivial
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun l => ?_
      let mkQ := Ideal.Quotient.mk (Ideal.span {g})
      let l1 : LTSeries (PrimeSpectrum P_L) :=
        l.map (PrimeSpectrum.comap mkQ) (fun p q hpq =>
          lt_of_le_of_ne (Ideal.comap_mono hpq.le) (fun h =>
            hpq.ne (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _
              Ideal.Quotient.mk_surjective (congrArg PrimeSpectrum.asIdeal h)))))
      have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P_L) < l1.head := by
        rw [lt_iff_le_and_ne]
        refine ⟨bot_le, ?_⟩
        intro heq
        have hg_mem : g ∈ l1.head.asIdeal := by
          change mkQ g ∈ l.head.asIdeal
          have : mkQ g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
          rw [this]; exact l.head.asIdeal.zero_mem
        rw [← heq] at hg_mem
        exact hg_ne hg_mem
      let l2 : LTSeries (PrimeSpectrum P_L) := l1.cons ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
      have hle2 : (l2.length : WithBot ℕ∞) ≤ 2 := by
        have h1 : (l2.length : WithBot ℕ∞) ≤ ringKrullDim P_L := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum P_L) => (l.length : ℕ∞)) l2)
        exact h1.trans (ringKrullDim_mvPowerSeriesFin2_le_two L)
      have hlen2 : l2.length = l.length + 1 := by
        simp [l2, l1]
        rfl
      rw [hlen2] at hle2
      have hnat : l.length + 1 ≤ 2 := by exact_mod_cast hle2
      exact_mod_cast (show l.length ≤ 1 by omega)
    have h2le1 : (2 : WithBot ℕ∞) ≤ 1 := hdim_Bh_ge.trans (hdim_le_Q.trans hdim_Q_le)
    have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2le1
    omega
  exact ⟨RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

/-! ### Section 2D: Local dichotomy for regular local rings of dim ≤ 2 -/

lemma mvPowerSeries_dvd_descend_field {L Ω : Type*} [Field L] [Field Ω] (φ : L →+* Ω)
    {x y : MvPowerSeries (Fin 2) L}
    (hdvd : MvPowerSeries.map φ x ∣ MvPowerSeries.map φ y) : x ∣ y := by
  let : Algebra L Ω := φ.toAlgebra
  -- Linear projection π : Ω →ₗ[L] L with π 1 = 1
  let e1 : L →ₗ[L] Ω := Algebra.linearMap L Ω
  have he1_inj : Function.Injective e1 := RingHom.injective φ
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective e1 (LinearMap.ker_eq_bot.mpr he1_inj)
  have hπ_alg : ∀ c : L, π (φ c) = c := fun c => LinearMap.congr_fun hπ c
  obtain ⟨q, hq⟩ := hdvd
  let qL : MvPowerSeries (Fin 2) L := fun d => π (MvPowerSeries.coeff d q)
  refine ⟨qL, ?_⟩
  ext d
  have h1 := congrArg (MvPowerSeries.coeff d) hq
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_mul] at h1
  have h2 : MvPowerSeries.coeff d y = π (φ (MvPowerSeries.coeff d y)) := (hπ_alg _).symm
  rw [h2, h1, map_sum, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ab _
  rw [MvPowerSeries.coeff_map]
  have hsmul : φ (MvPowerSeries.coeff ab.1 x) * MvPowerSeries.coeff ab.2 q =
      (MvPowerSeries.coeff ab.1 x) • MvPowerSeries.coeff ab.2 q := rfl
  rw [hsmul, map_smul, smul_eq_mul]
  rfl

theorem regularLocalRing_isIntegrallyClosed_and_dvd
    (B : Type*) [CommRing B] [IsRegularLocalRing B] [Algebra (ZMod 3) B]
    (hdim : ringKrullDim B ≤ 2)
    (hfin : ringKrullDim B = 2 → Finite (ResidueField B))
    (x y z : B) (hx : x ≠ 0) (heq : z ^ 2 + x ^ 4 + y ^ 4 = 0) :
    IsIntegrallyClosed B ∧ (x ∣ y ∨ y ∣ x) := by
  have : IsDomain B := regularLocalRing_isDomain B
  have hspan_le : (maximalIdeal B).spanFinrank ≤ 2 := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)
    rw [← this] at hdim
    exact_mod_cast hdim
  by_cases hdim2 : (maximalIdeal B).spanFinrank = 2
  · have hkrull2 : ringKrullDim B = 2 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hdim2]; rfl
    have : Finite (ResidueField B) := hfin hkrull2
    let Bhat := AdicCompletion (maximalIdeal B) B
    let L := ResidueField B
    obtain ⟨e⟩ := adicCompletion_ringEquiv_mvPowerSeries_fin2 B hkrull2
    have : Nontrivial Bhat := e.symm.toRingHom.domain_nontrivial
    have : NoZeroDivisors Bhat := ⟨fun {a b} hab => by
      have h0 : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · left; exact e.symm.injective (ha.trans (map_zero _).symm)
      · right; exact e.symm.injective (hb.trans (map_zero _).symm)⟩
    have : IsDomain Bhat := NoZeroDivisors.to_isDomain Bhat
    have : UniqueFactorizationMonoid (MvPowerSeries (Fin 2) L) := mvPowerSeriesFin2_ufm L
    have : UniqueFactorizationMonoid Bhat := uniqueFactorizationMonoid_of_ringEquiv e
    have : IsIntegrallyClosed Bhat := UniqueFactorizationMonoid.instIsIntegrallyClosed
    have : Module.Flat B Bhat := AdicCompletion.flat_of_isNoetherian (maximalIdeal B)
    have : Module.FaithfullyFlat B Bhat := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hinj : Function.Injective (algebraMap B Bhat) := FaithfulSMul.algebraMap_injective B Bhat
    have hdvd_descend : ∀ a b : B, algebraMap B Bhat a ∣ algebraMap B Bhat b → a ∣ b := by
      intro a b hab
      have hmem : algebraMap B Bhat b ∈ (Ideal.span {a}).map (algebraMap B Bhat) := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
        exact hab
      have hcomap : b ∈ ((Ideal.span {a}).map (algebraMap B Bhat)).comap (algebraMap B Bhat) := hmem
      rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hcomap
      exact Ideal.mem_span_singleton.mp hcomap
    constructor
    · -- IsIntegrallyClosed B by faithful flatness into UFD Bhat
      rw [isIntegrallyClosed_iff (FractionRing B)]
      intro w hw
      obtain ⟨⟨r, ⟨s, hs⟩⟩, hw_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) w
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
      have hmul : algebraMap B (FractionRing B) r = w * algebraMap B (FractionRing B) s := by
        rw [← hw_eq]; exact (IsLocalization.mk'_spec (FractionRing B) r ⟨s, hs⟩).symm
      obtain ⟨p, hp_mon, hp_eval⟩ := hw
      -- Lift w to FractionRing Bhat via r_hat / s_hat
      let Khat := FractionRing Bhat
      have hs_hat0 : algebraMap B Bhat s ≠ 0 := fun h => hs0 (hinj (h.trans (map_zero _).symm))
      let w_hat : Khat :=
        algebraMap Bhat Khat (algebraMap B Bhat r) / algebraMap Bhat Khat (algebraMap B Bhat s)
      have hw_hat_int : IsIntegral Bhat w_hat := by
        refine ⟨p.map (algebraMap B Bhat), hp_mon.map _, ?_⟩
        -- Clear denominators by multiplying by s ^ p.natDegree in B!
        have hclear : algebraMap B (FractionRing B)
            (∑ i ∈ Finset.range (p.natDegree + 1),
              p.coeff i * r ^ i * s ^ (p.natDegree - i)) = 0 := by
          have hsK : algebraMap B (FractionRing B) s ≠ 0 :=
            IsFractionRing.to_map_eq_zero_iff.not.mpr hs0
          have hsum : Polynomial.aeval w p * (algebraMap B (FractionRing B) s) ^ p.natDegree = 0 := by
            rw [Polynomial.aeval_def, hp_eval, zero_mul]
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul] at hsum
          rw [map_sum, ← hsum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          simp only [Algebra.smul_def, map_mul, map_pow]
          have h1 : (algebraMap B (FractionRing B) r) ^ i =
              w ^ i * (algebraMap B (FractionRing B) s) ^ i := by
            rw [hmul, mul_pow]
          rw [h1]
          have hpow : (algebraMap B (FractionRing B) s) ^ i *
              (algebraMap B (FractionRing B) s) ^ (p.natDegree - i) =
              (algebraMap B (FractionRing B) s) ^ p.natDegree := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
          calc algebraMap B (FractionRing B) (p.coeff i) *
                (w ^ i * algebraMap B (FractionRing B) s ^ i) *
                algebraMap B (FractionRing B) s ^ (p.natDegree - i)
              = algebraMap B (FractionRing B) (p.coeff i) * w ^ i *
                (algebraMap B (FractionRing B) s ^ i *
                  algebraMap B (FractionRing B) s ^ (p.natDegree - i)) := by ring
            _ = algebraMap B (FractionRing B) (p.coeff i) * w ^ i *
                algebraMap B (FractionRing B) s ^ p.natDegree := by rw [hpow]
        have hB0 : ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * r ^ i * s ^ (p.natDegree - i) = 0 :=
          IsFractionRing.injective B (FractionRing B) (hclear.trans (map_zero _).symm)
        have hKhat_s : algebraMap Bhat Khat (algebraMap B Bhat s) ≠ 0 :=
          IsFractionRing.to_map_eq_zero_iff.not.mpr hs_hat0
        have hmul_hat : algebraMap Bhat Khat (algebraMap B Bhat r) =
            w_hat * algebraMap Bhat Khat (algebraMap B Bhat s) := by
          dsimp [w_hat]; rw [div_mul_cancel₀ _ hKhat_s]
        have hdeg_map : (p.map (algebraMap B Bhat)).natDegree = p.natDegree :=
          Polynomial.natDegree_map_eq_of_injective hinj _
        apply mul_right_cancel₀ (pow_ne_zero p.natDegree hKhat_s)
        rw [zero_mul, Polynomial.eval₂_eq_sum_range, hdeg_map, Finset.sum_mul]
        have hmap0 := congrArg ((algebraMap Bhat Khat).comp (algebraMap B Bhat)) hB0
        rw [map_zero, map_sum] at hmap0
        rw [← hmap0]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_map]
        simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_pow]
        have h1 : (algebraMap Bhat Khat (algebraMap B Bhat r)) ^ i =
            w_hat ^ i * (algebraMap Bhat Khat (algebraMap B Bhat s)) ^ i := by
          rw [hmul_hat, mul_pow]
        rw [h1]
        have hpow : (algebraMap Bhat Khat (algebraMap B Bhat s)) ^ i *
            (algebraMap Bhat Khat (algebraMap B Bhat s)) ^ (p.natDegree - i) =
            (algebraMap Bhat Khat (algebraMap B Bhat s)) ^ p.natDegree := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
        calc algebraMap Bhat Khat (algebraMap B Bhat (p.coeff i)) * w_hat ^ i *
              algebraMap Bhat Khat (algebraMap B Bhat s) ^ p.natDegree
            = algebraMap Bhat Khat (algebraMap B Bhat (p.coeff i)) * w_hat ^ i *
              (algebraMap Bhat Khat (algebraMap B Bhat s) ^ i *
                algebraMap Bhat Khat (algebraMap B Bhat s) ^ (p.natDegree - i)) := by rw [hpow]
          _ = algebraMap Bhat Khat (algebraMap B Bhat (p.coeff i)) *
              (w_hat ^ i * algebraMap Bhat Khat (algebraMap B Bhat s) ^ i) *
              algebraMap Bhat Khat (algebraMap B Bhat s) ^ (p.natDegree - i) := by ring
      obtain ⟨q_hat, hq_hat⟩ := (isIntegrallyClosed_iff Khat).mp inferInstance hw_hat_int
      have hdiv_hat : algebraMap B Bhat s ∣ algebraMap B Bhat r := by
        refine ⟨q_hat, ?_⟩
        apply IsFractionRing.injective Bhat Khat
        rw [map_mul, hq_hat]
        dsimp [w_hat]
        have hKhat_s : algebraMap Bhat Khat (algebraMap B Bhat s) ≠ 0 :=
          IsFractionRing.to_map_eq_zero_iff.not.mpr hs_hat0
        rw [mul_div_cancel₀ _ hKhat_s]
      obtain ⟨q, hq⟩ := hdvd_descend s r hdiv_hat
      refine ⟨q, ?_⟩
      have hsK : algebraMap B (FractionRing B) s ≠ 0 :=
        IsFractionRing.to_map_eq_zero_iff.not.mpr hs0
      apply mul_right_cancel₀ hsK
      rw [← hmul, hq, map_mul, mul_comm]
    · -- x ∣ y ∨ y ∣ x by embedding L → Ω3, Fermat descent in PΩ, projection Ω3 → L, faithful flatness
      let : Algebra (ZMod 3) L := ((residue B).comp (algebraMap (ZMod 3) B)).toAlgebra
      have : Algebra.IsAlgebraic (ZMod 3) L := Algebra.IsIntegral.isAlgebraic
      let φ : L →+* Ω3 := (IsAlgClosed.lift (R := ZMod 3) (S := L) (M := Ω3)).toRingHom
      let ψ : B →+* MvPowerSeries (Fin 2) L := e.symm.toRingHom.comp (algebraMap B Bhat)
      let ψΩ : B →+* PΩ := (MvPowerSeries.map φ).comp ψ
      have hψ_inj : Function.Injective ψ := e.symm.injective.comp hinj
      have hmap_inj : Function.Injective (MvPowerSeries.map (σ := Fin 2) φ) := fun f g h => by
        ext d
        exact φ.injective (by simpa [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff d) h)
      have hψΩ_inj : Function.Injective ψΩ := hmap_inj.comp hψ_inj
      have hxΩ : ψΩ x ≠ 0 := fun h => hx (hψΩ_inj (h.trans (map_zero _).symm))
      have heqΩ : (ψΩ z) ^ 2 + (ψΩ x) ^ 4 + (ψΩ y) ^ 4 = 0 := by
        simpa [map_add, map_pow, map_zero] using congrArg ψΩ heq
      rcases mvPowerSeries_dvd_or_dvd_Ω3 (ψΩ x) (ψΩ y) (ψΩ z) hxΩ heqΩ with hxy | hyx
      · left
        have hL : ψ x ∣ ψ y := mvPowerSeries_dvd_descend_field φ hxy
        have hBh : algebraMap B Bhat x ∣ algebraMap B Bhat y := by
          obtain ⟨q, hq⟩ := hL
          exact ⟨e q, by
            have := congrArg e hq
            simpa [ψ, map_mul] using this⟩
        exact hdvd_descend x y hBh
      · right
        have hL : ψ y ∣ ψ x := mvPowerSeries_dvd_descend_field φ hyx
        have hBh : algebraMap B Bhat y ∣ algebraMap B Bhat x := by
          obtain ⟨q, hq⟩ := hL
          exact ⟨e q, by
            have := congrArg e hq
            simpa [ψ, map_mul] using this⟩
        exact hdvd_descend y x hBh
  · -- Dimension ≤ 1: B is a PID and ValuationRing!
    have hfin1 : Module.finrank (ResidueField B) (CotangentSpace B) ≤ 1 := by
      rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      omega
    have hPID : IsPrincipalIdealRing B :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 5 0).mp hfin1
    have hVR : ValuationRing B :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 5 1).mp hfin1
    exact ⟨inferInstance, ValuationRing.dvd_total x y⟩


end Part2A

section MainProof

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits OMA.S_mo_339825

section CohomologyBridges

lemma subsingleton_H1_of_isLocalRing (R : Type) [CommRing R] [IsLocalRing R] :
    Subsingleton (H1StructureSheaf (Spec (CommRingCat.of R))) := by
  let X := Spec (CommRingCat.of R)
  have : IsGrothendieckAbelian.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  let J := Opens.grothendieckTopology X
  let F := structureSheafAb X
  let I := Injective.under F
  let ι : F ⟶ I := Injective.ι F
  let S : ShortComplex (CategoryTheory.Sheaf J AddCommGrpCat.{0}) :=
    ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  let m : X := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hm_top : ∀ U : Opens X, m ∈ U → U = ⊤ := by
    intro U hmU
    apply Opens.ext
    ext p
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hspec : p ⤳ m := (PrimeSpectrum.le_iff_specializes p m).mp
      (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
    exact hspec.mem_open U.isOpen hmU
  have hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) := by
    intro y
    have hEpi : Epi S.g := hS.epi_g
    have hLS : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
      (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{0}) S.g).mpr hEpi
    have hLS' : CategoryTheory.Presheaf.IsLocallySurjective J S.g.hom :=
      (CategoryTheory.Sheaf.isLocallySurjective_sheafToPresheaf_map_iff S.g).mp hLS
    obtain ⟨U, f, ⟨x, hx⟩, hmU⟩ := hLS'.imageSieve_mem y m (by trivial)
    obtain rfl : U = ⊤ := hm_top U hmU
    have hf : f = 𝟙 ⊤ := Subsingleton.elim _ _
    subst hf
    refine ⟨x, ?_⟩
    rw [op_id, S.X₃.obj.map_id, ConcreteCategory.id_apply] at hx
    exact hx
  have hT : IsTerminal (⊤ : Opens X) := IsTerminal.ofUniqueHom (fun U => homOfLE le_top)
    (fun _ _ => Subsingleton.elim _ _)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx0 : Abelian.Ext.postcomp (Abelian.Ext.mk₀ S.f) _ (add_zero 1) x = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁
    ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))) hS x hx0 (zero_add 1)
  obtain ⟨z0, hz0⟩ := hsurj (CategoryTheory.Sheaf.H.equiv₀ S.X₃ hT y)
  let z : CategoryTheory.Sheaf.H S.X₂ 0 := (CategoryTheory.Sheaf.H.equiv₀ S.X₂ hT).symm z0
  have hgz : CategoryTheory.Sheaf.H.map S.g 0 z = y := by
    apply (CategoryTheory.Sheaf.H.equiv₀ S.X₃ hT).injective
    rw [← CategoryTheory.Sheaf.H.equiv₀_naturality (f := S.g) hT z]
    simp [z, hz0]
  rw [← hy, ← hgz, CategoryTheory.Sheaf.H.map_apply]
  change (z.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
  rw [Abelian.Ext.comp_assoc z (Abelian.Ext.mk₀ S.g) hS.extClass (add_zero 0) (zero_add 1)
    (zero_add 1), hS.comp_extClass, Abelian.Ext.comp_zero]

section MVBridge

noncomputable def freeYonedaTopIsoConst (X : Scheme.{0}) :
    let J := Opens.grothendieckTopology X
    ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J AddCommGrpCat.{0}).obj (⊤ : Opens X)) ≅
    (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) := by
  let J := Opens.grothendieckTopology X
  have isoPre :
      ((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free).obj
        (yoneda.obj (⊤ : Opens X)) ≅
      (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) := by
    refine NatIso.ofComponents (fun U => ?_) (fun {U V} f => ?_)
    · refine AddEquiv.toAddCommGrpIso
        { toFun := FreeAbelianGroup.lift (fun _ => ULift.up (1 : ℤ))
          invFun := fun n => n.down • FreeAbelianGroup.of (homOfLE le_top : U.unop ⟶ ⊤)
          left_inv := fun x => by
            induction x using FreeAbelianGroup.induction_on with
            | zero => simp
            | of g =>
              have hg : g = (homOfLE le_top : U.unop ⟶ ⊤) := Subsingleton.elim (α := U.unop ⟶ ⊤) _ _
              rw [hg]
              simp
            | neg g ih =>
              simp only [map_neg, ULift.neg_down, neg_smul]
              exact congrArg Neg.neg ih
            | add x y ihx ihy =>
              simp only [map_add, ULift.add_down, add_zsmul]
              exact congrArg₂ (· + ·) ihx ihy
          right_inv := fun ⟨n⟩ => by
            simp only [map_zsmul, FreeAbelianGroup.lift_apply_of]
            change ULift.up (n • (1 : ℤ)) = ULift.up n
            simp
          map_add' := fun x y => map_add _ x y }
    · apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift.symm.injective
      ext g
      change FreeAbelianGroup.lift (fun _ => ULift.up (1 : ℤ))
          (FreeAbelianGroup.map (fun h => f.unop ≫ h) (FreeAbelianGroup.of g)) =
        FreeAbelianGroup.lift (fun _ => ULift.up (1 : ℤ)) (FreeAbelianGroup.of g)
      simp
  exact (presheafToSheaf J AddCommGrpCat.{0}).mapIso isoPre

lemma mayerVietoris_surj_of_subsingleton_H1
    (X : Scheme.{0}) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (hH1 : Subsingleton (H1StructureSheaf X)) (s : Γ(X, U ⊓ V)) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)),
      X.presheaf.map (homOfLE inf_le_left).op a - X.presheaf.map (homOfLE inf_le_right).op b = s := by
  have : IsGrothendieckAbelian.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  let F := structureSheafAb X
  let S := Opens.mayerVietorisSquare U V
  have hEx := S.sequence_exact F 0 1 (zero_add 1)
  have hH'1 : Subsingleton (F.H' 1 S.X₄) := by
    have hX4 : S.X₄ = ⊤ := hUV
    have iso1 : F.H' 1 S.X₄ ≅ F.H' 1 ⊤ := (F.cohomologyPresheaf 1).mapIso (eqToIso hX4.symm).op
    have iso2 : F.H' 1 ⊤ ≅ AddCommGrpCat.of (H1StructureSheaf X) :=
      ((Abelian.extFunctor 1).mapIso (freeYonedaTopIsoConst X).op |>.app F).symm
    exact (iso1.trans iso2).addCommGroupIsoToAddEquiv.subsingleton
  let e (W : Opens X) : F.H' 0 W ≃+ F.obj.obj (op W) := by
    refine AddEquiv.trans Abelian.Ext.addEquiv₀ ?_
    refine AddEquiv.trans ((sheafificationAdjunction _ AddCommGrpCat.{0}).homAddEquiv _ F) ?_
    exact
      { toFun := fun φ => (φ.app (op W)) (FreeAbelianGroup.of (𝟙 W))
        invFun := fun t =>
          { app := fun Z => AddCommGrpCat.ofHom
              (FreeAbelianGroup.lift fun (f : Z.unop ⟶ W) => (F.obj.map f.op) t)
            naturality := fun {Z₁ Z₂} g => by
              apply AddCommGrpCat.hom_ext
              apply FreeAbelianGroup.lift.symm.injective
              ext h
              change FreeAbelianGroup.lift (fun (f : Z₂.unop ⟶ W) => (F.obj.map f.op) t)
                  (FreeAbelianGroup.map (fun k => g.unop ≫ k) (FreeAbelianGroup.of h)) =
                (F.obj.map g) (FreeAbelianGroup.lift (fun (f : Z₁.unop ⟶ W) => (F.obj.map f.op) t)
                  (FreeAbelianGroup.of h))
              simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
                op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
              rfl }
        left_inv := fun φ => by
          apply NatTrans.ext
          funext Z
          apply AddCommGrpCat.hom_ext
          apply FreeAbelianGroup.lift.symm.injective
          ext f
          dsimp only
          change (FreeAbelianGroup.lift fun g : Z.unop ⟶ W =>
              (F.obj.map g.op) ((φ.app (op W)) (FreeAbelianGroup.of (𝟙 W))))
              (FreeAbelianGroup.of f) =
            (φ.app Z) (FreeAbelianGroup.of f)
          rw [FreeAbelianGroup.lift_apply_of]
          have hnat := ConcreteCategory.congr_hom
            (φ.naturality (X := op W) (Y := Z) f.op) (FreeAbelianGroup.of (𝟙 W))
          have hmap : (((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
              AddCommGrpCat.free).obj (yoneda.obj W)).map f.op (FreeAbelianGroup.of (𝟙 W)) =
              FreeAbelianGroup.of f := by
            change FreeAbelianGroup.map (fun h => f ≫ h) (FreeAbelianGroup.of (𝟙 W)) = _
            simp
          change (φ.app Z) ((((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
              AddCommGrpCat.free).obj (yoneda.obj W)).map f.op (FreeAbelianGroup.of (𝟙 W))) =
            (F.obj.map f.op) ((φ.app (op W)) (FreeAbelianGroup.of (𝟙 W))) at hnat
          rw [hmap] at hnat
          exact hnat.symm
        right_inv := fun t => by
          change (FreeAbelianGroup.lift fun f : W ⟶ W => (F.obj.map f.op) t)
              (FreeAbelianGroup.of (𝟙 W)) = t
          simp only [FreeAbelianGroup.lift_apply_of, op_id]
          rw [F.obj.map_id, ConcreteCategory.id_apply]
        map_add' := fun φ ψ => rfl }
  have he_nat : ∀ {W₁ W₂ : Opens X} (i : W₁ ⟶ W₂) (x : F.H' 0 W₂),
      e W₁ ((F.cohomologyPresheaf 0).map i.op x) = F.obj.map i.op (e W₂ x) := by
    intro W₁ W₂ i x
    let G := yoneda ⋙ (Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free ⋙ presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}
    have h1 : Abelian.Ext.addEquiv₀ ((F.cohomologyPresheaf 0).map i.op x) =
        G.map i ≫ Abelian.Ext.addEquiv₀ x := by
      apply (Abelian.Ext.mk₀_bijective (G.obj W₁) F).injective
      have hl : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ (X := G.obj W₁) (Y := F)
          ((F.cohomologyPresheaf 0).map i.op x)) = (F.cohomologyPresheaf 0).map i.op x :=
        Abelian.Ext.mk₀_homEquiv₀_apply _
      have hr : Abelian.Ext.mk₀ (G.map i ≫ Abelian.Ext.addEquiv₀ (X := G.obj W₂) (Y := F) x) =
          (Abelian.Ext.mk₀ (G.map i)).comp
            (Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ (X := G.obj W₂) (Y := F) x)) (zero_add 0) :=
        (Abelian.Ext.mk₀_comp_mk₀ _ _).symm
      have hx : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ (X := G.obj W₂) (Y := F) x) = x :=
        Abelian.Ext.mk₀_homEquiv₀_apply x
      rw [hl, hr, hx]
      rfl
    let ψ : G.obj W₂ ⟶ F := Abelian.Ext.addEquiv₀ (X := G.obj W₂) (Y := F) x
    let φ : ((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free).obj (yoneda.obj W₂) ⟶
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F :=
      ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv _ F) ψ
    have h2 : ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv _ F)
        (G.map i ≫ ψ) =
        (((yoneda ⋙ (Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
          AddCommGrpCat.free).map i)) ≫ φ :=
      (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv_naturality_left _ _
    have hstep1 : e W₁ ((F.cohomologyPresheaf 0).map i.op x) =
        ((((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv _ F)
          (G.map i ≫ ψ)).app (op W₁)) (FreeAbelianGroup.of (𝟙 W₁)) := by
      dsimp only [e, AddEquiv.trans_apply]
      change (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv _ F)
        (Abelian.Ext.addEquiv₀ (X := G.obj W₁) (Y := F) ((F.cohomologyPresheaf 0).map i.op x))).app (op W₁)
        (FreeAbelianGroup.of (𝟙 W₁)) = _
      rw [h1]
    rw [hstep1, h2]
    change (φ.app (op W₁)) (FreeAbelianGroup.map (fun h => h ≫ i) (FreeAbelianGroup.of (𝟙 W₁))) =
      (F.obj.map i.op) ((φ.app (op W₂)) (FreeAbelianGroup.of (𝟙 W₂)))
    have hnat := ConcreteCategory.congr_hom (φ.naturality i.op) (FreeAbelianGroup.of (𝟙 W₂))
    have hmap : (((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free).obj (yoneda.obj W₂)).map i.op (FreeAbelianGroup.of (𝟙 W₂)) =
        FreeAbelianGroup.of i := by
      change FreeAbelianGroup.map (fun h => i ≫ h) (FreeAbelianGroup.of (𝟙 W₂)) = _
      simp
    change (φ.app (op W₁)) ((((Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free).obj (yoneda.obj W₂)).map i.op (FreeAbelianGroup.of (𝟙 W₂))) =
      (F.obj.map i.op) ((φ.app (op W₂)) (FreeAbelianGroup.of (𝟙 W₂))) at hnat
    rw [hmap] at hnat
    simp only [FreeAbelianGroup.map_of_apply, Category.id_comp]
    exact hnat
  have hsc := hEx.exact 1 (by omega)
  let s' : F.obj.obj (op S.X₁) := s
  have hδ0 : ((S.sequence F 0 1 (zero_add 1)).sc hEx.toIsComplex 1 (by omega)).g
      ((e S.X₁).symm s') = 0 := by
    exact hH'1.elim _ _
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hsc ((e S.X₁).symm s') hδ0
  have hy_fb : S.fromBiprod F 0 y = (e S.X₁).symm s' := hy
  obtain ⟨⟨y₁, y₂⟩, hy_eq⟩ :=
    (AddCommGrpCat.biprodIsoProd (F.H' 0 S.X₂) (F.H' 0 S.X₃)).addCommGroupIsoToAddEquiv.symm.surjective y
  rw [← hy_eq] at hy_fb
  change S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd (F.H' 0 S.X₂) (F.H' 0 S.X₃)).inv (y₁, y₂)) = _ at hy_fb
  rw [S.fromBiprod_biprodIsoProd_inv_apply] at hy_fb
  have happly := congrArg (e S.X₁) hy_fb
  rw [map_sub, AddEquiv.apply_symm_apply, he_nat, he_nat] at happly
  exact ⟨e S.X₂ y₁, e S.X₃ y₂, happly⟩

end MVBridge


end CohomologyBridges

section Part1

/-! ### Generic Krull dimension helper for injective integral extensions -/

lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  by_cases hS : Nontrivial S
  · have : Nontrivial R := (algebraMap R S).domain_nontrivial
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    refine iSup_le fun L => ?_
    let f : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S)
    have hf : StrictMono f := fun p q hpq =>
      Ideal.IsIntegral.comap_lt_comap (R := R) (A := S) hpq
    exact le_iSup_of_le (L.map f hf) le_rfl
  · rw [not_nontrivial_iff_subsingleton] at hS
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

lemma ringKrullDim_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm ringKrullDim_le_of_isIntegral ?_
  by_cases hR : Nontrivial R
  · have : Nontrivial S := Function.Injective.nontrivial hinj
    have : Algebra.HasGoingUp R S := Algebra.HasGoingUp.of_isIntegral
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    refine iSup_le fun l => ?_
    obtain ⟨P, -, hP_prime, hP_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S)
        (by rw [Ideal.comap_bot_of_injective (algebraMap R S) hinj]; exact bot_le)
    have : P.IsPrime := hP_prime
    have : P.LiesOver l.head.asIdeal := ⟨hP_over.symm⟩
    obtain ⟨L, hLlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [hLlen])
  · rw [not_nontrivial_iff_subsingleton] at hR
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-! ### Base regular 2D local ring `A = (ZMod 3)[x, y]_{(x, y)}` -/

abbrev k3 := ZMod 3
abbrev A0 := MvPolynomial (Fin 2) k3

noncomputable def eval0 : A0 →+* k3 := MvPolynomial.eval (fun _ => (0 : k3))

lemma eval0_surjective : Function.Surjective eval0 := fun c =>
  ⟨MvPolynomial.C c, by simp [eval0]⟩

noncomputable def m0 : Ideal A0 := RingHom.ker eval0

instance m0_isMaximal : m0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective eval0 eval0_surjective

instance m0_isPrime : m0.IsPrime := m0_isMaximal.isPrime

abbrev A := Localization.AtPrime m0

instance : IsDomain A :=
  IsLocalization.isDomain_localization (le_nonZeroDivisors_of_noZeroDivisors (fun h => h m0.zero_mem))

noncomputable def x0 : A0 := MvPolynomial.X 0
noncomputable def y0 : A0 := MvPolynomial.X 1
noncomputable def d0 : A0 := -(x0 ^ 4 + y0 ^ 4)

noncomputable def xA : A := algebraMap A0 A x0
noncomputable def yA : A := algebraMap A0 A y0
noncomputable def dA : A := algebraMap A0 A d0

lemma eval0_x0 : eval0 x0 = 0 := by simp [eval0, x0]
lemma eval0_y0 : eval0 y0 = 0 := by simp [eval0, y0]
lemma eval0_d0 : eval0 d0 = 0 := by simp [d0, eval0_x0, eval0_y0]

lemma ringKrullDim_A0 : ringKrullDim A0 = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField k3)]
  simp

lemma ringKrullDim_A : ringKrullDim A = 2 := by
  have hle : ringKrullDim A ≤ 2 := by
    rw [← ringKrullDim_A0, ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length,
      Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    refine iSup_le fun L => ?_
    let e := IsLocalization.orderIsoOfPrime m0.primeCompl A
    let f : PrimeSpectrum A → PrimeSpectrum A0 := fun p =>
      ⟨(e ⟨p.asIdeal, p.isPrime⟩).1, (e ⟨p.asIdeal, p.isPrime⟩).2.1⟩
    have hf : StrictMono f := fun p q hpq => e.strictMono hpq
    exact le_iSup_of_le (L.map f hf) le_rfl
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
    let evX : A0 →+* Polynomial k3 :=
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial k3) else Polynomial.X)).toRingHom
    let p1 : Ideal A0 := RingHom.ker evX
    have hp1_prime : p1.IsPrime := RingHom.ker_isPrime evX
    have hp1_ne_bot : p1 ≠ ⊥ := by
      intro h
      have hx : x0 ∈ p1 := by simp [p1, evX, x0]
      rw [h, Ideal.mem_bot] at hx
      exact MvPolynomial.X_ne_zero 0 hx
    have hp1_le_m0 : p1 ≤ m0 := by
      intro f hf
      change eval0 f = 0
      have hcomp : eval0 = (Polynomial.evalRingHom (0 : k3)).comp evX := by
        ext i
        · simp [eval0, evX]
        · fin_cases i <;> simp [eval0, evX]
      rw [hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    have hp1_lt_m0 : p1 < m0 := lt_of_le_of_ne hp1_le_m0 fun h => by
      have hy : y0 ∈ m0 := eval0_y0
      rw [← h] at hy
      have hy' : evX y0 = 0 := hy
      simp [evX, y0] at hy'
    let e := IsLocalization.orderIsoOfPrime m0.primeCompl A
    have hdisj0 : Disjoint (m0.primeCompl : Set A0) (⊥ : Ideal A0) :=
      Set.disjoint_left.mpr fun a ha h0 => by
        change a ∈ (⊥ : Ideal A0) at h0
        rw [Ideal.mem_bot] at h0; subst h0; exact ha (m0.zero_mem)
    have hdisj1 : Disjoint (m0.primeCompl : Set A0) p1 :=
      Set.disjoint_left.mpr fun a ha h1 => ha (hp1_le_m0 h1)
    have hdisj2 : Disjoint (m0.primeCompl : Set A0) m0 :=
      Set.disjoint_left.mpr fun a ha h2 => ha h2
    let q0 : PrimeSpectrum A := ⟨(e.symm ⟨⊥, inferInstance, hdisj0⟩).1,
      (e.symm ⟨⊥, inferInstance, hdisj0⟩).2⟩
    let q1 : PrimeSpectrum A := ⟨(e.symm ⟨p1, hp1_prime, hdisj1⟩).1,
      (e.symm ⟨p1, hp1_prime, hdisj1⟩).2⟩
    let q2 : PrimeSpectrum A := ⟨(e.symm ⟨m0, m0_isPrime, hdisj2⟩).1,
      (e.symm ⟨m0, m0_isPrime, hdisj2⟩).2⟩
    have hq01 : q0 < q1 := by
      have hlt : (⟨⊥, inferInstance, hdisj0⟩ : {p : Ideal A0 // p.IsPrime ∧ Disjoint (m0.primeCompl : Set A0) p}) <
          ⟨p1, hp1_prime, hdisj1⟩ :=
        lt_of_le_of_ne (Subtype.mk_le_mk.mpr bot_le)
          (by intro h; exact hp1_ne_bot (congrArg Subtype.val h).symm)
      exact e.symm.strictMono hlt
    have hq12 : q1 < q2 := by
      have hlt : (⟨p1, hp1_prime, hdisj1⟩ : {p : Ideal A0 // p.IsPrime ∧ Disjoint (m0.primeCompl : Set A0) p}) <
          ⟨m0, m0_isPrime, hdisj2⟩ := hp1_lt_m0
      exact e.symm.strictMono hlt
    let L : LTSeries (PrimeSpectrum A) :=
      RelSeries.cons (RelSeries.cons (RelSeries.singleton _ q2) q1 hq12) q0 hq01
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    refine le_iSup_of_le L ?_
    change (2 : ℕ∞) ≤ (2 : ℕ∞)
    exact le_rfl
  exact le_antisymm hle hge

noncomputable def residueA : A →+* k3 :=
  IsLocalization.lift (M := m0.primeCompl) (g := eval0) fun ⟨_, hy⟩ =>
    isUnit_iff_ne_zero.mpr hy

lemma residueA_algebraMap (f : A0) : residueA (algebraMap A0 A f) = eval0 f :=
  IsLocalization.lift_eq _ f

lemma residueA_surjective : Function.Surjective residueA := fun c =>
  ⟨algebraMap A0 A (MvPolynomial.C c), by simp [residueA_algebraMap, eval0]⟩

lemma ker_residueA : RingHom.ker residueA = IsLocalRing.maximalIdeal A := by
  have hmax : (RingHom.ker residueA).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective residueA residueA_surjective
  exact IsLocalRing.eq_maximalIdeal hmax

lemma residueA_dA : residueA dA = 0 := by
  rw [dA, residueA_algebraMap, eval0_d0]

/-! ### Fraction field `K0 = FractionRing A0` as fraction field of `A` -/

abbrev K0 := FractionRing A0

noncomputable def A_to_K0 : A →+* K0 :=
  IsLocalization.lift (M := m0.primeCompl) (g := algebraMap A0 K0) fun ⟨y, hy⟩ =>
    IsLocalization.map_units K0 ⟨y, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hy (h0 ▸ m0.zero_mem)⟩

noncomputable instance instAlgebraAK0 : Algebra A K0 := A_to_K0.toAlgebra

lemma A_to_K0_algebraMap (f : A0) : A_to_K0 (algebraMap A0 A f) = algebraMap A0 K0 f :=
  IsLocalization.lift_eq _ f

lemma A_to_K0_injective : Function.Injective A_to_K0 := by
  intro a b hab
  obtain ⟨⟨a0, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl a
  obtain ⟨⟨b0, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl b
  have ha : A_to_K0 (IsLocalization.mk' A a0 ⟨s, hs⟩) * algebraMap A0 K0 s = algebraMap A0 K0 a0 := by
    rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
  have hb : A_to_K0 (IsLocalization.mk' A b0 ⟨t, ht⟩) * algebraMap A0 K0 t = algebraMap A0 K0 b0 := by
    rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
  have heq : algebraMap A0 K0 (a0 * t) = algebraMap A0 K0 (b0 * s) := by
    rw [map_mul, map_mul, ← ha, ← hb, hab]; ring
  have heq0 : t * a0 = s * b0 := by
    have h0 := IsFractionRing.injective A0 K0 heq
    linear_combination h0
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap A0 A) heq0

instance instIsFractionRingAK0 : IsFractionRing A K0 where
  map_units := fun ⟨a, ha⟩ => isUnit_iff_ne_zero.mpr fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) (A_to_K0_injective (h.trans (map_zero _).symm))
  surj := fun z => by
    obtain ⟨⟨a0, ⟨s0, hs0⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) z
    have hs0_ne : s0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs0
    have hle : m0.primeCompl ≤ nonZeroDivisors A0 :=
      le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 m0.zero_mem)
    have hsA_ne : algebraMap A0 A s0 ≠ 0 := fun h =>
      hs0_ne (IsLocalization.injective A hle (h.trans (map_zero _).symm))
    refine ⟨(algebraMap A0 A a0, ⟨algebraMap A0 A s0, mem_nonZeroDivisors_iff_ne_zero.mpr hsA_ne⟩), ?_⟩
    change z * A_to_K0 (algebraMap A0 A s0) = A_to_K0 (algebraMap A0 A a0)
    rw [A_to_K0_algebraMap, A_to_K0_algebraMap, ← hz]
    exact IsLocalization.mk'_spec K0 a0 ⟨s0, hs0⟩
  exists_of_eq := fun {a b} h => ⟨1, by simpa using A_to_K0_injective h⟩

/-! ### Squarefreeness and non-squareness of `d0 = -(x^4 + y^4)` -/

lemma neg_one_not_sq_k3 : ∀ c : k3, c ^ 2 ≠ -1 := by decide

lemma d0_not_sq_ratio (p q : A0) (hq : q ≠ 0) : p ^ 2 ≠ d0 * q ^ 2 := by
  intro heq
  induction hdeg : q.totalDegree using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    let ev0 : A0 →+* Polynomial k3 :=
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial k3) else Polynomial.X)).toRingHom
    have hev0_ker : ∀ f : A0, ev0 f = 0 → x0 ∣ f := by
      intro f hf
      have hsupp : ∀ s ∈ f.support, 0 < s 0 := by
        intro s hs
        by_contra hle
        have hs0 : s 0 = 0 := Nat.eq_zero_of_not_pos hle
        have hcoeff : (ev0 f).coeff (s 1) = f.coeff s := by
          nth_rw 1 [MvPolynomial.as_sum f]
          rw [map_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single s]
          · simp only [ev0, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ↓reduceIte,
              show (1 : Fin 2) ≠ 0 by decide, hs0, pow_zero, one_mul,
              Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          · intro t ht hts
            by_cases ht0 : t 0 = 0
            · have ht1 : t 1 ≠ s 1 := by
                intro h1
                apply hts
                ext i
                fin_cases i
                · exact ht0.trans hs0.symm
                · exact h1
              simp only [ev0, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, ht0, pow_zero, one_mul,
                Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow, if_neg ht1.symm]
            · simp only [ev0, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, zero_pow ht0, zero_mul, mul_zero, Polynomial.coeff_zero]
          · intro hns; exact absurd hs hns
        rw [hf, Polynomial.coeff_zero] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hs) hcoeff.symm
      refine ⟨∑ s ∈ f.support, MvPolynomial.monomial (s - Finsupp.single 0 1) (f.coeff s), ?_⟩
      rw [Finset.mul_sum]
      nth_rw 1 [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [x0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      congr 1
      congr 1
      apply Finsupp.ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        have := hsupp s hs
        omega
      · simp
    by_cases hq0 : ev0 q = 0
    · obtain ⟨q', rfl⟩ := hev0_ker q hq0
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq
      have hp0 : ev0 p = 0 := by
        have h1 := congrArg ev0 heq
        simp only [map_pow, map_mul, hq0, zero_pow two_ne_zero, mul_zero,
          sq_eq_zero_iff] at h1
        exact h1
      obtain ⟨p', rfl⟩ := hev0_ker p hp0
      have heq' : p' ^ 2 = d0 * q' ^ 2 := by
        have h2 : x0 ^ 2 * p' ^ 2 = x0 ^ 2 * (d0 * q' ^ 2) := by
          calc x0 ^ 2 * p' ^ 2 = (x0 * p') ^ 2 := by ring
            _ = d0 * (x0 * q') ^ 2 := heq
            _ = x0 ^ 2 * (d0 * q' ^ 2) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)) h2
      have hlt : q'.totalDegree < (x0 * q').totalDegree := by
        rw [x0, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0) hq'0]
        simp
      exact ih q'.totalDegree (hdeg ▸ hlt) p' q' hq'0 heq' rfl
    · have h1 := congrArg ev0 heq
      have hd0 : ev0 d0 = -Polynomial.X ^ 4 := by
        simp [ev0, d0, x0, y0]
      rw [map_pow, map_mul, map_pow, hd0] at h1
      have hp0 : ev0 p ≠ 0 := by
        intro h
        rw [h, zero_pow two_ne_zero] at h1
        have : -Polynomial.X ^ 4 * (ev0 q) ^ 2 ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 Polynomial.X_ne_zero)) (pow_ne_zero 2 hq0)
        exact this h1.symm
      have hlc := congrArg Polynomial.leadingCoeff h1
      rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
        Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_pow] at hlc
      have hq_lc : (ev0 q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
      apply neg_one_not_sq_k3 ((ev0 p).leadingCoeff / (ev0 q).leadingCoeff)
      rw [div_pow, hlc, neg_one_mul, neg_div, div_self (pow_ne_zero 2 hq_lc)]

lemma dK0_not_sq : ∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 := by
  intro r hr
  obtain ⟨⟨p, ⟨q, hq⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) r
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hmul : algebraMap A0 K0 p = r * algebraMap A0 K0 q := by
    rw [← hr_eq]
    exact (IsLocalization.mk'_spec K0 p ⟨q, hq⟩).symm
  have hsq : algebraMap A0 K0 (p ^ 2) = algebraMap A0 K0 (d0 * q ^ 2) := by
    rw [map_pow, map_mul, map_pow, hmul, mul_pow, hr]
  exact d0_not_sq_ratio p q hq0 (IsFractionRing.injective A0 K0 hsq)

lemma d0_squarefree : Squarefree d0 := by
  intro g hg
  obtain ⟨h, hh⟩ := hg
  have h4 : (4 : A0) = 1 := by
    rw [← map_ofNat (MvPolynomial.C (R := k3) (σ := Fin 2)) 4, ← map_one (MvPolynomial.C (R := k3) (σ := Fin 2))]
    congr 1
  have h0 : g ∣ x0 ^ 3 := by
    have hd := congrArg (MvPolynomial.pderiv (0 : Fin 2)) hh
    have hlhs : MvPolynomial.pderiv (0 : Fin 2) d0 = -(x0 ^ 3) := by
      simp only [d0, x0, y0, map_neg, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      ring_nf
      rw [h4]; ring
    rw [hlhs, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hd
    have hdiv : g ∣ -(x0 ^ 3) := by
      refine ⟨MvPolynomial.pderiv 0 g * h + MvPolynomial.pderiv 0 g * h + g * MvPolynomial.pderiv 0 h, ?_⟩
      rw [hd]; ring
    exact (dvd_neg.mp hdiv)
  have h1 : g ∣ y0 ^ 3 := by
    have hd := congrArg (MvPolynomial.pderiv (1 : Fin 2)) hh
    have hlhs : MvPolynomial.pderiv (1 : Fin 2) d0 = -(y0 ^ 3) := by
      simp only [d0, x0, y0, map_neg, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      ring_nf
      rw [h4]; ring
    rw [hlhs, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hd
    have hdiv : g ∣ -(y0 ^ 3) := by
      refine ⟨MvPolynomial.pderiv 1 g * h + MvPolynomial.pderiv 1 g * h + g * MvPolynomial.pderiv 1 h, ?_⟩
      rw [hd]; ring
    exact (dvd_neg.mp hdiv)
  by_contra hnu
  have hg0 : g ≠ 0 := by
    intro hz; subst hz; simp at hh
    have hx : d0 ≠ 0 := fun hd => d0_not_sq_ratio 0 1 one_ne_zero (by simp [hd])
    exact hx hh
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hpx : p ∣ x0 := hp_prime.dvd_of_dvd_pow (hp_dvd.trans h0)
  have hpy : p ∣ y0 := hp_prime.dvd_of_dvd_pow (hp_dvd.trans h1)
  have hx0_ne : x0 ≠ 0 := MvPolynomial.X_ne_zero 0
  have hx0_irr : Irreducible x0 := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := congrArg eval0 (isUnit_iff_exists_inv.mp hu).choose_spec
      simp [eval0_x0] at this
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hx0_ne)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hx0_ne)
      have htd : a.totalDegree + b.totalDegree = 1 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab]
        simp [x0]
      have hdeg0 : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
      rcases hdeg0 with ha | hb
      · left
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha
        rw [ha]; exact (isUnit_iff_ne_zero.mpr (by intro h; apply ha0; rw [ha, h, map_zero])).map MvPolynomial.C
      · right
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb
        rw [hb]; exact (isUnit_iff_ne_zero.mpr (by intro h; apply hb0; rw [hb, h, map_zero])).map MvPolynomial.C
  obtain ⟨c0, hc0⟩ := hpx
  have hc0_unit : IsUnit c0 := (hx0_irr.isUnit_or_isUnit hc0).resolve_left hp_irr.not_isUnit
  have hxy : x0 ∣ y0 := by
    obtain ⟨c, hc⟩ := hpy
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hc0_unit
    exact ⟨u * c, by rw [hc, hc0]; linear_combination -p * c * hu⟩
  obtain ⟨c, hc⟩ := hxy
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : k3) else 1)) hc
  simp [x0, y0] at hev

/-! ### The counterexample ring `R_ex = A[z]/(z^2 - dA)` -/

abbrev R_ex := QuadraticAlgebra A dA 0
abbrev K_ex := QuadraticAlgebra K0 (algebraMap A0 K0 d0) 0

instance : Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r) :=
  ⟨fun r => by simpa using dK0_not_sq r⟩

noncomputable instance : Field K_ex := inferInstance

noncomputable def R_ex_to_K_ex : R_ex →+* K_ex where
  toFun z := ⟨A_to_K0 z.re, A_to_K0 z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, dA, A_to_K0_algebraMap]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

lemma R_ex_to_K_ex_injective : Function.Injective R_ex_to_K_ex := by
  intro z w h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  exact QuadraticAlgebra.ext (A_to_K0_injective hre) (A_to_K0_injective him)

instance : IsDomain R_ex :=
  R_ex_to_K_ex_injective.isDomain R_ex_to_K_ex

instance : Module.Finite A R_ex := by
  classical
  refine Module.Finite.of_fg_top ?_
  refine ⟨{1, QuadraticAlgebra.omega}, ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b⟩ := z
  rw [QuadraticAlgebra.mk_eq_add_smul_omega a b, Algebra.algebraMap_eq_smul_one]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

instance : IsNoetherianRing R_ex := Algebra.FiniteType.isNoetherianRing A R_ex

instance : Algebra.IsIntegral A R_ex := Algebra.IsIntegral.of_finite A R_ex

lemma algebraMap_A_R_ex_injective : Function.Injective (algebraMap A R_ex) := fun a b h => by
  simpa using congrArg QuadraticAlgebra.re h

lemma ringKrullDim_R_ex : ringKrullDim R_ex = 2 := by
  rw [ringKrullDim_eq_of_isIntegral algebraMap_A_R_ex_injective, ringKrullDim_A]

-- Local ring and residue field of R_ex
noncomputable def residueR : R_ex →+* k3 where
  toFun z := residueA z.re
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_mul' z w := by
    rw [QuadraticAlgebra.re_mul]
    simp [residueA_dA]
  map_zero' := by simp
  map_add' z w := by simp

lemma residueR_surjective : Function.Surjective residueR := fun c => by
  obtain ⟨a, ha⟩ := residueA_surjective c
  exact ⟨⟨a, 0⟩, ha⟩

lemma isUnit_R_ex_iff (z : R_ex) : IsUnit z ↔ residueR z ≠ 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have hnorm : residueA z.norm = (residueR z) ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    change residueA (z.re * z.re + 0 * z.re * z.im - dA * z.im * z.im) = (residueA z.re) ^ 2
    simp [residueA_dA, sq]
  rw [← IsLocalRing.notMem_maximalIdeal, ← ker_residueA, RingHom.mem_ker, hnorm]
  simp

instance : IsLocalRing R_ex :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => by
    rw [isUnit_R_ex_iff, isUnit_R_ex_iff, map_sub, map_one]
    by_cases h : residueR z = 0
    · right; simp [h]
    · left; exact h

lemma ker_residueR : RingHom.ker residueR = IsLocalRing.maximalIdeal R_ex :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective residueR residueR_surjective)

lemma odd_ringChar_residueField_R_ex : Odd (ringChar (IsLocalRing.ResidueField R_ex)) := by
  have e : IsLocalRing.ResidueField R_ex ≃+* k3 :=
    (Ideal.quotEquivOfEq ker_residueR.symm).trans
      (RingHom.quotientKerEquivOfSurjective residueR_surjective)
  have hchar : ringChar (IsLocalRing.ResidueField R_ex) = 3 := by
    apply ringChar.eq_iff.mpr
    constructor
    intro n
    rw [← map_eq_zero_iff e e.injective, map_natCast, ZMod.natCast_eq_zero_iff]
  rw [hchar]
  exact ⟨1, rfl⟩

-- K_ex is a fraction ring of R_ex
noncomputable instance instAlgebraRexKex : Algebra R_ex K_ex := R_ex_to_K_ex.toAlgebra

instance instIsFractionRingRexKex : IsFractionRing R_ex K_ex where
  map_units := fun ⟨z, hz⟩ => isUnit_iff_ne_zero.mpr fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hz) (R_ex_to_K_ex_injective (h.trans (map_zero _).symm))
  surj := fun w => by
    obtain ⟨⟨a1, ⟨s1, hs1⟩⟩, hre⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) w.re
    obtain ⟨⟨a2, ⟨s2, hs2⟩⟩, him⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) w.im
    have hs10 : s1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs1
    have hs20 : s2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs2
    refine ⟨(⟨a1 * s2, a2 * s1⟩, ⟨⟨s1 * s2, 0⟩, mem_nonZeroDivisors_iff_ne_zero.mpr (by
      intro h; exact mul_ne_zero hs10 hs20 (congrArg QuadraticAlgebra.re h))⟩), ?_⟩
    have hs1_eq : w.re * A_to_K0 s1 = A_to_K0 a1 := by
      rw [← hre]; exact IsLocalization.mk'_spec K0 a1 ⟨s1, hs1⟩
    have hs2_eq : w.im * A_to_K0 s2 = A_to_K0 a2 := by
      rw [← him]; exact IsLocalization.mk'_spec K0 a2 ⟨s2, hs2⟩
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]
      change w.re * A_to_K0 (s1 * s2) + algebraMap A0 K0 d0 * w.im * A_to_K0 0 = A_to_K0 (a1 * s2)
      simp only [map_mul, map_zero, mul_zero, add_zero]
      rw [← mul_assoc, hs1_eq]
    · rw [QuadraticAlgebra.im_mul]
      change w.re * A_to_K0 0 + w.im * A_to_K0 (s1 * s2) + 0 * w.im * A_to_K0 0 = A_to_K0 (a2 * s1)
      simp only [map_mul, map_zero, mul_zero, zero_add, add_zero]
      rw [mul_comm (A_to_K0 s1), ← mul_assoc, hs2_eq, mul_comm]
  exists_of_eq := fun {z w} h => ⟨1, by simpa using R_ex_to_K_ex_injective h⟩

lemma three_eq_zero_A : (3 : A) = 0 := by
  rw [← map_ofNat (algebraMap A0 A) 3]
  have h3 : (3 : A0) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (R := k3) (σ := Fin 2)) 3, show (3 : k3) = 0 by decide, map_zero]
  rw [h3, map_zero]

-- R_ex is integrally closed!
instance : IsIntegrallyClosed R_ex := by
  rw [isIntegrallyClosed_iff K_ex]
  intro w hw
  have htower1 : IsScalarTower A R_ex K_ex := IsScalarTower.of_algebraMap_eq fun a => by
    apply QuadraticAlgebra.ext
    · rfl
    · change (0 : K0) = A_to_K0 0
      rw [map_zero]
  have htower2 : IsScalarTower A K0 K_ex := inferInstance
  have hwA : IsIntegral A w := isIntegral_trans _ hw
  let conj : K_ex →ₐ[A] K_ex :=
    { toFun := star
      map_one' := star_one _
      map_mul' := fun x y => by rw [star_mul, mul_comm]
      map_zero' := star_zero _
      map_add' := star_add
      commutes' := fun a => by
        apply QuadraticAlgebra.ext
        · change A_to_K0 a + 0 * 0 = A_to_K0 a; simp
        · change -(0 : K0) = 0; simp }
  have hstar : IsIntegral A (star w) := hwA.map conj
  have htrace : IsIntegral A (w + star w) := hwA.add hstar
  have h2re : IsIntegral A (2 * w.re) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := htrace
    refine ⟨p, hp_monic, ?_⟩
    have hre_eq : (w + star w) = algebraMap K0 K_ex (2 * w.re) := by
      apply QuadraticAlgebra.ext
      · change w.re + (w.re + 0 * w.im) = 2 * w.re; ring
      · change w.im + -w.im = 0; ring
    rw [hre_eq] at hp_eval
    have hmap : Polynomial.eval₂ (algebraMap A K_ex) (algebraMap K0 K_ex (2 * w.re)) p =
        algebraMap K0 K_ex (Polynomial.eval₂ (algebraMap A K0) (2 * w.re) p) := by
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [hmap] at hp_eval
    have hinj : Function.Injective (algebraMap K0 K_ex) := fun x y h => by
      simpa using congrArg QuadraticAlgebra.re h
    exact hinj (hp_eval.trans (map_zero _).symm)
  have hA_ic : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization (M := m0.primeCompl) (S := A)
      (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hx (h ▸ m0.zero_mem)))
  obtain ⟨a2, ha2⟩ := (isIntegrallyClosed_iff K0).mp hA_ic h2re
  have hre_mem : ∃ a : A, A_to_K0 a = w.re := by
    refine ⟨-a2, ?_⟩
    have h2eq : (2 : K0) = -1 := by
      have : (3 : K0) = 0 := by rw [← map_ofNat A_to_K0 3, three_eq_zero_A, map_zero]
      linear_combination this
    rw [map_neg]
    change -(A_to_K0 a2) = w.re
    have ha2' : A_to_K0 a2 = 2 * w.re := ha2
    rw [ha2', h2eq]; ring
  obtain ⟨a, ha⟩ := hre_mem
  have him_int : IsIntegral A (w - algebraMap A K_ex a) := hwA.sub isIntegral_algebraMap
  have hsq_int : IsIntegral A ((w - algebraMap A K_ex a) ^ 2) := him_int.pow 2
  have hsq_eq : (w - algebraMap A K_ex a) ^ 2 =
      algebraMap K0 K_ex (A_to_K0 dA * w.im ^ 2) := by
    rw [sq]
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]
      change (w.re - A_to_K0 a) * (w.re - A_to_K0 a) +
        algebraMap A0 K0 d0 * (w.im - 0) * (w.im - 0) = A_to_K0 dA * w.im ^ 2
      rw [ha, dA, A_to_K0_algebraMap]; ring
    · rw [QuadraticAlgebra.im_mul]
      change (w.re - A_to_K0 a) * (w.im - 0) + (w.im - 0) * (w.re - A_to_K0 a) +
        0 * (w.im - 0) * (w.im - 0) = 0
      rw [ha]; ring
  have hdim_int : IsIntegral A (A_to_K0 dA * w.im ^ 2) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hsq_int
    refine ⟨p, hp_monic, ?_⟩
    rw [hsq_eq] at hp_eval
    have hmap : Polynomial.eval₂ (algebraMap A K_ex) (algebraMap K0 K_ex (A_to_K0 dA * w.im ^ 2)) p =
        algebraMap K0 K_ex (Polynomial.eval₂ (algebraMap A K0) (A_to_K0 dA * w.im ^ 2) p) := by
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [hmap] at hp_eval
    have hinj : Function.Injective (algebraMap K0 K_ex) := fun x y h => by
      simpa using congrArg QuadraticAlgebra.re h
    exact hinj (hp_eval.trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff K0).mp hA_ic hdim_int
  have hc' : A_to_K0 c = A_to_K0 dA * w.im ^ 2 := hc
  -- Write c = c0 / t (t ∉ m0) and w.im = u / v in UFD A0 with no common irreducible factor
  have him_mem : ∃ b : A, A_to_K0 b = w.im := by
    obtain ⟨⟨c0, ⟨t, ht⟩⟩, hc0_eq⟩ := IsLocalization.mk'_surjective m0.primeCompl c
    obtain ⟨⟨u, ⟨v, hv⟩⟩, hvim⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) w.im
    have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have hreduce : ∀ n : ℕ, ∀ u' v' : A0, v' ≠ 0 →
        (UniqueFactorizationMonoid.factors v').card ≤ n →
        ∃ u1 v1 : A0, v1 ≠ 0 ∧ u' * v1 = v' * u1 ∧
          ∀ p : A0, Irreducible p → p ∣ u1 → p ∣ v1 → False := by
      intro n
      induction n with
      | zero =>
        intro u' v' hv' hcard
        refine ⟨u', v', hv', by ring, fun p hp _ hpv => ?_⟩
        have hzero : UniqueFactorizationMonoid.factors v' = 0 :=
          Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hv'_unit : IsUnit v' := by
          obtain ⟨u0, hu0⟩ := UniqueFactorizationMonoid.factors_prod hv'
          rw [hzero, Multiset.prod_zero, one_mul] at hu0
          rw [← hu0]; exact u0.isUnit
        exact hp.not_isUnit (isUnit_of_dvd_unit hpv hv'_unit)
      | succ n ih =>
        intro u' v' hv' hcard
        by_cases hcom : ∃ p : A0, Irreducible p ∧ p ∣ u' ∧ p ∣ v'
        · obtain ⟨p, hp_irr, ⟨u2, hu2⟩, ⟨v2, hv2⟩⟩ := hcom
          have hv2_ne : v2 ≠ 0 := right_ne_zero_of_mul (hv2 ▸ hv')
          have hcard_lt : (UniqueFactorizationMonoid.factors v2).card <
              (UniqueFactorizationMonoid.factors v').card := by
            have hfac_eq := UniqueFactorizationMonoid.factors_mul hp_irr.ne_zero hv2_ne
            rw [← hv2] at hfac_eq
            have hcard_eq : (UniqueFactorizationMonoid.factors v').card =
                (UniqueFactorizationMonoid.factors p).card +
                (UniqueFactorizationMonoid.factors v2).card := by
              rw [← Multiset.card_add]
              exact Multiset.card_eq_card_of_rel hfac_eq
            have hp_card : 0 < (UniqueFactorizationMonoid.factors p).card := by
              by_contra h0
              have hfz : UniqueFactorizationMonoid.factors p = 0 :=
                Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
              obtain ⟨u0, hu0⟩ := UniqueFactorizationMonoid.factors_prod hp_irr.ne_zero
              rw [hfz, Multiset.prod_zero, one_mul] at hu0
              exact hp_irr.not_isUnit (hu0 ▸ u0.isUnit)
            omega
          obtain ⟨u1, v1, hv10, heq, hcop⟩ := ih u2 v2 hv2_ne (by omega)
          refine ⟨u1, v1, hv10, ?_, hcop⟩
          rw [hu2, hv2]; linear_combination p * heq
        · refine ⟨u', v', hv', by ring, fun p hp hpu hpv => hcom ⟨p, hp, hpu, hpv⟩⟩
    obtain ⟨u1, v1, hv10, huv_eq, hcop⟩ := hreduce _ u v hv0 le_rfl
    have h1 : algebraMap A0 K0 u1 = w.im * algebraMap A0 K0 v1 := by
      have h0 : algebraMap A0 K0 u = w.im * algebraMap A0 K0 v := by
        rw [← hvim]; exact (IsLocalization.mk'_spec K0 u ⟨v, hv⟩).symm
      have hvK : algebraMap A0 K0 v ≠ 0 := fun h =>
        hv0 (IsFractionRing.injective A0 K0 (h.trans (map_zero _).symm))
      apply mul_left_cancel₀ hvK
      have heqK := congrArg (algebraMap A0 K0) huv_eq
      rw [map_mul, map_mul, h0] at heqK
      linear_combination -heqK
    have hc_mul : A_to_K0 c * algebraMap A0 K0 t = algebraMap A0 K0 c0 := by
      rw [← hc0_eq, ← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
    have heq_uv : d0 * t * u1 ^ 2 = c0 * v1 ^ 2 := by
      have h2 : algebraMap A0 K0 (d0 * t * u1 ^ 2) = algebraMap A0 K0 (c0 * v1 ^ 2) := by
        rw [map_mul, map_mul, map_pow, map_mul, map_pow, h1, mul_pow, ← hc_mul, hc', dA,
          A_to_K0_algebraMap]
        ring
      exact IsFractionRing.injective A0 K0 h2
    -- Show v1 ∉ m0!
    have hv1_nm : v1 ∉ m0 := by
      intro hv1_m
      have hfac := UniqueFactorizationMonoid.factors_prod hv10
      have hprod_m0 : (UniqueFactorizationMonoid.factors v1).prod ∈ m0 := by
        obtain ⟨u0, hu0⟩ := hfac
        rw [← hu0] at hv1_m
        rcases m0_isPrime.mem_or_mem hv1_m with h | h
        · exact h
        · exact absurd (Ideal.eq_top_of_isUnit_mem m0 h u0.isUnit) m0_isPrime.ne_top
      have hex_fac : ∀ s : Multiset A0, s.prod ∈ m0 → ∃ p ∈ s, p ∈ m0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro h1
          exact absurd (Ideal.eq_top_of_isUnit_mem m0 h1 isUnit_one) m0_isPrime.ne_top
        | cons a s ih =>
          intro hprod
          rw [Multiset.prod_cons] at hprod
          rcases m0_isPrime.mem_or_mem hprod with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨p, hp, hpm⟩ := ih hs
            exact ⟨p, Multiset.mem_cons_of_mem hp, hpm⟩
      obtain ⟨p, hp_mem, hp_m0⟩ := hex_fac _ hprod_m0
      have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
      have hp_dvd : p ∣ v1 := UniqueFactorizationMonoid.dvd_of_mem_factors hp_mem
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_ndvd_u1 : ¬ p ∣ u1 := fun h => hcop p hp_irr h hp_dvd
      have hp_ndvd_t : ¬ p ∣ t := fun ⟨k, hk⟩ => ht (hk ▸ m0.mul_mem_right k hp_m0)
      have hp2 : p ^ 2 ∣ d0 * t * u1 ^ 2 := (pow_dvd_pow_of_dvd hp_dvd 2).trans ⟨c0, by rw [heq_uv]; ring⟩
      have hp1 : p ∣ d0 := by
        rcases hp_prime.dvd_or_dvd ((dvd_pow_self p two_ne_zero).trans hp2) with h | h
        · exact (hp_prime.dvd_or_dvd h).resolve_right hp_ndvd_t
        · exact absurd (hp_prime.dvd_of_dvd_pow h) hp_ndvd_u1
      obtain ⟨d1, hd1⟩ := hp1
      have hp_dvd_d1 : p ∣ d1 := by
        have hp_dvd_prod : p ∣ d1 * t * u1 ^ 2 := by
          obtain ⟨k, hk⟩ := hp2
          refine ⟨k, mul_left_cancel₀ hp_prime.ne_zero ?_⟩
          calc p * (d1 * t * u1 ^ 2) = (p * d1) * t * u1 ^ 2 := by ring
            _ = d0 * t * u1 ^ 2 := by rw [← hd1]
            _ = p ^ 2 * k := hk
            _ = p * (p * k) := by ring
        rcases hp_prime.dvd_or_dvd hp_dvd_prod with h | h
        · exact (hp_prime.dvd_or_dvd h).resolve_right hp_ndvd_t
        · exact absurd (hp_prime.dvd_of_dvd_pow h) hp_ndvd_u1
      obtain ⟨d2, rfl⟩ := hp_dvd_d1
      exact hp_irr.not_isUnit (d0_squarefree p ⟨d2, by rw [hd1]; ring⟩)
    refine ⟨IsLocalization.mk' A u1 (⟨v1, hv1_nm⟩ : m0.primeCompl), ?_⟩
    have hv1K : algebraMap A0 K0 v1 ≠ 0 := fun h =>
      hv10 (IsFractionRing.injective A0 K0 (h.trans (map_zero _).symm))
    apply mul_right_cancel₀ hv1K
    rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap, h1,
      A_to_K0_algebraMap]
  obtain ⟨b, hb⟩ := him_mem
  exact ⟨⟨a, b⟩, by apply QuadraticAlgebra.ext <;> [exact ha; exact hb]⟩

/-! ### Action of `G_ex = Multiplicative (ZMod 2)` on `R_ex` and invariant ring `R_ex^G ≃+* A` -/

abbrev G_ex := Multiplicative (ZMod 2)

noncomputable def actG (g : G_ex) (z : R_ex) : R_ex :=
  if Multiplicative.toAdd g = 0 then z else star z

noncomputable instance : MulSemiringAction G_ex R_ex where
  smul := actG
  one_smul z := by change actG 1 z = z; simp [actG]
  mul_smul g h z := by
    change actG (g * h) z = actG g (actG h z)
    have hcase : ∀ x : G_ex, Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := fun x => by
      have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      exact hz2 (Multiplicative.toAdd x)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hcase g with hg | hg <;> rcases hcase h with hh | hh <;>
      simp [actG, toAdd_mul, hg, hh, h11]
  smul_zero g := by
    change actG g 0 = 0
    simp only [actG]; split_ifs
    · rfl
    · apply QuadraticAlgebra.ext <;> simp
  smul_add g z w := by
    change actG g (z + w) = actG g z + actG g w
    simp only [actG]; split_ifs
    · rfl
    · apply QuadraticAlgebra.ext <;> simp [add_comm]
  smul_one g := by
    change actG g 1 = 1
    simp only [actG]; split_ifs
    · rfl
    · apply QuadraticAlgebra.ext
      · change (1 : A) + 0 * 0 = 1; ring
      · change -(0 : A) = 0; ring
  smul_mul g z w := by
    change actG g (z * w) = actG g z * actG g w
    simp only [actG]; split_ifs
    · rfl
    · apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

lemma fixedPoints_im_eq_zero (z : FixedPoints.subring R_ex G_ex) : z.1.im = 0 := by
  have hfix := z.2 (Multiplicative.ofAdd (1 : ZMod 2))
  change actG (Multiplicative.ofAdd (1 : ZMod 2)) z.1 = z.1 at hfix
  have h1 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
  simp only [actG, if_neg h1] at hfix
  have him := congrArg QuadraticAlgebra.im hfix
  change -z.1.im = z.1.im at him
  linear_combination z.1.im * three_eq_zero_A + him

noncomputable def fixedPointsEquivA : FixedPoints.subring R_ex G_ex ≃+* A where
  toFun z := z.1.re
  invFun a := ⟨⟨a, 0⟩, fun g => by
    change actG g ⟨a, 0⟩ = ⟨a, 0⟩
    simp only [actG]
    split_ifs
    · rfl
    · apply QuadraticAlgebra.ext <;> simp⟩
  left_inv z := by
    apply Subtype.ext
    exact QuadraticAlgebra.ext rfl (fixedPoints_im_eq_zero z).symm
  right_inv _ := rfl
  map_mul' z w := by
    rw [Subring.coe_mul, QuadraticAlgebra.re_mul, fixedPoints_im_eq_zero z]
    simp
  map_add' _ _ := rfl

lemma isRegularLocalRing_stalk_Spec_A (x : Spec (CommRingCat.of A)) :
    IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk x) := by
  have : IsRegularRing A0 := inferInstance
  have : x.asIdeal.IsPrime := x.isPrime
  let p0 : Ideal A0 := Ideal.comap (algebraMap A0 A) x.asIdeal
  have : p0.IsPrime := Ideal.IsPrime.comap (algebraMap A0 A)
  have : IsRegularLocalRing (Localization.AtPrime p0) :=
    IsRegularRing.isRegularLocalRing_localization p0
  have hp0_le : p0 ≤ m0 := by
    intro a ha
    by_contra hnm
    have hu : IsUnit (algebraMap A0 A a) :=
      IsLocalization.map_units A (⟨a, hnm⟩ : m0.primeCompl)
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal ha hu)
  have hM : m0.primeCompl ≤ p0.primeCompl := fun a ha => fun h => ha (hp0_le h)
  have : IsScalarTower A0 A (Localization.AtPrime x.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization p0.primeCompl (Localization.AtPrime x.asIdeal) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨a, ha⟩
      have ha' : algebraMap A0 A a ∈ x.asIdeal.primeCompl := ha
      exact IsLocalization.map_units (Localization.AtPrime x.asIdeal) ⟨algebraMap A0 A a, ha'⟩
    · intro z
      obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl z
      obtain ⟨⟨a0, ⟨t1, ht1⟩⟩, ha_eq⟩ := IsLocalization.mk'_surjective m0.primeCompl a
      obtain ⟨⟨s0, ⟨t2, ht2⟩⟩, hs_eq⟩ := IsLocalization.mk'_surjective m0.primeCompl s
      have hs0 : s0 ∈ p0.primeCompl := by
        intro hmem
        have h1 : algebraMap A0 A s0 = s * algebraMap A0 A t2 := by
          rw [← hs_eq]; exact (IsLocalization.mk'_spec A s0 ⟨t2, ht2⟩).symm
        have hmemA : s * algebraMap A0 A t2 ∈ x.asIdeal := h1 ▸ hmem
        rcases x.isPrime.mem_or_mem hmemA with hsx | ht2x
        · exact hs hsx
        · exact ht2 (hp0_le ht2x)
      refine ⟨(a0 * t2, ⟨s0 * t1, p0.primeCompl.mul_mem hs0 (hM ht1)⟩), ?_⟩
      have ha1 : algebraMap A0 A a0 = a * algebraMap A0 A t1 := by
        rw [← ha_eq]; exact (IsLocalization.mk'_spec A a0 ⟨t1, ht1⟩).symm
      have hs1 : algebraMap A0 A s0 = s * algebraMap A0 A t2 := by
        rw [← hs_eq]; exact (IsLocalization.mk'_spec A s0 ⟨t2, ht2⟩).symm
      change IsLocalization.mk' (Localization.AtPrime x.asIdeal) a ⟨s, hs⟩ *
          algebraMap A (Localization.AtPrime x.asIdeal) (algebraMap A0 A (s0 * t1)) =
        algebraMap A (Localization.AtPrime x.asIdeal) (algebraMap A0 A (a0 * t2))
      rw [map_mul, map_mul, map_mul, map_mul, hs1, ha1, map_mul, map_mul]
      have hspec : IsLocalization.mk' (Localization.AtPrime x.asIdeal) a ⟨s, hs⟩ *
          algebraMap A (Localization.AtPrime x.asIdeal) s =
          algebraMap A (Localization.AtPrime x.asIdeal) a :=
        IsLocalization.mk'_spec (Localization.AtPrime x.asIdeal) a ⟨s, hs⟩
      calc
        IsLocalization.mk' (Localization.AtPrime x.asIdeal) a ⟨s, hs⟩ *
            (algebraMap A _ s * algebraMap A _ (algebraMap A0 A t2) *
              algebraMap A _ (algebraMap A0 A t1))
          = (IsLocalization.mk' (Localization.AtPrime x.asIdeal) a ⟨s, hs⟩ *
              algebraMap A _ s) *
              (algebraMap A _ (algebraMap A0 A t2) * algebraMap A _ (algebraMap A0 A t1)) := by
            ac_rfl
        _ = algebraMap A _ a *
              (algebraMap A _ (algebraMap A0 A t2) * algebraMap A _ (algebraMap A0 A t1)) := by
            rw [hspec]
        _ = algebraMap A _ a * algebraMap A _ (algebraMap A0 A t1) *
              algebraMap A _ (algebraMap A0 A t2) := by
            ac_rfl
    · intro a b hab
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := x.asIdeal.primeCompl)
        (S := Localization.AtPrime x.asIdeal) hab
      obtain ⟨⟨c0, ⟨t, ht⟩⟩, hc0_eq⟩ := IsLocalization.mk'_surjective m0.primeCompl c
      have hc0_mem : c0 ∈ p0.primeCompl := by
        intro hmem
        have h1 : algebraMap A0 A c0 = c * algebraMap A0 A t := by
          rw [← hc0_eq]; exact (IsLocalization.mk'_spec A c0 ⟨t, ht⟩).symm
        have hmemA : c * algebraMap A0 A t ∈ x.asIdeal := h1 ▸ hmem
        rcases x.isPrime.mem_or_mem hmemA with hcx | htx
        · exact hc hcx
        · exact ht (hp0_le htx)
      have h1 : algebraMap A0 A (c0 * a) = algebraMap A0 A (c0 * b) := by
        have hc1 : algebraMap A0 A c0 = c * algebraMap A0 A t := by
          rw [← hc0_eq]; exact (IsLocalization.mk'_spec A c0 ⟨t, ht⟩).symm
        rw [map_mul, map_mul, hc1]
        linear_combination algebraMap A0 A t * hc_eq
      exact ⟨⟨c0, hc0_mem⟩,
        IsLocalization.injective (M := m0.primeCompl) A
          (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hx (h ▸ m0.zero_mem))) h1⟩
  have e1 : Localization.AtPrime p0 ≃+* Localization.AtPrime x.asIdeal :=
    (IsLocalization.algEquiv p0.primeCompl (Localization.AtPrime p0)
      (Localization.AtPrime x.asIdeal)).toRingEquiv
  have e2 : Localization.AtPrime x.asIdeal ≃+* (Spec (CommRingCat.of A)).presheaf.stalk x :=
    (Spec.stalkIso (CommRingCat.of A) x).symm.commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv (e1.trans e2)

end Part1

section Part3A

/-! ### Part 3A.1: Elementary transcendence degree bound on `K_ex` -/

lemma zmod3_ringHom_eq {R : Type*} [Semiring R] (f g : k3 →+* R) : f = g :=
  Subsingleton.elim f g

private def A0Bounded (M : ℕ) (f : A0) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, MvPolynomial.coeff e f ≠ 0 → e 0 ≤ M ∧ e 1 ≤ M

private lemma A0Bounded_zero (M : ℕ) : A0Bounded M 0 := by
  intro e he; simp at he

private lemma A0Bounded_one (M : ℕ) : A0Bounded M 1 := by
  intro e he
  by_cases h0 : e = 0
  · subst h0; simp
  · exfalso; apply he
    rw [MvPolynomial.coeff_one, if_neg (Ne.symm h0)]

private lemma A0Bounded_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {f : A0} (hf : A0Bounded M₁ f) :
    A0Bounded M₂ f := fun e he => ⟨(hf e he).1.trans h, (hf e he).2.trans h⟩

private lemma A0Bounded_add {M : ℕ} {f g : A0} (hf : A0Bounded M f) (hg : A0Bounded M g) :
    A0Bounded M (f + g) := by
  intro e he
  rw [MvPolynomial.coeff_add] at he
  by_cases h1 : MvPolynomial.coeff e f = 0
  · rw [h1, zero_add] at he; exact hg e he
  · exact hf e h1

private lemma A0Bounded_neg {M : ℕ} {f : A0} (hf : A0Bounded M f) : A0Bounded M (-f) := by
  intro e he
  rw [MvPolynomial.coeff_neg, neg_ne_zero] at he
  exact hf e he

private lemma A0Bounded_mul {M₁ M₂ : ℕ} {f g : A0} (hf : A0Bounded M₁ f) (hg : A0Bounded M₂ g) :
    A0Bounded (M₁ + M₂) (f * g) := by
  intro e he
  rw [MvPolynomial.coeff_mul] at he
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have ha := hf ab.1 (left_ne_zero_of_mul hne)
  have hb := hg ab.2 (right_ne_zero_of_mul hne)
  rw [← hab]
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

private lemma A0Bounded_d0 : A0Bounded 4 d0 := by
  apply A0Bounded_neg
  apply A0Bounded_add
  · intro e he
    change MvPolynomial.coeff e (MvPolynomial.X 0 ^ 4) ≠ 0 at he
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at he
    split_ifs at he with h
    · subst h; simp
    · exact absurd rfl he
  · intro e he
    change MvPolynomial.coeff e (MvPolynomial.X 1 ^ 4) ≠ 0 at he
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at he
    split_ifs at he with h
    · subst h; simp
    · exact absurd rfl he

private lemma exists_A0Bounded (f : A0) : ∃ M : ℕ, A0Bounded M f := by
  refine ⟨f.totalDegree, fun e he => ?_⟩
  have hmem : e ∈ f.support := MvPolynomial.mem_support_iff.mpr he
  have hle : e.sum (fun _ n => n) ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hmem
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
  omega

private noncomputable def pairToKex (p q : A0) : K_ex :=
  ⟨algebraMap A0 K0 p, algebraMap A0 K0 q⟩

private lemma pairToKex_mul (p₁ q₁ p₂ q₂ : A0) :
    pairToKex p₁ q₁ * pairToKex p₂ q₂ =
      pairToKex (p₁ * p₂ + d0 * q₁ * q₂) (p₁ * q₂ + q₁ * p₂) := by
  apply QuadraticAlgebra.ext
  · change algebraMap A0 K0 p₁ * algebraMap A0 K0 p₂ +
        algebraMap A0 K0 d0 * algebraMap A0 K0 q₁ * algebraMap A0 K0 q₂ =
      algebraMap A0 K0 (p₁ * p₂ + d0 * q₁ * q₂)
    simp [map_add, map_mul]
  · change algebraMap A0 K0 p₁ * algebraMap A0 K0 q₂ +
        algebraMap A0 K0 q₁ * algebraMap A0 K0 p₂ +
        0 * algebraMap A0 K0 q₁ * algebraMap A0 K0 q₂ =
      algebraMap A0 K0 (p₁ * q₂ + q₁ * p₂)
    simp [map_add, map_mul]

private lemma pairToKex_C_mul (c : k3) (p q : A0) :
    pairToKex (MvPolynomial.C c) 0 * pairToKex p q =
      pairToKex (MvPolynomial.C c * p) (MvPolynomial.C c * q) := by
  rw [pairToKex_mul]; simp

private lemma pairToKex_add (p₁ q₁ p₂ q₂ : A0) :
    pairToKex p₁ q₁ + pairToKex p₂ q₂ = pairToKex (p₁ + p₂) (q₁ + q₂) := by
  apply QuadraticAlgebra.ext <;> simp [pairToKex, map_add]

private lemma pairToKex_zero : pairToKex 0 0 = 0 := by
  apply QuadraticAlgebra.ext <;> simp [pairToKex]

private lemma pairToKex_one : pairToKex 1 0 = 1 := by
  apply QuadraticAlgebra.ext <;> simp [pairToKex, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private def KexBounded (M : ℕ) (w : K_ex) : Prop :=
  ∃ p q : A0, A0Bounded M p ∧ A0Bounded M q ∧ w = pairToKex p q

private lemma KexBounded_one : KexBounded 0 1 :=
  ⟨1, 0, A0Bounded_one 0, A0Bounded_zero 0, pairToKex_one.symm⟩

private lemma KexBounded_mul {M₁ M₂ : ℕ} {w₁ w₂ : K_ex}
    (h₁ : KexBounded M₁ w₁) (h₂ : KexBounded M₂ w₂) :
    KexBounded (M₁ + M₂ + 4) (w₁ * w₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hp₂, hq₂, rfl⟩ := h₂
  refine ⟨p₁ * p₂ + d0 * q₁ * q₂, p₁ * q₂ + q₁ * p₂, ?_, ?_, pairToKex_mul _ _ _ _⟩
  · apply A0Bounded_add
    · exact A0Bounded_mono (by omega) (A0Bounded_mul hp₁ hp₂)
    · have h1 := A0Bounded_mul (A0Bounded_mul A0Bounded_d0 hq₁) hq₂
      exact A0Bounded_mono (by omega) h1
  · apply A0Bounded_add
    · exact A0Bounded_mono (by omega) (A0Bounded_mul hp₁ hq₂)
    · exact A0Bounded_mono (by omega) (A0Bounded_mul hq₁ hp₂)

private lemma KexBounded_pow {D : ℕ} {w : K_ex} (hw : KexBounded D w) (n : ℕ) :
    KexBounded (n * (D + 4)) (w ^ n) := by
  induction n with
  | zero => simpa using KexBounded_one
  | succ n ih =>
    rw [pow_succ]
    have hmul := KexBounded_mul ih hw
    have heq : n * (D + 4) + D + 4 = (n + 1) * (D + 4) := by ring
    rwa [heq] at hmul

theorem trdeg_bound_K_ex [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    {s : ℕ} (g : MvPolynomial (Fin s) k3 →+* K_ex)
    (hg : Function.Injective g) : s ≤ 2 := by
  by_contra hgt
  have hs3 : 3 ≤ s := by omega
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let i2 : Fin s := ⟨2, by omega⟩
  let u0 : K_ex := g (MvPolynomial.X i0)
  let u1 : K_ex := g (MvPolynomial.X i1)
  let u2 : K_ex := g (MvPolynomial.X i2)
  -- Express each u_j as a pair over a common nonzero denominator r ∈ A0
  have hclear : ∀ w : K_ex, ∃ r p q : A0, r ≠ 0 ∧ pairToKex r 0 * w = pairToKex p q := by
    intro w
    obtain ⟨⟨a1, ⟨s1, hs1⟩⟩, hre⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) w.re
    obtain ⟨⟨a2, ⟨s2, hs2⟩⟩, him⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) w.im
    have hs10 : s1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs1
    have hs20 : s2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs2
    have h1 : w.re * algebraMap A0 K0 s1 = algebraMap A0 K0 a1 := by
      rw [← hre]; exact IsLocalization.mk'_spec K0 a1 ⟨s1, hs1⟩
    have h2 : w.im * algebraMap A0 K0 s2 = algebraMap A0 K0 a2 := by
      rw [← him]; exact IsLocalization.mk'_spec K0 a2 ⟨s2, hs2⟩
    refine ⟨s1 * s2, a1 * s2, a2 * s1, mul_ne_zero hs10 hs20, ?_⟩
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]
      dsimp only [pairToKex]
      simp only [map_mul, map_zero, mul_zero, zero_mul, add_zero]
      calc algebraMap A0 K0 s1 * algebraMap A0 K0 s2 * w.re
          = (w.re * algebraMap A0 K0 s1) * algebraMap A0 K0 s2 := by ring
        _ = algebraMap A0 K0 a1 * algebraMap A0 K0 s2 := by rw [h1]
    · rw [QuadraticAlgebra.im_mul]
      dsimp only [pairToKex]
      simp only [map_mul, map_zero, zero_mul, add_zero]
      calc algebraMap A0 K0 s1 * algebraMap A0 K0 s2 * w.im
          = (w.im * algebraMap A0 K0 s2) * algebraMap A0 K0 s1 := by ring
        _ = algebraMap A0 K0 a2 * algebraMap A0 K0 s1 := by rw [h2]
  obtain ⟨r0, p0, q0, hr0, hu0⟩ := hclear u0
  obtain ⟨r1, p1, q1, hr1, hu1⟩ := hclear u1
  obtain ⟨r2, p2, q2, hr2, hu2⟩ := hclear u2
  let r : A0 := r0 * r1 * r2
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr1) hr2
  let rK : K_ex := pairToKex r 0
  have hrK_ne : rK ≠ 0 := by
    intro h
    have hre : algebraMap A0 K0 r = 0 := congrArg QuadraticAlgebra.re h
    exact hr (IsFractionRing.injective A0 K0 (hre.trans (map_zero _).symm))
  have hru0 : rK * u0 = pairToKex (r1 * r2 * p0) (r1 * r2 * q0) := by
    have hmul : rK = pairToKex (r1 * r2) 0 * pairToKex r0 0 := by
      rw [pairToKex_mul]; simp [rK, r]; ring_nf
    rw [hmul, mul_assoc, hu0, pairToKex_mul]; simp
  have hru1 : rK * u1 = pairToKex (r0 * r2 * p1) (r0 * r2 * q1) := by
    have hmul : rK = pairToKex (r0 * r2) 0 * pairToKex r1 0 := by
      rw [pairToKex_mul]; simp [rK, r]; ring_nf
    rw [hmul, mul_assoc, hu1, pairToKex_mul]; simp
  have hru2 : rK * u2 = pairToKex (r0 * r1 * p2) (r0 * r1 * q2) := by
    have hmul : rK = pairToKex (r0 * r1) 0 * pairToKex r2 0 := by
      rw [pairToKex_mul]; simp [rK, r]
    rw [hmul, mul_assoc, hu2, pairToKex_mul]; simp
  obtain ⟨Dr, hDr⟩ := exists_A0Bounded r
  obtain ⟨Dp0, hDp0⟩ := exists_A0Bounded (r1 * r2 * p0)
  obtain ⟨Dq0, hDq0⟩ := exists_A0Bounded (r1 * r2 * q0)
  obtain ⟨Dp1, hDp1⟩ := exists_A0Bounded (r0 * r2 * p1)
  obtain ⟨Dq1, hDq1⟩ := exists_A0Bounded (r0 * r2 * q1)
  obtain ⟨Dp2, hDp2⟩ := exists_A0Bounded (r0 * r1 * p2)
  obtain ⟨Dq2, hDq2⟩ := exists_A0Bounded (r0 * r1 * q2)
  let D : ℕ := max Dr (max Dp0 (max Dq0 (max Dp1 (max Dq1 (max Dp2 Dq2)))))
  have hb_rK : KexBounded D rK :=
    ⟨r, 0, A0Bounded_mono (by omega) hDr, A0Bounded_zero D, rfl⟩
  have hb_u0 : KexBounded D (rK * u0) :=
    ⟨_, _, A0Bounded_mono (by omega) hDp0, A0Bounded_mono (by omega) hDq0, hru0⟩
  have hb_u1 : KexBounded D (rK * u1) :=
    ⟨_, _, A0Bounded_mono (by omega) hDp1, A0Bounded_mono (by omega) hDq1, hru1⟩
  have hb_u2 : KexBounded D (rK * u2) :=
    ⟨_, _, A0Bounded_mono (by omega) hDp2, A0Bounded_mono (by omega) hDq2, hru2⟩
  let N : ℕ := 40 * (D + 4) ^ 2
  let M : ℕ := 3 * N * (D + 4) + 12
  let I := Fin (N + 1) × Fin (N + 1) × Fin (N + 1)
  let J := Bool × Fin (M + 1) × Fin (M + 1)
  -- For each triple t = (a, b, c) ∈ I, rK^(3N) * u0^a * u1^b * u2^c is KexBounded M
  have hvec : ∀ t : I, KexBounded M (rK ^ (3 * N) * u0 ^ t.1.1 * u1 ^ t.2.1.1 * u2 ^ t.2.2.1) := by
    intro ⟨a, b, c⟩
    have hsum : a.1 + b.1 + c.1 ≤ 3 * N := by omega
    have hfac : rK ^ (3 * N) * u0 ^ a.1 * u1 ^ b.1 * u2 ^ c.1 =
        (rK * u0) ^ a.1 * (rK * u1) ^ b.1 * (rK * u2) ^ c.1 * rK ^ (3 * N - (a.1 + b.1 + c.1)) := by
      rw [mul_pow, mul_pow, mul_pow]
      have hpow : rK ^ a.1 * rK ^ b.1 * rK ^ c.1 * rK ^ (3 * N - (a.1 + b.1 + c.1)) = rK ^ (3 * N) := by
        rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hsum]
      calc rK ^ (3 * N) * u0 ^ a.1 * u1 ^ b.1 * u2 ^ c.1
          = (rK ^ a.1 * rK ^ b.1 * rK ^ c.1 * rK ^ (3 * N - (a.1 + b.1 + c.1))) *
              u0 ^ a.1 * u1 ^ b.1 * u2 ^ c.1 := by rw [hpow]
        _ = rK ^ a.1 * u0 ^ a.1 * (rK ^ b.1 * u1 ^ b.1) * (rK ^ c.1 * u2 ^ c.1) *
              rK ^ (3 * N - (a.1 + b.1 + c.1)) := by ring
    rw [hfac]
    have h1 := KexBounded_mul (KexBounded_pow hb_u0 a.1) (KexBounded_pow hb_u1 b.1)
    have h2 := KexBounded_mul h1 (KexBounded_pow hb_u2 c.1)
    have h3 := KexBounded_mul h2 (KexBounded_pow hb_rK (3 * N - (a.1 + b.1 + c.1)))
    obtain ⟨p, q, hp, hq, heq⟩ := h3
    have hle : a.1 * (D + 4) + b.1 * (D + 4) + 4 + c.1 * (D + 4) + 4 +
        (3 * N - (a.1 + b.1 + c.1)) * (D + 4) + 4 ≤ M := by
      have hdist : a.1 * (D + 4) + b.1 * (D + 4) + c.1 * (D + 4) +
          (3 * N - (a.1 + b.1 + c.1)) * (D + 4) = 3 * N * (D + 4) := by
        rw [← add_mul, ← add_mul, ← add_mul, Nat.add_sub_of_le hsum]
      dsimp only [M]
      omega
    exact ⟨p, q, A0Bounded_mono hle hp, A0Bounded_mono hle hq, heq⟩
  let P : I → A0 := fun t => (hvec t).choose
  let Q : I → A0 := fun t => (hvec t).choose_spec.choose
  have hP_bd : ∀ t, A0Bounded M (P t) := fun t => (hvec t).choose_spec.choose_spec.1
  have hQ_bd : ∀ t, A0Bounded M (Q t) := fun t => (hvec t).choose_spec.choose_spec.2.1
  have hPQ_eq : ∀ t, rK ^ (3 * N) * u0 ^ t.1.1 * u1 ^ t.2.1.1 * u2 ^ t.2.2.1 = pairToKex (P t) (Q t) :=
    fun t => (hvec t).choose_spec.choose_spec.2.2
  -- Define k3-linear map L : (I → k3) →ₗ[k3] (J → k3)
  let L : (I → k3) →ₗ[k3] (J → k3) :=
    { toFun := fun c ⟨flag, i, j⟩ =>
        let e : Fin 2 →₀ ℕ := Finsupp.single 0 i.1 + Finsupp.single 1 j.1
        ∑ t : I, c t * MvPolynomial.coeff e (if flag then Q t else P t)
      map_add' := fun c₁ c₂ => by
        ext ⟨flag, i, j⟩
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext ⟨flag, i, j⟩
        simp [mul_assoc, Finset.mul_sum] }
  have hcard_lt : Fintype.card J < Fintype.card I := by
    simp only [I, J, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    set E := D + 4
    have hE : 4 ≤ E := by omega
    have hE3 : 64 ≤ E ^ 3 := by
      have hE2 : 16 ≤ E * E := by nlinarith
      calc 64 = 4 * 16 := by norm_num
        _ ≤ E * (E * E) := Nat.mul_le_mul hE hE2
        _ = E ^ 3 := by ring
    have hM1 : M + 1 ≤ 121 * E ^ 3 := by
      change 3 * (40 * E ^ 2) * E + 12 + 1 ≤ 121 * E ^ 3
      have : 3 * (40 * E ^ 2) * E = 120 * E ^ 3 := by ring
      omega
    have hRHS : 2 * ((M + 1) * (M + 1)) ≤ 29282 * (E ^ 3 * E ^ 3) := by
      calc 2 * ((M + 1) * (M + 1))
          ≤ 2 * ((121 * E ^ 3) * (121 * E ^ 3)) := by gcongr
        _ = 29282 * (E ^ 3 * E ^ 3) := by ring
    have hN_lt : 40 * E ^ 2 < N + 1 := by change 40 * E ^ 2 < 40 * E ^ 2 + 1; omega
    have hLHS : 64000 * (E ^ 3 * E ^ 3) < (N + 1) * ((N + 1) * (N + 1)) := by
      have h1 : 40 * E ^ 2 * (40 * E ^ 2) < (N + 1) * (N + 1) :=
        Nat.mul_lt_mul'' hN_lt hN_lt
      have h2 : 40 * E ^ 2 * (40 * E ^ 2 * (40 * E ^ 2)) < (N + 1) * ((N + 1) * (N + 1)) :=
        Nat.mul_lt_mul'' hN_lt h1
      calc 64000 * (E ^ 3 * E ^ 3)
          = 40 * E ^ 2 * (40 * E ^ 2 * (40 * E ^ 2)) := by ring
        _ < (N + 1) * ((N + 1) * (N + 1)) := h2
    have hmid : 29282 * (E ^ 3 * E ^ 3) ≤ 64000 * (E ^ 3 * E ^ 3) :=
      Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    omega
  obtain ⟨c₁, c₂, hLc, hc_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let c : I → k3 := c₁ - c₂
  have hc_nz : c ≠ 0 := sub_ne_zero.mpr hc_ne
  have hL0 : L c = 0 := by rw [map_sub, hLc, sub_self]
  -- Deduce ∑ t, C (c t) * P t = 0 and ∑ t, C (c t) * Q t = 0
  have hsumP : ∑ t : I, MvPolynomial.C (c t) * P t = 0 := by
    ext e
    rw [MvPolynomial.coeff_zero]
    have hsum_c : MvPolynomial.coeff e (∑ t : I, MvPolynomial.C (c t) * P t) =
        ∑ t : I, c t * MvPolynomial.coeff e (P t) := by
      rw [show MvPolynomial.coeff e (∑ t : I, MvPolynomial.C (c t) * P t) =
          ∑ t : I, MvPolynomial.coeff e (MvPolynomial.C (c t) * P t) from
          map_sum (MvPolynomial.lcoeff k3 e) _ _]
      apply Finset.sum_congr rfl
      intro t _
      rw [MvPolynomial.coeff_C_mul]
    rw [hsum_c]
    by_cases hbd : e 0 ≤ M ∧ e 1 ≤ M
    · have heq : e = Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) := by
        ext i; fin_cases i <;> simp
      have h0 := congrFun hL0 ⟨false, ⟨e 0, Nat.lt_succ_of_le hbd.1⟩, ⟨e 1, Nat.lt_succ_of_le hbd.2⟩⟩
      simpa [L, ← heq] using h0
    · apply Finset.sum_eq_zero
      intro t _
      have hcz : MvPolynomial.coeff e (P t) = 0 := by
        by_contra hne
        exact hbd (hP_bd t e hne)
      rw [hcz, mul_zero]
  have hsumQ : ∑ t : I, MvPolynomial.C (c t) * Q t = 0 := by
    ext e
    rw [MvPolynomial.coeff_zero]
    have hsum_c : MvPolynomial.coeff e (∑ t : I, MvPolynomial.C (c t) * Q t) =
        ∑ t : I, c t * MvPolynomial.coeff e (Q t) := by
      rw [show MvPolynomial.coeff e (∑ t : I, MvPolynomial.C (c t) * Q t) =
          ∑ t : I, MvPolynomial.coeff e (MvPolynomial.C (c t) * Q t) from
          map_sum (MvPolynomial.lcoeff k3 e) _ _]
      apply Finset.sum_congr rfl
      intro t _
      rw [MvPolynomial.coeff_C_mul]
    rw [hsum_c]
    by_cases hbd : e 0 ≤ M ∧ e 1 ≤ M
    · have heq : e = Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) := by
        ext i; fin_cases i <;> simp
      have h0 := congrFun hL0 ⟨true, ⟨e 0, Nat.lt_succ_of_le hbd.1⟩, ⟨e 1, Nat.lt_succ_of_le hbd.2⟩⟩
      simpa [L, ← heq] using h0
    · apply Finset.sum_eq_zero
      intro t _
      have hcz : MvPolynomial.coeff e (Q t) = 0 := by
        by_contra hne
        exact hbd (hQ_bd t e hne)
      rw [hcz, mul_zero]
  -- Build nonzero polynomial F ∈ MvPolynomial (Fin s) k3 with g F = 0
  let expOf : I → (Fin s →₀ ℕ) := fun t =>
    Finsupp.single i0 t.1.1 + Finsupp.single i1 t.2.1.1 + Finsupp.single i2 t.2.2.1
  have hexp_inj : Function.Injective expOf := by
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    have ha : a1.1 = a2.1 := by
      have := DFunLike.congr_fun heq i0
      simpa [expOf, h01, h02, h01.symm, h02.symm] using this
    have hb : b1.1 = b2.1 := by
      have := DFunLike.congr_fun heq i1
      simpa [expOf, h01, h12, h01.symm, h12.symm] using this
    have hc : c1.1 = c2.1 := by
      have := DFunLike.congr_fun heq i2
      simpa [expOf, h02, h12, h02.symm, h12.symm] using this
    exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))
  let F : MvPolynomial (Fin s) k3 := ∑ t : I, MvPolynomial.monomial (expOf t) (c t)
  have hF_ne : F ≠ 0 := by
    have hex : ∃ t : I, c t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_nz (funext hall)
    obtain ⟨t0, ht0⟩ := hex
    intro hF0
    have hcoeff := congrArg (MvPolynomial.coeff (expOf t0)) hF0
    rw [MvPolynomial.coeff_zero] at hcoeff
    have hsum_c : MvPolynomial.coeff (expOf t0) F =
        ∑ t : I, MvPolynomial.coeff (expOf t0) (MvPolynomial.monomial (expOf t) (c t)) :=
      map_sum (MvPolynomial.lcoeff k3 (expOf t0)) _ _
    rw [hsum_c, Finset.sum_eq_single t0] at hcoeff
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff
      exact ht0 hcoeff
    · intro t _ hne
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (hexp_inj h))]
    · intro hnm; exact absurd (Finset.mem_univ t0) hnm
  have hgC : ∀ a : k3, g (MvPolynomial.C a) = pairToKex (MvPolynomial.C a) 0 := by
    let φ₁ : k3 →+* K_ex := g.comp MvPolynomial.C
    let φ₂ : k3 →+* K_ex :=
      ((algebraMap K0 K_ex).comp ((algebraMap A0 K0).comp MvPolynomial.C))
    have heq : φ₁ = φ₂ := zmod3_ringHom_eq φ₁ φ₂
    intro a
    have ha : g (MvPolynomial.C a) = ⟨algebraMap A0 K0 (MvPolynomial.C a), 0⟩ :=
      RingHom.congr_fun heq a
    rw [ha]
    apply QuadraticAlgebra.ext <;> simp [pairToKex]
  have hgF : rK ^ (3 * N) * g F = 0 := by
    have hg_term : ∀ t : I,
        rK ^ (3 * N) * g (MvPolynomial.monomial (expOf t) (c t)) =
        pairToKex (MvPolynomial.C (c t) * P t) (MvPolynomial.C (c t) * Q t) := by
      intro t
      rw [MvPolynomial.monomial_eq, map_mul, hgC, Finsupp.prod_add_index', Finsupp.prod_add_index']
      · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow]
        change rK ^ (3 * N) * (pairToKex (MvPolynomial.C (c t)) 0 *
          (u0 ^ t.1.1 * u1 ^ t.2.1.1 * u2 ^ t.2.2.1)) = _
        calc rK ^ (3 * N) * (pairToKex (MvPolynomial.C (c t)) 0 *
              (u0 ^ t.1.1 * u1 ^ t.2.1.1 * u2 ^ t.2.2.1))
            = pairToKex (MvPolynomial.C (c t)) 0 *
              (rK ^ (3 * N) * u0 ^ t.1.1 * u1 ^ t.2.1.1 * u2 ^ t.2.2.1) := by ring
          _ = pairToKex (MvPolynomial.C (c t)) 0 * pairToKex (P t) (Q t) := by rw [hPQ_eq]
          _ = pairToKex (MvPolynomial.C (c t) * P t) (MvPolynomial.C (c t) * Q t) :=
              pairToKex_C_mul _ _ _
      · intro _; exact pow_zero _
      · intro _ _ _; exact pow_add _ _ _
      · intro _; exact pow_zero _
      · intro _ _ _; exact pow_add _ _ _
    rw [show g F = ∑ t : I, g (MvPolynomial.monomial (expOf t) (c t)) from map_sum g _ _,
      Finset.mul_sum]
    have hsum_pair : ∑ t : I, rK ^ (3 * N) * g (MvPolynomial.monomial (expOf t) (c t)) =
        pairToKex (∑ t : I, MvPolynomial.C (c t) * P t) (∑ t : I, MvPolynomial.C (c t) * Q t) := by
      trans ∑ t : I, pairToKex (MvPolynomial.C (c t) * P t) (MvPolynomial.C (c t) * Q t)
      · exact Finset.sum_congr rfl fun t _ => hg_term t
      · have hgen : ∀ S : Finset I,
            ∑ t ∈ S, pairToKex (MvPolynomial.C (c t) * P t) (MvPolynomial.C (c t) * Q t) =
            pairToKex (∑ t ∈ S, MvPolynomial.C (c t) * P t) (∑ t ∈ S, MvPolynomial.C (c t) * Q t) := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp [pairToKex_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, pairToKex_add]
        exact hgen Finset.univ
    rw [hsum_pair, hsumP, hsumQ, pairToKex_zero]
  have hgF0 : g F = 0 := (mul_eq_zero.mp hgF).resolve_left (pow_ne_zero (3 * N) hrK_ne)
  exact hF_ne (hg (hgF0.trans (map_zero g).symm))

/-! ### Part 3A.2: No integral splitting of `zK / (xK * yK)` in `K_ex` -/

noncomputable def xK : K_ex := R_ex_to_K_ex ⟨xA, 0⟩
noncomputable def yK : K_ex := R_ex_to_K_ex ⟨yA, 0⟩
noncomputable def zK : K_ex := R_ex_to_K_ex ⟨0, 1⟩

private noncomputable def u0K : K0 := algebraMap A0 K0 y0 / algebraMap A0 K0 x0

noncomputable def uK : K_ex := ⟨u0K, 0⟩
noncomputable def vK : K_ex := ⟨u0K⁻¹, 0⟩

noncomputable def R_U : Subring K_ex := Subring.closure (Set.range R_ex_to_K_ex ∪ {uK})
noncomputable def R_V : Subring K_ex := Subring.closure (Set.range R_ex_to_K_ex ∪ {vK})

private noncomputable def ev_x0 : A0 →+* Polynomial k3 :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial k3) else Polynomial.X)).toRingHom

private lemma ev_x0_C (c : k3) : ev_x0 (MvPolynomial.C c) = Polynomial.C c := by
  simp [ev_x0]

private lemma ev_x0_x0 : ev_x0 x0 = 0 := by simp [ev_x0, x0]
private lemma ev_x0_y0 : ev_x0 y0 = Polynomial.X := by simp [ev_x0, y0]

private noncomputable def M0 : Submonoid A0 :=
  Submonoid.comap ev_x0 (IsUnit.submonoid (Polynomial k3))

private lemma M0_le_nonZeroDivisors : M0 ≤ nonZeroDivisors A0 := by
  intro f hf
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  have hu : IsUnit (ev_x0 f) := hf
  rw [h0, map_zero] at hu
  exact not_isUnit_zero hu

private noncomputable def dU0 : A0 := -(1 + y0 ^ 4)

private lemma dU0_squarefree : Squarefree dU0 := by
  intro p ⟨q, hpq⟩
  -- View A0 as Polynomial (MvPolynomial (Fin 1) k3) via finSuccEquiv
  let e := MvPolynomial.finSuccEquiv k3 1
  have hey0 : e y0 = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    change MvPolynomial.finSuccEquiv k3 1 (MvPolynomial.X (Fin.succ 0)) = _
    exact MvPolynomial.finSuccEquiv_X_succ
  have hedU0 : e dU0 = Polynomial.C (-(1 + MvPolynomial.X (0 : Fin 1) ^ 4)) := by
    simp [dU0, hey0]
  have hdU0_ne : dU0 ≠ 0 := by
    intro h
    have h1 := congrArg ev_x0 h
    rw [map_zero] at h1
    have h2 : ev_x0 dU0 = -(1 + Polynomial.X ^ 4) := by simp [dU0, ev_x0_y0]
    rw [h2] at h1
    have hc := congrArg (fun g : Polynomial k3 => g.coeff 0) h1
    simp at hc
  have hp_ne : p ≠ 0 := fun h => hdU0_ne (by rw [hpq, h]; ring)
  have hq_ne : q ≠ 0 := fun h => hdU0_ne (by rw [hpq, h]; ring)
  have hep_ne : e p ≠ 0 := fun h => hp_ne (e.injective (h.trans (map_zero e).symm))
  have heq_ne : e q ≠ 0 := fun h => hq_ne (e.injective (h.trans (map_zero e).symm))
  have hdeg0 : (e p).natDegree = 0 := by
    have h1 := congrArg (fun f => (e f).natDegree) hpq
    rw [hedU0, Polynomial.natDegree_C, map_mul, map_mul,
      Polynomial.natDegree_mul (mul_ne_zero hep_ne hep_ne) heq_ne,
      Polynomial.natDegree_mul hep_ne hep_ne] at h1
    omega
  -- So e p = Polynomial.C p1 for some p1 : MvPolynomial (Fin 1) k3
  have hepC : e p = Polynomial.C ((e p).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  -- Apply ev_x0 to hpq and use derivative in Polynomial k3
  have hev_eq : -(1 + Polynomial.X ^ 4) = ev_x0 p * ev_x0 p * ev_x0 q := by
    have h1 := congrArg ev_x0 hpq
    simpa [dU0, ev_x0_y0, map_mul] using h1
  have hderiv : -(Polynomial.X ^ 3 : Polynomial k3) =
      ev_x0 p * (2 * (ev_x0 p).derivative * ev_x0 q + ev_x0 p * (ev_x0 q).derivative) := by
    have hd := congrArg Polynomial.derivative hev_eq
    have h3 : (3 : Polynomial k3) = 0 := by
      rw [← map_ofNat Polynomial.C 3, show (3 : k3) = 0 by decide, map_zero]
    have hlhs : Polynomial.derivative (-(1 + Polynomial.X ^ 4 : Polynomial k3)) =
        -(Polynomial.X ^ 3 : Polynomial k3) := by
      rw [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_one,
        zero_add, Polynomial.derivative_X_pow, show ((4 : ℕ) : k3) = 1 by decide, map_one, one_mul]
    rw [hlhs, Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    linear_combination hd
  have hpdvd1 : ev_x0 p ∣ 1 := by
    have hd1 : ev_x0 p ∣ 1 + Polynomial.X ^ 4 :=
      ⟨-(ev_x0 p * ev_x0 q), by linear_combination -hev_eq⟩
    have hd2 : ev_x0 p ∣ Polynomial.X ^ 3 :=
      ⟨-(2 * (ev_x0 p).derivative * ev_x0 q + ev_x0 p * (ev_x0 q).derivative), by
        linear_combination -hderiv⟩
    have hcomb : (1 : Polynomial k3) = (1 + Polynomial.X ^ 4) - Polynomial.X * Polynomial.X ^ 3 := by
      ring
    rw [hcomb]
    exact dvd_sub hd1 (dvd_mul_of_dvd_right hd2 Polynomial.X)
  have hu_ev : IsUnit (ev_x0 p) := isUnit_of_dvd_one hpdvd1
  -- Recover IsUnit p from hepC and hu_ev: e1 (p1) = ev_x0 p where e1 : MvPolynomial (Fin 1) k3 ≃+* Polynomial k3
  let e1 : MvPolynomial (Fin 1) k3 ≃+* Polynomial k3 :=
    { toFun := (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom
      invFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
      left_inv := fun f => by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg =>
          change Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
              ((MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom (f + g)) = f + g
          rw [map_add, map_add, hf, hg]
        | mul_X f i hf =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          change Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
              ((MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom (f * MvPolynomial.X 0)) =
            f * MvPolynomial.X 0
          rw [map_mul, map_mul, hf]
          simp
      right_inv := fun g => by
        induction g using Polynomial.induction_on' with
        | add f g hf hg =>
          change (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom
              (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) (f + g)) = f + g
          rw [map_add, map_add, hf, hg]
        | monomial n c =>
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
      map_mul' := fun _ _ => map_mul _ _ _
      map_add' := fun _ _ => map_add _ _ _ }
  have hcomp : ∀ f1 : MvPolynomial (Fin 1) k3, ev_x0 (e.symm (Polynomial.C f1)) = e1 f1 := by
    intro f1
    induction f1 using MvPolynomial.induction_on with
    | C c =>
      have : e.symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using (e.commutes c).symm
      rw [this, ev_x0_C]; simp [e1]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hX : e.symm (Polynomial.C (MvPolynomial.X 0)) = y0 := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply, hey0]
      rw [Polynomial.C_mul, map_mul, map_mul, ha, hX, ev_x0_y0, map_mul]
      simp [e1]
  have hp_eq : p = e.symm (Polynomial.C ((e p).coeff 0)) := by
    apply e.injective; rw [AlgEquiv.apply_symm_apply]; exact hepC
  rw [hp_eq, hcomp] at hu_ev
  have hu1 : IsUnit ((e p).coeff 0) := by
    obtain ⟨u, hu⟩ := hu_ev
    refine isUnit_iff_exists_inv.mpr ⟨e1.symm u.inv, ?_⟩
    apply e1.injective
    rw [map_mul, map_one, ← hu, RingEquiv.apply_symm_apply, u.val_inv]
  have huC : IsUnit (e p) := by
    rw [hepC]; exact hu1.map Polynomial.C
  obtain ⟨u, hu⟩ := huC
  refine isUnit_iff_exists_inv.mpr ⟨e.symm u.inv, ?_⟩
  apply e.injective
  rw [map_mul, map_one, ← hu, AlgEquiv.apply_symm_apply, u.val_inv]

private noncomputable def endU : A0 →+* A0 :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![x0, x0 * y0]

private lemma endU_C (c : k3) : endU (MvPolynomial.C c) = MvPolynomial.C c := by simp [endU]
private lemma endU_x0 : endU x0 = x0 := by simp [endU, x0]
private lemma endU_y0 : endU y0 = x0 * y0 := by simp [endU, y0]

private lemma endU_d0 : endU d0 = x0 ^ 4 * dU0 := by
  simp only [d0, dU0, map_neg, map_add, map_pow, endU_x0, endU_y0]
  ring

private lemma ev_x0_comp_endU : ev_x0.comp endU = Polynomial.C.comp eval0 := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [endU_C, ev_x0_C, eval0]
  · intro i
    fin_cases i
    · change ev_x0 (endU x0) = Polynomial.C (eval0 x0)
      rw [endU_x0, ev_x0_x0]; simp [eval0, x0]
    · change ev_x0 (endU y0) = Polynomial.C (eval0 y0)
      rw [endU_y0, map_mul, ev_x0_x0, zero_mul]; simp [eval0, y0]

private lemma endU_injective : Function.Injective endU := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let shift : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun e =>
    Finsupp.single 0 (e 0 + e 1) + Finsupp.single 1 (e 1)
  have hshift_inj : Function.Injective shift := by
    intro e₁ e₂ heq
    have h1 : e₁ 1 = e₂ 1 := by
      have := DFunLike.congr_fun heq 1
      simpa [shift] using this
    have h01 : e₁ 0 + e₁ 1 = e₂ 0 + e₂ 1 := by
      have := DFunLike.congr_fun heq 0
      simpa [shift] using this
    ext i; fin_cases i
    · dsimp; omega
    · exact h1
  have hend_eq : endU f = ∑ e ∈ f.support, MvPolynomial.monomial (shift e) (f.coeff e) := by
    nth_rw 1 [MvPolynomial.as_sum f]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [MvPolynomial.monomial_eq, map_mul, endU_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
    change MvPolynomial.C (f.coeff e) * (endU x0 ^ e 0 * endU y0 ^ e 1) = _
    rw [endU_x0, endU_y0, mul_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index']
    · simp only [Finsupp.prod_single_index, pow_zero]
      change MvPolynomial.C (f.coeff e) * (x0 ^ e 0 * (x0 ^ e 1 * y0 ^ e 1)) =
        MvPolynomial.C (f.coeff e) * (x0 ^ (e 0 + e 1) * y0 ^ e 1)
      rw [pow_add]; ring
    · intro _; exact pow_zero _
    · intro _ _ _; exact pow_add _ _ _
  ext e
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hmem : e ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have h0 := congrArg (MvPolynomial.coeff (shift e)) hf
  rw [MvPolynomial.coeff_zero, hend_eq] at h0
  have hsum_c : MvPolynomial.coeff (shift e)
      (∑ d ∈ f.support, MvPolynomial.monomial (shift d) (f.coeff d)) =
      ∑ d ∈ f.support, MvPolynomial.coeff (shift e) (MvPolynomial.monomial (shift d) (f.coeff d)) :=
    map_sum (MvPolynomial.lcoeff k3 (shift e)) _ _
  rw [hsum_c, Finset.sum_eq_single e] at h0
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at h0
    exact hne h0
  · intro d _ hd
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hd (hshift_inj h))]
  · intro hnm; exact absurd hmem hnm

private lemma x0K_ne : algebraMap A0 K0 x0 ≠ 0 :=
  IsFractionRing.to_map_eq_zero_iff.not.mpr (MvPolynomial.X_ne_zero 0)

private lemma y0K_ne : algebraMap A0 K0 y0 ≠ 0 :=
  IsFractionRing.to_map_eq_zero_iff.not.mpr (MvPolynomial.X_ne_zero 1)

private noncomputable def σ_U : A0 →+* K0 :=
  MvPolynomial.eval₂Hom ((algebraMap A0 K0).comp MvPolynomial.C) ![algebraMap A0 K0 x0, u0K]

private lemma σ_U_C (c : k3) : σ_U (MvPolynomial.C c) = algebraMap A0 K0 (MvPolynomial.C c) := by
  simp [σ_U]
private lemma σ_U_x0 : σ_U x0 = algebraMap A0 K0 x0 := by simp [σ_U, x0]
private lemma σ_U_y0 : σ_U y0 = u0K := by simp [σ_U, y0]

private noncomputable def endU_K : K0 →+* K0 :=
  IsFractionRing.lift (g := (algebraMap A0 K0).comp endU)
    ((IsFractionRing.injective A0 K0).comp endU_injective)

private lemma endU_K_algebraMap (f : A0) :
    endU_K (algebraMap A0 K0 f) = algebraMap A0 K0 (endU f) :=
  IsFractionRing.lift_algebraMap _ f

private lemma endU_K_comp_σ_U : endU_K.comp σ_U = algebraMap A0 K0 := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change endU_K (σ_U (MvPolynomial.C c)) = algebraMap A0 K0 (MvPolynomial.C c)
    rw [σ_U_C, endU_K_algebraMap, endU_C]
  · intro i
    fin_cases i
    · change endU_K (σ_U x0) = algebraMap A0 K0 x0
      rw [σ_U_x0, endU_K_algebraMap, endU_x0]
    · change endU_K (σ_U y0) = algebraMap A0 K0 y0
      rw [σ_U_y0, u0K, map_div₀, endU_K_algebraMap, endU_K_algebraMap, endU_x0, endU_y0,
        map_mul, mul_div_cancel_left₀ _ x0K_ne]

private lemma σ_U_comp_endU : σ_U.comp endU = algebraMap A0 K0 := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change σ_U (endU (MvPolynomial.C c)) = algebraMap A0 K0 (MvPolynomial.C c)
    rw [endU_C, σ_U_C]
  · intro i
    fin_cases i
    · change σ_U (endU x0) = algebraMap A0 K0 x0
      rw [endU_x0, σ_U_x0]
    · change σ_U (endU y0) = algebraMap A0 K0 y0
      rw [endU_y0, map_mul, σ_U_x0, σ_U_y0, u0K, mul_div_cancel₀ _ x0K_ne]

private lemma σ_U_injective : Function.Injective σ_U := fun a b hab => by
  have h : Function.Injective (endU_K.comp σ_U) := by
    rw [endU_K_comp_σ_U]; exact IsFractionRing.injective A0 K0
  exact h (by change endU_K (σ_U a) = endU_K (σ_U b); rw [hab])

private noncomputable def Φ_U_hom : K0 →+* K0 :=
  IsFractionRing.lift (g := σ_U) σ_U_injective

private lemma Φ_U_hom_algebraMap (f : A0) : Φ_U_hom (algebraMap A0 K0 f) = σ_U f :=
  IsFractionRing.lift_algebraMap _ f

private lemma endU_K_comp_Φ_U_hom : endU_K.comp Φ_U_hom = RingHom.id K0 :=
  IsLocalization.ringHom_ext (nonZeroDivisors A0) (by
    apply RingHom.ext; intro f
    change endU_K (Φ_U_hom (algebraMap A0 K0 f)) = algebraMap A0 K0 f
    rw [Φ_U_hom_algebraMap]
    exact RingHom.congr_fun endU_K_comp_σ_U f)

private lemma Φ_U_hom_comp_endU_K : Φ_U_hom.comp endU_K = RingHom.id K0 :=
  IsLocalization.ringHom_ext (nonZeroDivisors A0) (by
    apply RingHom.ext; intro f
    change Φ_U_hom (endU_K (algebraMap A0 K0 f)) = algebraMap A0 K0 f
    rw [endU_K_algebraMap, Φ_U_hom_algebraMap]
    exact RingHom.congr_fun σ_U_comp_endU f)

private noncomputable def Φ_U : K0 ≃+* K0 where
  toFun := Φ_U_hom
  invFun := endU_K
  left_inv := RingHom.congr_fun endU_K_comp_Φ_U_hom
  right_inv := RingHom.congr_fun Φ_U_hom_comp_endU_K
  map_mul' := map_mul Φ_U_hom
  map_add' := map_add Φ_U_hom

private lemma Φ_U_algebraMap (f : A0) : Φ_U (algebraMap A0 K0 f) = σ_U f :=
  Φ_U_hom_algebraMap f

private lemma Φ_U_symm_algebraMap (f : A0) : Φ_U.symm (algebraMap A0 K0 f) = algebraMap A0 K0 (endU f) :=
  endU_K_algebraMap f

private lemma Φ_U_symm_σ_U (f : A0) : Φ_U.symm (σ_U f) = algebraMap A0 K0 f :=
  RingHom.congr_fun endU_K_comp_σ_U f

private lemma Φ_U_symm_u0K : Φ_U.symm u0K = algebraMap A0 K0 y0 := by
  rw [← σ_U_y0, Φ_U_symm_σ_U]

private lemma Φ_U_symm_d0 :
    Φ_U.symm (algebraMap A0 K0 d0) = algebraMap A0 K0 (x0 ^ 4) * algebraMap A0 K0 dU0 := by
  rw [Φ_U_symm_algebraMap, endU_d0, map_mul]

-- E0_ring = Localization M0 and quadratic extension R_E0 ↪ K_U
private abbrev E0_ring := Localization M0
private abbrev K_U := QuadraticAlgebra K0 (algebraMap A0 K0 dU0) 0
private abbrev R_E0 := QuadraticAlgebra E0_ring (algebraMap A0 E0_ring dU0) 0

private instance : IsDomain E0_ring :=
  IsLocalization.isDomain_localization M0_le_nonZeroDivisors

private noncomputable def E0_to_K0 : E0_ring →+* K0 :=
  IsLocalization.lift (M := M0) (g := algebraMap A0 K0) fun ⟨y, hy⟩ =>
    IsLocalization.map_units K0 ⟨y, M0_le_nonZeroDivisors hy⟩

private lemma E0_to_K0_algebraMap (f : A0) : E0_to_K0 (algebraMap A0 E0_ring f) = algebraMap A0 K0 f :=
  IsLocalization.lift_eq _ f

private lemma E0_to_K0_injective : Function.Injective E0_to_K0 := by
  intro a b hab
  obtain ⟨⟨a0, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M0 a
  obtain ⟨⟨b0, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M0 b
  have ha : E0_to_K0 (IsLocalization.mk' E0_ring a0 ⟨s, hs⟩) * algebraMap A0 K0 s = algebraMap A0 K0 a0 := by
    rw [← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
  have hb : E0_to_K0 (IsLocalization.mk' E0_ring b0 ⟨t, ht⟩) * algebraMap A0 K0 t = algebraMap A0 K0 b0 := by
    rw [← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
  have heq : algebraMap A0 K0 (a0 * t) = algebraMap A0 K0 (b0 * s) := by
    rw [map_mul, map_mul, ← ha, ← hb, hab]; ring
  have heq0 : t * a0 = s * b0 := by
    have h0 := IsFractionRing.injective A0 K0 heq
    linear_combination h0
  exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap A0 E0_ring) heq0)

private noncomputable def Ψ_U : K_ex ≃+* K_U where
  toFun w := ⟨Φ_U.symm w.re, algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm w.im⟩
  invFun w := ⟨Φ_U w.re, (algebraMap A0 K0 (x0 ^ 2))⁻¹ * Φ_U w.im⟩
  left_inv w := by
    apply QuadraticAlgebra.ext
    · simp
    · change (algebraMap A0 K0 (x0 ^ 2))⁻¹ * Φ_U (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm w.im) = w.im
      rw [map_mul, Φ_U_algebraMap, map_pow σ_U, σ_U_x0, ← map_pow (algebraMap A0 K0),
        RingEquiv.apply_symm_apply,
        inv_mul_cancel_left₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)))]
  right_inv w := by
    apply QuadraticAlgebra.ext
    · simp
    · change algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm ((algebraMap A0 K0 (x0 ^ 2))⁻¹ * Φ_U w.im) = w.im
      rw [map_mul, map_inv₀, Φ_U_symm_algebraMap, map_pow endU, endU_x0,
        RingEquiv.symm_apply_apply,
        mul_inv_cancel_left₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)))]
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]
      change Φ_U.symm (z.re * w.re + algebraMap A0 K0 d0 * z.im * w.im) =
        Φ_U.symm z.re * Φ_U.symm w.re +
        algebraMap A0 K0 dU0 * (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm z.im) *
          (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm w.im)
      rw [map_add, map_mul, map_mul, map_mul, Φ_U_symm_d0]
      have hx4 : algebraMap A0 K0 (x0 ^ 4) = algebraMap A0 K0 (x0 ^ 2) * algebraMap A0 K0 (x0 ^ 2) := by
        rw [← map_mul]; congr 1; ring
      rw [hx4]; ring
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul]
      change algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        Φ_U.symm z.re * (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm w.im) +
        (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm z.im) * Φ_U.symm w.re +
        0 * (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm z.im) *
          (algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm w.im)
      simp only [zero_mul, add_zero, map_add, map_mul]
      ring
  map_add' z w := by
    apply QuadraticAlgebra.ext <;> simp [map_add, mul_add]

private noncomputable def R_E0_to_K_U : R_E0 →+* K_U where
  toFun z := ⟨E0_to_K0 z.re, E0_to_K0 z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, E0_to_K0_algebraMap]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

private lemma integral_over_R_E0_mem (w : K_U)
    (hw : IsIntegral R_E0_to_K_U.range w) : w ∈ R_E0_to_K_U.range := by
  let : Algebra E0_ring K0 := E0_to_K0.toAlgebra
  have hE0_frac : IsFractionRing E0_ring K0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨z, hz⟩
      exact isUnit_iff_ne_zero.mpr fun h =>
        (mem_nonZeroDivisors_iff_ne_zero.mp hz) (E0_to_K0_injective (h.trans (map_zero _).symm))
    · intro y
      obtain ⟨⟨a0, ⟨s0, hs0⟩⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) y
      have hs0_ne : s0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs0
      refine ⟨(algebraMap A0 E0_ring a0, ⟨algebraMap A0 E0_ring s0,
        mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hs0_ne
          (IsLocalization.injective (M := M0) E0_ring M0_le_nonZeroDivisors
            (h.trans (map_zero _).symm))⟩), ?_⟩
      change y * E0_to_K0 (algebraMap A0 E0_ring s0) = E0_to_K0 (algebraMap A0 E0_ring a0)
      rw [E0_to_K0_algebraMap, E0_to_K0_algebraMap, ← hy]
      exact IsLocalization.mk'_spec K0 a0 ⟨s0, hs0⟩
    · intro a b hab
      exact ⟨1, by simpa using E0_to_K0_injective hab⟩
  have htower_E0 : IsScalarTower E0_ring K0 K_U := inferInstance
  let : Algebra E0_ring R_E0_to_K_U.range :=
    (R_E0_to_K_U.rangeRestrict.comp (algebraMap E0_ring R_E0)).toAlgebra
  have htower_R : IsScalarTower E0_ring R_E0_to_K_U.range K_U :=
    IsScalarTower.of_algebraMap_eq fun a => by
      apply QuadraticAlgebra.ext
      · rfl
      · change (0 : K0) = E0_to_K0 0; rw [map_zero]
  have hfin : Module.Finite E0_ring R_E0_to_K_U.range := by
    classical
    refine Module.Finite.of_fg_top ?_
    refine ⟨{1, R_E0_to_K_U.rangeRestrict QuadraticAlgebra.omega}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨_, ⟨⟨a, b⟩, rfl⟩⟩ _
    have hsplit : (⟨R_E0_to_K_U ⟨a, b⟩, ⟨⟨a, b⟩, rfl⟩⟩ : R_E0_to_K_U.range) =
        a • (1 : R_E0_to_K_U.range) + b • R_E0_to_K_U.rangeRestrict QuadraticAlgebra.omega := by
      apply Subtype.ext
      rw [Subring.coe_add, Algebra.smul_def, Algebra.smul_def, Subring.coe_mul, Subring.coe_mul,
        Subring.coe_one, mul_one]
      have halg : ∀ x : E0_ring, ((algebraMap E0_ring R_E0_to_K_U.range x : R_E0_to_K_U.range) : K_U) =
          ⟨E0_to_K0 x, 0⟩ := fun x => by
        apply QuadraticAlgebra.ext
        · rfl
        · change E0_to_K0 0 = 0; rw [map_zero]
      have hom : ((R_E0_to_K_U.rangeRestrict QuadraticAlgebra.omega : R_E0_to_K_U.range) : K_U) =
          ⟨0, 1⟩ := by
        apply QuadraticAlgebra.ext
        · change E0_to_K0 0 = 0; rw [map_zero]
        · change E0_to_K0 1 = 1; rw [map_one]
      rw [halg a, halg b, hom]
      apply QuadraticAlgebra.ext
      · change E0_to_K0 a = E0_to_K0 a + (E0_to_K0 b * 0 + algebraMap A0 K0 dU0 * 0 * 1); ring
      · change E0_to_K0 b = 0 + (E0_to_K0 b * 1 + 0 * 0 + 0 * 0 * 1); ring
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have : Algebra.IsIntegral E0_ring R_E0_to_K_U.range := Algebra.IsIntegral.of_finite _ _
  have hwE : IsIntegral E0_ring w := isIntegral_trans _ hw
  let conj : K_U →ₐ[E0_ring] K_U :=
    { toFun := star
      map_one' := star_one _
      map_mul' := fun x y => by rw [star_mul, mul_comm]
      map_zero' := star_zero _
      map_add' := star_add
      commutes' := fun a => by
        apply QuadraticAlgebra.ext
        · change E0_to_K0 a + 0 * 0 = E0_to_K0 a; simp
        · change -(0 : K0) = 0; simp }
  have hstar : IsIntegral E0_ring (star w) := by
    obtain ⟨p, hp_mon, hp_eval⟩ := hwE
    refine ⟨p, hp_mon, ?_⟩
    have hcomp : algebraMap E0_ring K_U = conj.toRingHom.comp (algebraMap E0_ring K_U) := by
      apply RingHom.ext; intro x; exact (conj.commutes x).symm
    have hval : Polynomial.eval₂ (algebraMap E0_ring K_U) (star w) p =
        conj.toRingHom (Polynomial.eval₂ (algebraMap E0_ring K_U) w p) := by
      nth_rw 1 [hcomp]
      exact (Polynomial.hom_eval₂ p (algebraMap E0_ring K_U) conj.toRingHom w).symm
    rw [hval, hp_eval, map_zero]
  have htrace : IsIntegral E0_ring (w + star w) := hwE.add hstar
  have h2re : IsIntegral E0_ring (2 * w.re) := by
    obtain ⟨p, hp_mon, hp_eval⟩ := htrace
    refine ⟨p, hp_mon, ?_⟩
    have hre_eq : w + star w = algebraMap K0 K_U (2 * w.re) := by
      apply QuadraticAlgebra.ext
      · change w.re + (w.re + 0 * w.im) = 2 * w.re; ring
      · change w.im + -w.im = 0; ring
    rw [hre_eq] at hp_eval
    have hmap : Polynomial.eval₂ (algebraMap E0_ring K_U) (algebraMap K0 K_U (2 * w.re)) p =
        algebraMap K0 K_U (Polynomial.eval₂ (algebraMap E0_ring K0) (2 * w.re) p) := by
      rw [Polynomial.hom_eval₂]; congr 1
    rw [hmap] at hp_eval
    have hinj : Function.Injective (algebraMap K0 K_U) := fun x y h => by
      simpa using congrArg QuadraticAlgebra.re h
    exact hinj (hp_eval.trans (map_zero _).symm)
  have hE0_ic : IsIntegrallyClosed E0_ring :=
    isIntegrallyClosed_of_isLocalization (M := M0) (S := E0_ring) M0_le_nonZeroDivisors
  obtain ⟨a2, ha2⟩ := (isIntegrallyClosed_iff K0).mp hE0_ic h2re
  have h3K0 : (3 : K0) = 0 := by
    have h3A0 : (3 : A0) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (R := k3) (σ := Fin 2)) 3, show (3 : k3) = 0 by decide, map_zero]
    rw [← map_ofNat (algebraMap A0 K0) 3, h3A0, map_zero]
  have hre_mem : ∃ a : E0_ring, E0_to_K0 a = w.re := by
    refine ⟨-a2, ?_⟩
    have ha2' : E0_to_K0 a2 = 2 * w.re := ha2
    rw [map_neg, ha2']
    linear_combination -w.re * h3K0
  obtain ⟨a, ha⟩ := hre_mem
  have hsq_int : IsIntegral E0_ring ((w - algebraMap E0_ring K_U a) ^ 2) :=
    (hwE.sub isIntegral_algebraMap).pow 2
  have hsq_eq : (w - algebraMap E0_ring K_U a) ^ 2 =
      algebraMap K0 K_U (algebraMap A0 K0 dU0 * w.im ^ 2) := by
    rw [sq]
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]
      change (w.re - E0_to_K0 a) * (w.re - E0_to_K0 a) +
        algebraMap A0 K0 dU0 * (w.im - 0) * (w.im - 0) = algebraMap A0 K0 dU0 * w.im ^ 2
      rw [ha]; ring
    · rw [QuadraticAlgebra.im_mul]
      change (w.re - E0_to_K0 a) * (w.im - 0) + (w.im - 0) * (w.re - E0_to_K0 a) +
        0 * (w.im - 0) * (w.im - 0) = 0
      rw [ha]; ring
  have hdim_int : IsIntegral E0_ring (algebraMap A0 K0 dU0 * w.im ^ 2) := by
    obtain ⟨p, hp_mon, hp_eval⟩ := hsq_int
    refine ⟨p, hp_mon, ?_⟩
    rw [hsq_eq] at hp_eval
    have hmap : Polynomial.eval₂ (algebraMap E0_ring K_U)
          (algebraMap K0 K_U (algebraMap A0 K0 dU0 * w.im ^ 2)) p =
        algebraMap K0 K_U (Polynomial.eval₂ (algebraMap E0_ring K0)
          (algebraMap A0 K0 dU0 * w.im ^ 2) p) := by
      rw [Polynomial.hom_eval₂]; congr 1
    rw [hmap] at hp_eval
    have hinj : Function.Injective (algebraMap K0 K_U) := fun x y h => by
      simpa using congrArg QuadraticAlgebra.re h
    exact hinj (hp_eval.trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff K0).mp hE0_ic hdim_int
  have hc' : E0_to_K0 c = algebraMap A0 K0 dU0 * w.im ^ 2 := hc
  -- Write c = c0 / t (t ∈ M0) and w.im = u1 / v1 (coprime in UFD A0)
  have him_mem : ∃ b : E0_ring, E0_to_K0 b = w.im := by
    obtain ⟨⟨c0, ⟨t, ht⟩⟩, hc0_eq⟩ := IsLocalization.mk'_surjective M0 c
    obtain ⟨⟨u, ⟨v, hv⟩⟩, hvim⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A0) w.im
    have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have hreduce : ∀ n : ℕ, ∀ u' v' : A0, v' ≠ 0 →
        (UniqueFactorizationMonoid.factors v').card ≤ n →
        ∃ u1 v1 : A0, v1 ≠ 0 ∧ u' * v1 = v' * u1 ∧
          ∀ p : A0, Irreducible p → p ∣ u1 → p ∣ v1 → False := by
      intro n
      induction n with
      | zero =>
        intro u' v' hv' hcard
        refine ⟨u', v', hv', by ring, fun p hp _ hpv => ?_⟩
        have hzero : UniqueFactorizationMonoid.factors v' = 0 :=
          Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        obtain ⟨u0, hu0⟩ := UniqueFactorizationMonoid.factors_prod hv'
        rw [hzero, Multiset.prod_zero, one_mul] at hu0
        exact hp.not_isUnit (isUnit_of_dvd_unit hpv (hu0 ▸ u0.isUnit))
      | succ n ih =>
        intro u' v' hv' hcard
        by_cases hcom : ∃ p : A0, Irreducible p ∧ p ∣ u' ∧ p ∣ v'
        · obtain ⟨p, hp_irr, ⟨u2, hu2⟩, ⟨v2, hv2⟩⟩ := hcom
          have hv2_ne : v2 ≠ 0 := right_ne_zero_of_mul (hv2 ▸ hv')
          have hcard_lt : (UniqueFactorizationMonoid.factors v2).card <
              (UniqueFactorizationMonoid.factors v').card := by
            have hfac_eq := UniqueFactorizationMonoid.factors_mul hp_irr.ne_zero hv2_ne
            rw [← hv2] at hfac_eq
            have hcard_eq : (UniqueFactorizationMonoid.factors v').card =
                (UniqueFactorizationMonoid.factors p).card +
                (UniqueFactorizationMonoid.factors v2).card := by
              rw [← Multiset.card_add]
              exact Multiset.card_eq_card_of_rel hfac_eq
            have hp_card : 0 < (UniqueFactorizationMonoid.factors p).card := by
              by_contra h0
              have hfz : UniqueFactorizationMonoid.factors p = 0 :=
                Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
              obtain ⟨u0, hu0⟩ := UniqueFactorizationMonoid.factors_prod hp_irr.ne_zero
              rw [hfz, Multiset.prod_zero, one_mul] at hu0
              exact hp_irr.not_isUnit (hu0 ▸ u0.isUnit)
            omega
          obtain ⟨u1, v1, hv10, heq, hcop⟩ := ih u2 v2 hv2_ne (by omega)
          refine ⟨u1, v1, hv10, ?_, hcop⟩
          rw [hu2, hv2]; linear_combination p * heq
        · refine ⟨u', v', hv', by ring, fun p hp hpu hpv => hcom ⟨p, hp, hpu, hpv⟩⟩
    obtain ⟨u1, v1, hv10, huv_eq, hcop⟩ := hreduce _ u v hv0 le_rfl
    have h1 : algebraMap A0 K0 u1 = w.im * algebraMap A0 K0 v1 := by
      have h0 : algebraMap A0 K0 u = w.im * algebraMap A0 K0 v := by
        rw [← hvim]; exact (IsLocalization.mk'_spec K0 u ⟨v, hv⟩).symm
      have hvK : algebraMap A0 K0 v ≠ 0 :=
        IsFractionRing.to_map_eq_zero_iff.not.mpr hv0
      apply mul_left_cancel₀ hvK
      have heqK := congrArg (algebraMap A0 K0) huv_eq
      rw [map_mul, map_mul, h0] at heqK
      linear_combination -heqK
    have hc_mul : E0_to_K0 c * algebraMap A0 K0 t = algebraMap A0 K0 c0 := by
      rw [← hc0_eq, ← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
    have heq_uv : dU0 * t * u1 ^ 2 = c0 * v1 ^ 2 := by
      have h2 : algebraMap A0 K0 (dU0 * t * u1 ^ 2) = algebraMap A0 K0 (c0 * v1 ^ 2) := by
        rw [map_mul, map_mul, map_pow, map_mul, map_pow, h1, mul_pow, ← hc_mul, hc']
        ring
      exact IsFractionRing.injective A0 K0 h2
    have hv1_M0 : v1 ∈ M0 := by
      by_contra hv1_nm
      have hnv : ¬ IsUnit (ev_x0 v1) := hv1_nm
      obtain ⟨u0, hu0⟩ := UniqueFactorizationMonoid.factors_prod hv10
      have hprod_nu : ¬ IsUnit (ev_x0 (UniqueFactorizationMonoid.factors v1).prod) := by
        intro hu
        apply hnv
        rw [← hu0, map_mul]
        exact hu.mul (u0.isUnit.map ev_x0)
      have hex_fac : ∀ s : Multiset A0, ¬ IsUnit (ev_x0 s.prod) →
          ∃ p ∈ s, ¬ IsUnit (ev_x0 p) := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro h1; exfalso; apply h1; rw [Multiset.prod_zero, map_one]; exact isUnit_one
        | cons a s ih =>
          intro hnu
          rw [Multiset.prod_cons, map_mul] at hnu
          by_cases ha : IsUnit (ev_x0 a)
          · obtain ⟨p, hp, hpnu⟩ := ih fun hs => hnu (ha.mul hs)
            exact ⟨p, Multiset.mem_cons_of_mem hp, hpnu⟩
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      obtain ⟨p, hp_mem, hp_nu⟩ := hex_fac _ hprod_nu
      have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
      have hp_dvd : p ∣ v1 := UniqueFactorizationMonoid.dvd_of_mem_factors hp_mem
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_ndvd_u1 : ¬ p ∣ u1 := fun h => hcop p hp_irr h hp_dvd
      have hp_ndvd_t : ¬ p ∣ t := fun h => hp_nu (isUnit_of_dvd_unit (map_dvd ev_x0 h) ht)
      have hp2 : p ^ 2 ∣ dU0 * t * u1 ^ 2 :=
        (pow_dvd_pow_of_dvd hp_dvd 2).trans ⟨c0, by rw [heq_uv]; ring⟩
      have hp1 : p ∣ dU0 := by
        rcases hp_prime.dvd_or_dvd ((dvd_pow_self p two_ne_zero).trans hp2) with h | h
        · exact (hp_prime.dvd_or_dvd h).resolve_right hp_ndvd_t
        · exact absurd (hp_prime.dvd_of_dvd_pow h) hp_ndvd_u1
      obtain ⟨d1, hd1⟩ := hp1
      have hp_dvd_d1 : p ∣ d1 := by
        have hp_dvd_prod : p ∣ d1 * t * u1 ^ 2 := by
          obtain ⟨k, hk⟩ := hp2
          refine ⟨k, mul_left_cancel₀ hp_prime.ne_zero ?_⟩
          calc p * (d1 * t * u1 ^ 2) = (p * d1) * t * u1 ^ 2 := by ring
            _ = dU0 * t * u1 ^ 2 := by rw [← hd1]
            _ = p ^ 2 * k := hk
            _ = p * (p * k) := by ring
        rcases hp_prime.dvd_or_dvd hp_dvd_prod with h | h
        · exact (hp_prime.dvd_or_dvd h).resolve_right hp_ndvd_t
        · exact absurd (hp_prime.dvd_of_dvd_pow h) hp_ndvd_u1
      obtain ⟨d2, rfl⟩ := hp_dvd_d1
      exact hp_irr.not_isUnit (dU0_squarefree p ⟨d2, by rw [hd1]; ring⟩)
    refine ⟨IsLocalization.mk' E0_ring u1 ⟨v1, hv1_M0⟩, ?_⟩
    have hv1K : algebraMap A0 K0 v1 ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr hv10
    apply mul_right_cancel₀ hv1K
    rw [← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap, h1,
      E0_to_K0_algebraMap]
  obtain ⟨b, hb⟩ := him_mem
  exact ⟨⟨a, b⟩, QuadraticAlgebra.ext ha hb⟩

private lemma mem_R_E0_of_mem_integralClosure_R_U (w : K_ex)
    (hw : w ∈ integralClosure R_U K_ex) : Ψ_U w ∈ R_E0_to_K_U.range := by
  -- Show Ψ_U maps R_U into R_E0_to_K_U.range
  have hA_in : ∀ a : A, Φ_U.symm (A_to_K0 a) ∈ E0_to_K0.range := by
    intro a
    obtain ⟨⟨f, ⟨g, hg⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl a
    have hg_M0 : endU g ∈ M0 := by
      change IsUnit (ev_x0 (endU g))
      have hcomp := RingHom.congr_fun ev_x0_comp_endU g
      change ev_x0 (endU g) = Polynomial.C (eval0 g) at hcomp
      rw [hcomp]
      have hne : eval0 g ≠ 0 := hg
      exact (isUnit_iff_ne_zero.mpr hne).map Polynomial.C
    refine ⟨IsLocalization.mk' E0_ring (endU f) ⟨endU g, hg_M0⟩, ?_⟩
    have ha_mul : A_to_K0 (IsLocalization.mk' A f ⟨g, hg⟩) * algebraMap A0 K0 g = algebraMap A0 K0 f := by
      rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
    have hg_ne : algebraMap A0 K0 (endU g) ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (M0_le_nonZeroDivisors hg_M0))
    apply mul_right_cancel₀ hg_ne
    rw [← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
    have h2 := congrArg Φ_U.symm ha_mul
    rw [map_mul, Φ_U_symm_algebraMap, Φ_U_symm_algebraMap] at h2
    rw [E0_to_K0_algebraMap]
    exact h2.symm
  have hRU_le : R_U ≤ R_E0_to_K_U.range.comap Ψ_U.toRingHom := by
    rw [R_U, Subring.closure_le]
    rintro _ (⟨z, rfl⟩ | rfl)
    · obtain ⟨a, ha⟩ := hA_in z.re
      obtain ⟨b, hb⟩ := hA_in z.im
      refine ⟨⟨a, algebraMap A0 E0_ring (x0 ^ 2) * b⟩, ?_⟩
      apply QuadraticAlgebra.ext
      · exact ha
      · change E0_to_K0 (algebraMap A0 E0_ring (x0 ^ 2) * b) =
          algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm (A_to_K0 z.im)
        rw [map_mul, E0_to_K0_algebraMap, hb]
    · refine ⟨⟨algebraMap A0 E0_ring y0, 0⟩, ?_⟩
      apply QuadraticAlgebra.ext
      · change E0_to_K0 (algebraMap A0 E0_ring y0) = Φ_U.symm uK.re
        rw [E0_to_K0_algebraMap]; exact Φ_U_symm_u0K.symm
      · change E0_to_K0 0 = algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm uK.im
        simp [uK]
  -- Transport integrality along Ψ_U
  obtain ⟨p, hp_mon, hp_eval⟩ := hw
  let φ : R_U →+* R_E0_to_K_U.range :=
    (Ψ_U.toRingHom.comp R_U.subtype).codRestrict R_E0_to_K_U.range (fun x => hRU_le x.2)
  have hint : IsIntegral R_E0_to_K_U.range (Ψ_U w) := by
    refine ⟨p.map φ, hp_mon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap R_E0_to_K_U.range K_U).comp φ = Ψ_U.toRingHom.comp (algebraMap R_U K_ex) := rfl
    rw [hcomp]
    change Polynomial.eval₂ (Ψ_U.toRingHom.comp (algebraMap R_U K_ex)) (Ψ_U.toRingHom w) p = 0
    rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
  exact integral_over_R_E0_mem (Ψ_U w) hint

-- Symmetry swap0 : A0 ≃+* A0 (X 0 ↔ X 1)
private noncomputable def swap0 : A0 ≃+* A0 :=
  (MvPolynomial.renameEquiv k3 (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

private lemma swap0_x0 : swap0 x0 = y0 := by simp [swap0, x0, y0]
private lemma swap0_y0 : swap0 y0 = x0 := by simp [swap0, x0, y0]
private lemma swap0_d0 : swap0 d0 = d0 := by
  simp only [d0, map_neg, map_add, map_pow, swap0_x0, swap0_y0]; ring
private lemma swap0_invol (f : A0) : swap0 (swap0 f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [swap0]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    fin_cases i
    · change swap0 (swap0 (a * x0)) = a * x0
      rw [map_mul, map_mul, ha, swap0_x0, swap0_y0]
    · change swap0 (swap0 (a * y0)) = a * y0
      rw [map_mul, map_mul, ha, swap0_y0, swap0_x0]

private lemma eval0_swap0 (f : A0) : eval0 (swap0 f) = eval0 f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [swap0, eval0]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    fin_cases i
    · change eval0 (swap0 (a * x0)) = eval0 (a * x0)
      rw [map_mul, map_mul, map_mul, swap0_x0]; simp [eval0, x0, y0]
    · change eval0 (swap0 (a * y0)) = eval0 (a * y0)
      rw [map_mul, map_mul, map_mul, swap0_y0]; simp [eval0, x0, y0]

private noncomputable def swapK0_hom : K0 →+* K0 :=
  IsFractionRing.lift (g := (algebraMap A0 K0).comp swap0.toRingHom)
    ((IsFractionRing.injective A0 K0).comp swap0.injective)

private lemma swapK0_hom_algebraMap (f : A0) :
    swapK0_hom (algebraMap A0 K0 f) = algebraMap A0 K0 (swap0 f) :=
  IsFractionRing.lift_algebraMap _ f

private lemma swapK0_hom_comp : swapK0_hom.comp swapK0_hom = RingHom.id K0 :=
  IsLocalization.ringHom_ext (nonZeroDivisors A0) (by
    apply RingHom.ext; intro f
    change swapK0_hom (swapK0_hom (algebraMap A0 K0 f)) = algebraMap A0 K0 f
    rw [swapK0_hom_algebraMap, swapK0_hom_algebraMap, swap0_invol])

private noncomputable def swapK0 : K0 ≃+* K0 where
  toFun := swapK0_hom
  invFun := swapK0_hom
  left_inv := RingHom.congr_fun swapK0_hom_comp
  right_inv := RingHom.congr_fun swapK0_hom_comp
  map_mul' := map_mul swapK0_hom
  map_add' := map_add swapK0_hom

private lemma swapK0_algebraMap (f : A0) : swapK0 (algebraMap A0 K0 f) = algebraMap A0 K0 (swap0 f) :=
  swapK0_hom_algebraMap f

private lemma swapK0_invol (w : K0) : swapK0 (swapK0 w) = w :=
  RingHom.congr_fun swapK0_hom_comp w

private noncomputable def swapK : K_ex ≃+* K_ex where
  toFun w := ⟨swapK0 w.re, swapK0 w.im⟩
  invFun w := ⟨swapK0 w.re, swapK0 w.im⟩
  left_inv w := QuadraticAlgebra.ext (swapK0_invol w.re) (swapK0_invol w.im)
  right_inv w := QuadraticAlgebra.ext (swapK0_invol w.re) (swapK0_invol w.im)
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]
      change swapK0 (z.re * w.re + algebraMap A0 K0 d0 * z.im * w.im) =
        swapK0 z.re * swapK0 w.re + algebraMap A0 K0 d0 * swapK0 z.im * swapK0 w.im
      rw [map_add, map_mul, map_mul, map_mul, swapK0_algebraMap, swap0_d0]
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul]
      change swapK0 (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        swapK0 z.re * swapK0 w.im + swapK0 z.im * swapK0 w.re + 0 * swapK0 z.im * swapK0 w.im
      simp [map_add, map_mul]
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp [map_add]

private lemma swapK_mem_integralClosure_R_U (bK : K_ex) (hb : bK ∈ integralClosure R_V K_ex) :
    swapK bK ∈ integralClosure R_U K_ex := by
  have hA_swap : ∀ a : A, ∃ a' : A, A_to_K0 a' = swapK0 (A_to_K0 a) := by
    intro a
    obtain ⟨⟨f, ⟨g, hg⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl a
    have hsg : swap0 g ∈ m0.primeCompl := by
      change eval0 (swap0 g) ≠ 0; rw [eval0_swap0]; exact hg
    refine ⟨IsLocalization.mk' A (swap0 f) ⟨swap0 g, hsg⟩, ?_⟩
    have ha_mul : A_to_K0 (IsLocalization.mk' A f ⟨g, hg⟩) * algebraMap A0 K0 g = algebraMap A0 K0 f := by
      rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
    have hsg_ne : algebraMap A0 K0 (swap0 g) ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr fun h => hsg (h ▸ m0.zero_mem)
    apply mul_right_cancel₀ hsg_ne
    rw [← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
    have h2 := congrArg swapK0 ha_mul
    rw [map_mul, swapK0_algebraMap, swapK0_algebraMap] at h2
    rw [A_to_K0_algebraMap]
    exact h2.symm
  have hRV_le : R_V ≤ R_U.comap swapK.toRingHom := by
    rw [R_V, Subring.closure_le]
    rintro _ (⟨z, rfl⟩ | rfl)
    · obtain ⟨a', ha'⟩ := hA_swap z.re
      obtain ⟨b', hb'⟩ := hA_swap z.im
      have heq : swapK (R_ex_to_K_ex z) = R_ex_to_K_ex ⟨a', b'⟩ :=
        QuadraticAlgebra.ext ha'.symm hb'.symm
      change swapK (R_ex_to_K_ex z) ∈ R_U
      rw [heq]
      exact Subring.subset_closure (Or.inl ⟨⟨a', b'⟩, rfl⟩)
    · have hswap_v : swapK vK = uK := by
        apply QuadraticAlgebra.ext
        · change swapK0 u0K⁻¹ = u0K
          rw [u0K, inv_div, map_div₀, swapK0_algebraMap, swapK0_algebraMap, swap0_x0, swap0_y0]
        · change swapK0 0 = 0; simp
      change swapK vK ∈ R_U
      rw [hswap_v]
      exact Subring.subset_closure (Or.inr rfl)
  obtain ⟨p, hp_mon, hp_eval⟩ := hb
  let φ : R_V →+* R_U :=
    (swapK.toRingHom.comp R_V.subtype).codRestrict R_U (fun x => hRV_le x.2)
  refine ⟨p.map φ, hp_mon.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap R_U K_ex).comp φ = swapK.toRingHom.comp (algebraMap R_V K_ex) := rfl
  rw [hcomp]
  change Polynomial.eval₂ (swapK.toRingHom.comp (algebraMap R_V K_ex)) (swapK.toRingHom bK) p = 0
  rw [← Polynomial.hom_eval₂, hp_eval, map_zero]

-- Polynomial reversal under θ = Φ_U.symm ∘ swapK0 ∘ σ_U : A0 →+* K0
private noncomputable def θU : A0 →+* K0 :=
  Φ_U.symm.toRingHom.comp (swapK0.toRingHom.comp σ_U)

private lemma θU_C (c : k3) : θU (MvPolynomial.C c) = algebraMap A0 K0 (MvPolynomial.C c) := by
  change Φ_U.symm (swapK0 (σ_U (MvPolynomial.C c))) = _
  rw [σ_U_C, swapK0_algebraMap, show swap0 (MvPolynomial.C c) = MvPolynomial.C c by simp [swap0],
    Φ_U_symm_algebraMap, endU_C]

private lemma θU_x0 : θU x0 = algebraMap A0 K0 (x0 * y0) := by
  change Φ_U.symm (swapK0 (σ_U x0)) = _
  rw [σ_U_x0, swapK0_algebraMap, swap0_x0, Φ_U_symm_algebraMap, endU_y0]

private lemma θU_y0 : θU y0 = (algebraMap A0 K0 y0)⁻¹ := by
  change Φ_U.symm (swapK0 (σ_U y0)) = _
  rw [σ_U_y0, u0K, map_div₀, swapK0_algebraMap, swapK0_algebraMap, swap0_y0, swap0_x0,
    map_div₀, Φ_U_symm_algebraMap, Φ_U_symm_algebraMap, endU_x0, endU_y0, map_mul,
    div_mul_eq_div_div, div_self x0K_ne, one_div]

private noncomputable def revPoly (N : ℕ) (f : A0) : A0 :=
  ∑ e ∈ f.support, MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 0 + N - e 1))
    (f.coeff e)

private lemma revPoly_spec (f : A0) :
    algebraMap A0 K0 (y0 ^ f.totalDegree) * θU f = algebraMap A0 K0 (revPoly f.totalDegree f) := by
  nth_rw 2 [MvPolynomial.as_sum f]
  rw [map_sum, Finset.mul_sum, revPoly, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hle : e 1 ≤ f.totalDegree := by
    have hsum : e.sum (fun _ n => n) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
    omega
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, θU_C,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow,
    map_pow]
  change algebraMap A0 K0 y0 ^ f.totalDegree *
      (algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) * (θU x0 ^ e 0 * θU y0 ^ e 1)) = _
  rw [θU_x0, θU_y0, Finsupp.prod_add_index']
  · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow]
    change algebraMap A0 K0 y0 ^ f.totalDegree *
        (algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) *
          ((algebraMap A0 K0 x0 * algebraMap A0 K0 y0) ^ e 0 * (algebraMap A0 K0 y0)⁻¹ ^ e 1)) =
      algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) *
        (algebraMap A0 K0 x0 ^ e 0 * algebraMap A0 K0 y0 ^ (e 0 + f.totalDegree - e 1))
    rw [mul_pow, inv_pow]
    have hpow : algebraMap A0 K0 y0 ^ f.totalDegree * algebraMap A0 K0 y0 ^ e 0 *
        (algebraMap A0 K0 y0 ^ e 1)⁻¹ =
        algebraMap A0 K0 y0 ^ (e 0 + f.totalDegree - e 1) := by
      apply mul_right_cancel₀ (pow_ne_zero (e 1) y0K_ne)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (e 1) y0K_ne), mul_one, ← pow_add, ← pow_add]
      congr 1; omega
    calc algebraMap A0 K0 y0 ^ f.totalDegree *
          (algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) *
            (algebraMap A0 K0 x0 ^ e 0 * algebraMap A0 K0 y0 ^ e 0 * (algebraMap A0 K0 y0 ^ e 1)⁻¹))
        = algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) * algebraMap A0 K0 x0 ^ e 0 *
          (algebraMap A0 K0 y0 ^ f.totalDegree * algebraMap A0 K0 y0 ^ e 0 *
            (algebraMap A0 K0 y0 ^ e 1)⁻¹) := by ring
      _ = algebraMap A0 K0 (MvPolynomial.C (f.coeff e)) *
          (algebraMap A0 K0 x0 ^ e 0 * algebraMap A0 K0 y0 ^ (e 0 + f.totalDegree - e 1)) := by
        rw [hpow]; ring
  · intro _; exact pow_zero _
  · intro _ _ _; exact pow_add _ _ _

private lemma ev_x0_revPoly_coeff_gt (f : A0) (k : ℕ) (hk : f.totalDegree < k) :
    (ev_x0 (revPoly f.totalDegree f)).coeff k = 0 := by
  rw [revPoly, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_add_index']
  · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow]
    change (Polynomial.C (f.coeff e) * (ev_x0 x0 ^ e 0 * ev_x0 y0 ^ (e 0 + f.totalDegree - e 1))).coeff k = 0
    rw [ev_x0_x0, ev_x0_y0]
    by_cases h0 : e 0 = 0
    · rw [h0, pow_zero, one_mul, zero_add, Polynomial.coeff_C_mul_X_pow]
      rw [if_neg (by omega)]
    · rw [zero_pow h0, zero_mul, mul_zero, Polynomial.coeff_zero]
  · intro _; exact pow_zero _
  · intro _ _ _; exact pow_add _ _ _

private lemma ev_x0_revPoly_of_eq_C (S : A0) (c : k3) (hc : c ≠ 0)
    (hS : ev_x0 S = Polynomial.C c) :
    ev_x0 (revPoly S.totalDegree S) = Polynomial.C c * Polynomial.X ^ S.totalDegree := by
  have hS0 : S.coeff 0 = c := by
    have h0 := congrArg (fun g : Polynomial k3 => g.coeff 0) hS
    rw [Polynomial.coeff_C_zero] at h0
    rw [← h0]
    nth_rw 2 [MvPolynomial.as_sum S]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have h0_mem : (0 : Fin 2 →₀ ℕ) ∈ S.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hzero
      have hsum0 : (ev_x0 S).coeff 0 = 0 := by
        nth_rw 1 [MvPolynomial.as_sum S]
        rw [map_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro e he
        rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        change (Polynomial.C (S.coeff e) * (ev_x0 x0 ^ e 0 * ev_x0 y0 ^ e 1)).coeff 0 = 0
        rw [ev_x0_x0, ev_x0_y0]
        by_cases he0 : e 0 = 0
        · rw [he0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases he1 : e 1 = 0
          · have hez : e = 0 := by ext i; fin_cases i <;> [exact he0; exact he1]
            rw [hez, hzero]; simp
          · rw [if_neg (Ne.symm he1)]
        · rw [zero_pow he0, zero_mul, mul_zero, Polynomial.coeff_zero]
      rw [hS, Polynomial.coeff_C_zero] at hsum0
      exact hc hsum0
    rw [Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
    · rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_zero_index, map_one, mul_one,
        Polynomial.coeff_C_zero]
    · intro e _ he0
      rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      change (Polynomial.C (S.coeff e) * (ev_x0 x0 ^ e 0 * ev_x0 y0 ^ e 1)).coeff 0 = 0
      rw [ev_x0_x0, ev_x0_y0]
      by_cases h0' : e 0 = 0
      · have h1' : e 1 ≠ 0 := fun h1 => he0 (by ext i; fin_cases i <;> [exact h0'; exact h1])
        rw [h0', pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm h1')]
      · rw [zero_pow h0', zero_mul, mul_zero, Polynomial.coeff_zero]
    · intro hnm; exact absurd h0_mem hnm
  have hS_e0_zero : ∀ e ∈ S.support, e 0 = 0 → e 1 = 0 := by
    intro e he he0
    by_contra he1
    have hcoeff_S : (ev_x0 S).coeff (e 1) = S.coeff e := by
      nth_rw 1 [MvPolynomial.as_sum S]
      rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
      · rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        change (Polynomial.C (S.coeff e) * (ev_x0 x0 ^ e 0 * ev_x0 y0 ^ e 1)).coeff (e 1) = S.coeff e
        rw [ev_x0_x0, ev_x0_y0, he0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro d _ hde
        rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        change (Polynomial.C (S.coeff d) * (ev_x0 x0 ^ d 0 * ev_x0 y0 ^ d 1)).coeff (e 1) = 0
        rw [ev_x0_x0, ev_x0_y0]
        by_cases hd0 : d 0 = 0
        · have hd1 : d 1 ≠ e 1 := fun h1 => hde (by ext i; fin_cases i <;> [exact hd0.trans he0.symm; exact h1])
          rw [hd0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow, if_neg hd1.symm]
        · rw [zero_pow hd0, zero_mul, mul_zero, Polynomial.coeff_zero]
      · intro hnm; exact absurd he hnm
    rw [hS, Polynomial.coeff_C, if_neg he1] at hcoeff_S
    exact (MvPolynomial.mem_support_iff.mp he) hcoeff_S.symm
  have h0_mem : (0 : Fin 2 →₀ ℕ) ∈ S.support := MvPolynomial.mem_support_iff.mpr (hS0 ▸ hc)
  rw [revPoly, map_sum, Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
  · rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_add_index']
    · simp only [Finsupp.prod_single_index, pow_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_add, Nat.sub_zero, map_pow, one_mul, hS0]
      change Polynomial.C c * ev_x0 y0 ^ S.totalDegree = Polynomial.C c * Polynomial.X ^ S.totalDegree
      rw [ev_x0_y0]
    · intro _; exact pow_zero _
    · intro _ _ _; exact pow_add _ _ _
  · intro e he hne0
    have he0 : e 0 ≠ 0 := fun h0 => hne0 (by
      ext i; fin_cases i <;> [exact h0; exact hS_e0_zero e he h0])
    rw [MvPolynomial.monomial_eq, map_mul, ev_x0_C, Finsupp.prod_add_index']
    · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow]
      change Polynomial.C (S.coeff e) * (ev_x0 x0 ^ e 0 * ev_x0 y0 ^ (e 0 + S.totalDegree - e 1)) = 0
      rw [ev_x0_x0, zero_pow he0, zero_mul, mul_zero]
    · intro _; exact pow_zero _
    · intro _ _ _; exact pow_add _ _ _
  · intro hnm; exact absurd h0_mem hnm

lemma uK_eq_div [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)] :
    uK = yK / xK := by
  have hxK_eq : xK = algebraMap K0 K_ex (algebraMap A0 K0 x0) := by
    apply QuadraticAlgebra.ext
    · change A_to_K0 xA = algebraMap A0 K0 x0; rw [xA, A_to_K0_algebraMap]
    · change A_to_K0 0 = 0; rw [map_zero]
  have hyK_eq : yK = algebraMap K0 K_ex (algebraMap A0 K0 y0) := by
    apply QuadraticAlgebra.ext
    · change A_to_K0 yA = algebraMap A0 K0 y0; rw [yA, A_to_K0_algebraMap]
    · change A_to_K0 0 = 0; rw [map_zero]
  rw [hxK_eq, hyK_eq, ← map_div₀]; rfl

lemma vK_eq_div [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)] :
    vK = xK / yK := by
  have hxK_eq : xK = algebraMap K0 K_ex (algebraMap A0 K0 x0) := by
    apply QuadraticAlgebra.ext
    · change A_to_K0 xA = algebraMap A0 K0 x0; rw [xA, A_to_K0_algebraMap]
    · change A_to_K0 0 = 0; rw [map_zero]
  have hyK_eq : yK = algebraMap K0 K_ex (algebraMap A0 K0 y0) := by
    apply QuadraticAlgebra.ext
    · change A_to_K0 yA = algebraMap A0 K0 y0; rw [yA, A_to_K0_algebraMap]
    · change A_to_K0 0 = 0; rw [map_zero]
  rw [hxK_eq, hyK_eq, ← map_div₀, vK, u0K, inv_div]; rfl

theorem no_integral_splitting_K_ex
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    (aK bK : K_ex)
    (ha : aK ∈ integralClosure R_U K_ex)
    (hb : bK ∈ integralClosure R_V K_ex)
    (hsplit : aK - bK = zK / (xK * yK)) : False := by
  -- From aK ∈ integralClosure R_U K_ex, extract P, Q ∈ A0 with Q ∈ M0
  obtain ⟨za, hza⟩ := mem_R_E0_of_mem_integralClosure_R_U aK ha
  obtain ⟨⟨P, ⟨Q, hQ_M0⟩⟩, hza_im⟩ := IsLocalization.mk'_surjective M0 za.im
  have hQ_ne : algebraMap A0 K0 Q ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (M0_le_nonZeroDivisors hQ_M0))
  have ha_eq : algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm aK.im =
      algebraMap A0 K0 P / algebraMap A0 K0 Q := by
    have h1 : E0_to_K0 za.im = algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm aK.im :=
      congrArg QuadraticAlgebra.im hza
    rw [← h1]
    apply eq_div_of_mul_eq hQ_ne
    rw [← hza_im, ← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
  -- From bK ∈ integralClosure R_V K_ex, swap to R_U and extract R, S ∈ A0 with S ∈ M0
  obtain ⟨zb, hzb⟩ := mem_R_E0_of_mem_integralClosure_R_U (swapK bK) (swapK_mem_integralClosure_R_U bK hb)
  obtain ⟨⟨R, ⟨S, hS_M0⟩⟩, hzb_im⟩ := IsLocalization.mk'_surjective M0 zb.im
  have hS_ne : algebraMap A0 K0 S ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (M0_le_nonZeroDivisors hS_M0))
  have hb_swap : algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm (swapK0 bK.im) =
      algebraMap A0 K0 R / algebraMap A0 K0 S := by
    have h1 : E0_to_K0 zb.im = algebraMap A0 K0 (x0 ^ 2) * Φ_U.symm (swapK0 bK.im) :=
      congrArg QuadraticAlgebra.im hzb
    rw [← h1]
    apply eq_div_of_mul_eq hS_ne
    rw [← hzb_im, ← E0_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, E0_to_K0_algebraMap]
  have hb_eq : algebraMap A0 K0 (y0 ^ 2) * bK.im = swapK0 (σ_U R) / swapK0 (σ_U S) := by
    have h1 := congrArg Φ_U hb_swap
    rw [map_mul, Φ_U_algebraMap, map_pow σ_U, σ_U_x0, ← map_pow (algebraMap A0 K0),
      RingEquiv.apply_symm_apply, map_div₀, Φ_U_algebraMap, Φ_U_algebraMap] at h1
    have h2 := congrArg swapK0 h1
    rw [map_mul, swapK0_algebraMap, map_pow swap0, swap0_x0, swapK0_invol, map_div₀] at h2
    exact h2
  -- Extract .im of aK - bK = zK / (xK * yK)
  have him_split : aK.im - bK.im = (algebraMap A0 K0 x0 * algebraMap A0 K0 y0)⁻¹ := by
    have hxy : xK * yK = algebraMap K0 K_ex (algebraMap A0 K0 x0 * algebraMap A0 K0 y0) := by
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul]
        change A_to_K0 xA * A_to_K0 yA + algebraMap A0 K0 d0 * A_to_K0 0 * A_to_K0 0 =
          algebraMap A0 K0 x0 * algebraMap A0 K0 y0
        simp [xA, yA, A_to_K0_algebraMap]
      · rw [QuadraticAlgebra.im_mul]
        change A_to_K0 xA * A_to_K0 0 + A_to_K0 0 * A_to_K0 yA + 0 * A_to_K0 0 * A_to_K0 0 = 0
        simp
    have hrhs : zK / (xK * yK) = ⟨0, (algebraMap A0 K0 x0 * algebraMap A0 K0 y0)⁻¹⟩ := by
      rw [div_eq_mul_inv, hxy, ← map_inv₀]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul]
        change A_to_K0 0 * (algebraMap A0 K0 x0 * algebraMap A0 K0 y0)⁻¹ +
          algebraMap A0 K0 d0 * A_to_K0 1 * 0 = 0
        simp
      · rw [QuadraticAlgebra.im_mul]
        change A_to_K0 0 * 0 + A_to_K0 1 * (algebraMap A0 K0 x0 * algebraMap A0 K0 y0)⁻¹ +
          0 * A_to_K0 1 * 0 = _
        simp
    have h1 := congrArg QuadraticAlgebra.im hsplit
    rw [hrhs] at h1
    exact h1
  -- Multiply by x0^2 and apply Φ_U.symm
  have hK0_eq : algebraMap A0 K0 P / algebraMap A0 K0 Q -
      (algebraMap A0 K0 y0 ^ 2)⁻¹ * (θU R / θU S) = (algebraMap A0 K0 y0)⁻¹ := by
    have hmul : algebraMap A0 K0 (x0 ^ 2) * aK.im -
        (u0K ^ 2)⁻¹ * (algebraMap A0 K0 (y0 ^ 2) * bK.im) = u0K⁻¹ := by
      have hu2 : (u0K ^ 2)⁻¹ * algebraMap A0 K0 (y0 ^ 2) = algebraMap A0 K0 (x0 ^ 2) := by
        rw [u0K, div_pow, inv_div, map_pow, map_pow, div_mul_cancel₀ _ (pow_ne_zero 2 y0K_ne)]
      rw [← mul_assoc, hu2, ← mul_sub, him_split, map_pow, u0K, inv_div]
      field_simp [x0K_ne, y0K_ne]
    rw [hb_eq] at hmul
    have hsym := congrArg Φ_U.symm hmul
    rw [map_sub, map_mul, Φ_U_symm_algebraMap, map_pow endU, endU_x0, ha_eq,
      map_mul, map_inv₀, map_pow, Φ_U_symm_u0K, map_div₀, map_inv₀, Φ_U_symm_u0K] at hsym
    exact hsym
  -- Replace θU R, θU S via revPoly
  let dR := R.totalDegree
  let dS := S.totalDegree
  let R' := revPoly dR R
  let S' := revPoly dS S
  obtain ⟨cQ, hcQ_u, hQ_ev⟩ := Polynomial.isUnit_iff.mp hQ_M0
  obtain ⟨cS, hcS_u, hS_ev⟩ := Polynomial.isUnit_iff.mp hS_M0
  have hcQ_ne : cQ ≠ 0 := isUnit_iff_ne_zero.mp hcQ_u
  have hcS_ne : cS ≠ 0 := isUnit_iff_ne_zero.mp hcS_u
  have hS'_ev : ev_x0 S' = Polynomial.C cS * Polynomial.X ^ dS :=
    ev_x0_revPoly_of_eq_C S cS hcS_ne hS_ev.symm
  have hS'_ne : algebraMap A0 K0 S' ≠ 0 := by
    intro h0
    have hS0 : S' = 0 := IsFractionRing.injective A0 K0 (h0.trans (map_zero _).symm)
    have hev0 := congrArg ev_x0 hS0
    rw [map_zero, hS'_ev] at hev0
    have hc := congrArg (fun g : Polynomial k3 => g.coeff dS) hev0
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_zero] at hc
    exact hcS_ne hc
  have hθR : θU R = algebraMap A0 K0 R' / algebraMap A0 K0 (y0 ^ dR) := by
    apply eq_div_of_mul_eq (IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero dR (MvPolynomial.X_ne_zero 1)))
    rw [mul_comm]; exact revPoly_spec R
  have hθS : θU S = algebraMap A0 K0 S' / algebraMap A0 K0 (y0 ^ dS) := by
    apply eq_div_of_mul_eq (IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero dS (MvPolynomial.X_ne_zero 1)))
    rw [mul_comm]; exact revPoly_spec S
  rw [hθR, hθS] at hK0_eq
  -- Clear denominators into A0
  have hA0_eq : P * S' * y0 ^ (dR + 2) - Q * R' * y0 ^ dS = Q * S' * y0 ^ (dR + 1) := by
    apply IsFractionRing.injective A0 K0
    simp only [map_sub, map_mul, map_pow]
    have hy0_ne : algebraMap A0 K0 y0 ≠ 0 := y0K_ne
    have hK0_eq' : algebraMap A0 K0 P / algebraMap A0 K0 Q -
        (algebraMap A0 K0 y0 ^ 2)⁻¹ *
          (algebraMap A0 K0 R' / algebraMap A0 K0 y0 ^ dR /
            (algebraMap A0 K0 S' / algebraMap A0 K0 y0 ^ dS)) =
        (algebraMap A0 K0 y0)⁻¹ := by
      simpa only [map_pow] using hK0_eq
    have hmul := congrArg (fun t => t * (algebraMap A0 K0 Q * algebraMap A0 K0 S' *
        algebraMap A0 K0 y0 ^ (dR + 2))) hK0_eq'
    have hpow2 : algebraMap A0 K0 y0 ^ (dR + 2) =
        algebraMap A0 K0 y0 ^ dR * algebraMap A0 K0 y0 ^ 2 := by rw [pow_add]
    have hpow1 : algebraMap A0 K0 y0 ^ (dR + 2) =
        algebraMap A0 K0 y0 ^ (dR + 1) * algebraMap A0 K0 y0 := by rw [pow_succ]
    have h1 : algebraMap A0 K0 P / algebraMap A0 K0 Q *
        (algebraMap A0 K0 Q * algebraMap A0 K0 S' * algebraMap A0 K0 y0 ^ (dR + 2)) =
        algebraMap A0 K0 P * algebraMap A0 K0 S' * algebraMap A0 K0 y0 ^ (dR + 2) := by
      field_simp [hQ_ne]
    have h2 : (algebraMap A0 K0 y0 ^ 2)⁻¹ *
        (algebraMap A0 K0 R' / algebraMap A0 K0 y0 ^ dR /
          (algebraMap A0 K0 S' / algebraMap A0 K0 y0 ^ dS)) *
        (algebraMap A0 K0 Q * algebraMap A0 K0 S' * algebraMap A0 K0 y0 ^ (dR + 2)) =
        algebraMap A0 K0 Q * algebraMap A0 K0 R' * algebraMap A0 K0 y0 ^ dS := by
      rw [hpow2]
      field_simp [hS'_ne, hy0_ne]
    have h3 : (algebraMap A0 K0 y0)⁻¹ *
        (algebraMap A0 K0 Q * algebraMap A0 K0 S' * algebraMap A0 K0 y0 ^ (dR + 2)) =
        algebraMap A0 K0 Q * algebraMap A0 K0 S' * algebraMap A0 K0 y0 ^ (dR + 1) := by
      rw [hpow1]
      field_simp [hy0_ne]
    rw [sub_mul, h1, h2, h3] at hmul
    exact hmul
  -- Apply ev_x0 and extract coefficient of X^(dS + dR + 1)
  have hpoly_eq := congrArg ev_x0 hA0_eq
  simp only [map_sub, map_mul, map_pow, ev_x0_y0, hS'_ev, ← hQ_ev] at hpoly_eq
  have hcoeff := congrArg (fun g : Polynomial k3 => g.coeff (dS + dR + 1)) hpoly_eq
  rw [Polynomial.coeff_sub] at hcoeff
  have hterm1 : (ev_x0 P * (Polynomial.C cS * Polynomial.X ^ dS) * Polynomial.X ^ (dR + 2)).coeff
      (dS + dR + 1) = 0 := by
    have hrew : ev_x0 P * (Polynomial.C cS * Polynomial.X ^ dS) * Polynomial.X ^ (dR + 2) =
        (ev_x0 P * Polynomial.C cS) * Polynomial.X ^ (dS + dR + 2) := by
      rw [pow_add, pow_add]; ring
    rw [hrew, Polynomial.coeff_mul_X_pow']
    rw [if_neg (by omega)]
  have hterm2 : (Polynomial.C cQ * ev_x0 R' * Polynomial.X ^ dS).coeff (dS + dR + 1) = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    rw [if_pos (by omega), show dS + dR + 1 - dS = dR + 1 by omega, Polynomial.coeff_C_mul]
    rw [ev_x0_revPoly_coeff_gt R (dR + 1) (by omega), mul_zero]
  have hrhs : (Polynomial.C cQ * (Polynomial.C cS * Polynomial.X ^ dS) * Polynomial.X ^ (dR + 1)).coeff
      (dS + dR + 1) = cQ * cS := by
    have hrew : Polynomial.C cQ * (Polynomial.C cS * Polynomial.X ^ dS) * Polynomial.X ^ (dR + 1) =
        Polynomial.C (cQ * cS) * Polynomial.X ^ (dS + dR + 1) := by
      rw [map_mul, pow_add, pow_add]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  rw [hterm1, hterm2, hrhs, sub_zero] at hcoeff
  exact mul_ne_zero hcQ_ne hcS_ne hcoeff.symm

end Part3A

section Part3B

/-! ### Part 3B.1: `R_ex^G` has rational singularities -/

theorem hasRationalSingularity_fixedPoints
    [MulSemiringAction G_ex R_ex]
    (fixedPointsEquivA : FixedPoints.subring R_ex G_ex ≃+* A)
    (isRegularLocalRing_stalk_Spec_A :
      ∀ x : Spec (CommRingCat.of A), IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk x))
    (subsingleton_H1_of_isLocalRing :
      ∀ (R : Type) [CommRing R] [IsLocalRing R],
        Subsingleton (H1StructureSheaf (Spec (CommRingCat.of R)))) :
    HasRationalSingularity (FixedPoints.subring R_ex G_ex) := by
  let f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (FixedPoints.subring R_ex G_ex)) :=
    Spec.map (CommRingCat.ofHom fixedPointsEquivA.toRingHom)
  have hf_iso : IsIso f := by
    change IsIso (Spec.map fixedPointsEquivA.toCommRingCatIso.hom)
    infer_instance
  have hf_proper : IsProper f := by
    have : IsClosedImmersion f := inferInstance
    infer_instance
  have hf_bir : Scheme.BirationalOver f (𝟙 _) := by
    let Y0 := Spec (CommRingCat.of (FixedPoints.subring R_ex G_ex))
    let X0 := Spec (CommRingCat.of A)
    let p0 : X0.PartialIso Y0 :=
      { source := ⊤
        dense_source := dense_univ
        target := ⊤
        dense_target := dense_univ
        iso := X0.topIso ≪≫ asIso f ≪≫ Y0.topIso.symm }
    refine ⟨p0, ?_⟩
    change (X0.topIso.hom ≫ f ≫ Y0.topIso.inv) ≫ (⊤ : Y0.Opens).ι ≫ 𝟙 Y0 = (⊤ : X0.Opens).ι ≫ f
    rw [Category.comp_id, Category.assoc, Category.assoc]
    have hinv : Y0.topIso.inv ≫ (⊤ : Y0.Opens).ι = 𝟙 Y0 := Y0.topIso.inv_hom_id
    rw [hinv, Category.comp_id]
    rfl
  have hreg : IsRegularScheme (Spec (CommRingCat.of A)) :=
    ⟨inferInstance, isRegularLocalRing_stalk_Spec_A⟩
  exact ⟨Spec (CommRingCat.of A), f, hf_proper, hf_bir, hreg, subsingleton_H1_of_isLocalRing A⟩

/-! ### Part 3B.2: Local dimension and finite residue field for stalks over `Spec R_ex` -/

private lemma finite_of_isField_finiteType_k3 (Q : Type) [Field Q]
    [Algebra k3 Q] [Algebra.FiniteType k3 Q]
    (ringKrullDim_eq_of_isIntegral :
      ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
        Function.Injective (algebraMap R S) → ringKrullDim S = ringKrullDim R) :
    Finite Q := by
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k3 Q
  let : Algebra (MvPolynomial (Fin s) k3) Q := g.toRingHom.toAlgebra
  have hfin : Module.Finite (MvPolynomial (Fin s) k3) Q :=
    RingHom.finite_algebraMap.mp hg_fin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k3) Q := Algebra.IsIntegral.of_finite _ _
  have hdim_eq : ringKrullDim Q = ringKrullDim (MvPolynomial (Fin s) k3) :=
    ringKrullDim_eq_of_isIntegral hg_inj
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField Q),
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k3)] at hdim_eq
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hdim_eq
  have hs0 : s = 0 := by exact_mod_cast hdim_eq.symm
  subst hs0
  have : Finite (MvPolynomial (Fin 0) k3) :=
    Finite.of_equiv k3 (MvPolynomial.isEmptyRingEquiv k3 (Fin 0)).symm.toEquiv
  exact Module.finite_of_finite (MvPolynomial (Fin 0) k3)

private lemma residueField_equiv_quotient_of_isMaximal {S : Type*} [CommRing S]
    (P : Ideal S) [P.IsMaximal] :
    Nonempty (IsLocalRing.ResidueField (Localization.AtPrime P) ≃+* S ⧸ P) := by
  let mkP : S →+* S ⧸ P := Ideal.Quotient.mk P
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let liftP : Localization.AtPrime P →+* S ⧸ P :=
    IsLocalization.lift (M := P.primeCompl) (g := mkP) fun ⟨y, hy⟩ =>
      isUnit_iff_ne_zero.mpr fun h => hy (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hsurj : Function.Surjective liftP := fun q => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap S _ s, IsLocalization.lift_eq _ s⟩
  have hker : RingHom.ker liftP = IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective liftP hsurj)
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma dim_le_two_and_finite_residue_of_isLocalization_fg_k3
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    (ringKrullDim_eq_of_isIntegral :
      ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
        Function.Injective (algebraMap R S) → ringKrullDim S = ringKrullDim R)
    (trdeg_bound_K_ex :
      ∀ {s : ℕ} (g : MvPolynomial (Fin s) k3 →+* K_ex), Function.Injective g → s ≤ 2)
    (S0 L : Type) [CommRing S0] [CommRing L] [IsLocalRing L]
    [Algebra k3 S0] [Algebra.FiniteType k3 S0] [Algebra S0 L]
    (P0 : Ideal S0) [P0.IsPrime] [IsLocalization.AtPrime L P0]
    (ιS0 : S0 →+* K_ex) (hιS0_inj : Function.Injective ιS0) :
    ringKrullDim L ≤ 2 ∧
      (ringKrullDim L = 2 → Finite (IsLocalRing.ResidueField L)) := by
  have : Nontrivial S0 := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg ιS0 h
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  have hdim_S0_le : ringKrullDim S0 ≤ 2 := by
    obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg k3 S0
    have hs_le : s ≤ 2 :=
      trdeg_bound_K_ex (ιS0.comp g.toRingHom) (hιS0_inj.comp hg_inj)
    let : Algebra (MvPolynomial (Fin s) k3) S0 := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k3) S0 := ⟨hg_int⟩
    rw [ringKrullDim_eq_of_isIntegral hg_inj, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k3)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    exact_mod_cast hs_le
  have hdim_L_le : ringKrullDim L ≤ 2 := by
    have hle_S0 : ringKrullDim L ≤ ringKrullDim S0 := by
      rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun Lch => ?_
      let e := IsLocalization.orderIsoOfPrime P0.primeCompl L
      let f_map : PrimeSpectrum L → PrimeSpectrum S0 := fun q =>
        ⟨(e ⟨q.asIdeal, q.isPrime⟩).1, (e ⟨q.asIdeal, q.isPrime⟩).2.1⟩
      have hf_mono : StrictMono f_map := fun q₁ q₂ hq => e.strictMono hq
      exact le_iSup_of_le (Lch.map f_map hf_mono) le_rfl
    exact hle_S0.trans hdim_S0_le
  refine ⟨hdim_L_le, fun hdim2 => ?_⟩
  have hP0_max : P0.IsMaximal := by
    obtain ⟨M, hM_max, hP0_le_M⟩ := Ideal.exists_le_maximal P0 (Ideal.IsPrime.ne_top inferInstance)
    by_cases heq : P0 = M
    · exact heq ▸ hM_max
    · exfalso
      have hP0_lt_M : (⟨P0, inferInstance⟩ : PrimeSpectrum S0) < ⟨M, hM_max.isPrime⟩ :=
        lt_of_le_of_ne hP0_le_M (fun h => heq (congrArg PrimeSpectrum.asIdeal h))
      have hex2 : ∃ Lch : LTSeries (PrimeSpectrum L), Lch.length = 2 := by
        by_contra hall
        push Not at hall
        have hle1 : ringKrullDim L ≤ 1 := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          apply WithBot.coe_le_coe.mpr
          refine iSup_le fun Lch => ?_
          have hle2 : (Lch.length : WithBot ℕ∞) ≤ 2 := by
            rw [← hdim2, ringKrullDim, Order.krullDim_eq_iSup_length]
            exact WithBot.coe_le_coe.mpr
              (le_iSup (fun Lch : LTSeries (PrimeSpectrum L) => (Lch.length : ℕ∞)) Lch)
          have hnat2 : Lch.length ≤ 2 := by exact_mod_cast hle2
          have hne2 : Lch.length ≠ 2 := hall Lch
          exact_mod_cast (show Lch.length ≤ 1 by omega)
        rw [hdim2] at hle1
        have : (2 : ℕ) ≤ 1 := by exact_mod_cast hle1
        omega
      obtain ⟨Lch, hL2⟩ := hex2
      let e := IsLocalization.orderIsoOfPrime P0.primeCompl L
      let f_map : PrimeSpectrum L → PrimeSpectrum S0 := fun q =>
        ⟨(e ⟨q.asIdeal, q.isPrime⟩).1, (e ⟨q.asIdeal, q.isPrime⟩).2.1⟩
      have hf_mono : StrictMono f_map := fun q₁ q₂ hq => e.strictMono hq
      let L0 : LTSeries (PrimeSpectrum S0) := Lch.map f_map hf_mono
      have hlast_le : L0.last ≤ ⟨P0, inferInstance⟩ := by
        change (e ⟨Lch.last.asIdeal, Lch.last.isPrime⟩).1 ≤ P0
        intro x hx
        by_contra hnx
        exact Set.disjoint_left.mp (e ⟨Lch.last.asIdeal, Lch.last.isPrime⟩).2.2 hnx hx
      let L3 : LTSeries (PrimeSpectrum S0) :=
        L0.snoc ⟨M, hM_max.isPrime⟩ (lt_of_le_of_lt hlast_le hP0_lt_M)
      have hlen3 : L3.length = 3 := by
        have h1 : L3.length = L0.length + 1 := by simp [L3]
        have h2 : L0.length = Lch.length := rfl
        omega
      have hle2 : (L3.length : WithBot ℕ∞) ≤ 2 := by
        have h1 : (L3.length : WithBot ℕ∞) ≤ ringKrullDim S0 := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun l : LTSeries (PrimeSpectrum S0) => (l.length : ℕ∞)) L3)
        exact h1.trans hdim_S0_le
      rw [hlen3] at hle2
      have : (3 : ℕ) ≤ 2 := by exact_mod_cast hle2
      omega
  let : Field (S0 ⧸ P0) := Ideal.Quotient.field P0
  have : Algebra.FiniteType k3 (S0 ⧸ P0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k3 P0) Ideal.Quotient.mk_surjective
  have hfinQ : Finite (S0 ⧸ P0) :=
    finite_of_isField_finiteType_k3 (S0 ⧸ P0) ringKrullDim_eq_of_isIntegral
  have e_stalk : L ≃+* Localization.AtPrime P0 :=
    (IsLocalization.algEquiv P0.primeCompl L (Localization.AtPrime P0)).toRingEquiv
  obtain ⟨e_res⟩ := residueField_equiv_quotient_of_isMaximal P0
  have e_res_stalk : IsLocalRing.ResidueField L ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime P0) :=
    IsLocalRing.ResidueField.mapEquiv e_stalk
  exact Finite.of_equiv (S0 ⧸ P0) (e_res_stalk.trans e_res).symm.toEquiv

private lemma stalk_dim_le_two_and_finite_residue
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    [IsDomain R_ex]
    (ringKrullDim_eq_of_isIntegral :
      ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
        Function.Injective (algebraMap R S) → ringKrullDim S = ringKrullDim R)
    (trdeg_bound_K_ex :
      ∀ {s : ℕ} (g : MvPolynomial (Fin s) k3 →+* K_ex), Function.Injective g → s ≤ 2)
    {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of R_ex)) [LocallyOfFiniteType f]
    (eK : X.functionField ≃+* K_ex)
    (hcompat : ∀ (W : X.Opens) [Nonempty W] (r : R_ex),
      eK (X.germToFunctionField W
        ((f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r))) =
        R_ex_to_K_ex r)
    (p : X) :
    ringKrullDim (X.presheaf.stalk p) ≤ 2 ∧
      (ringKrullDim (X.presheaf.stalk p) = 2 →
        Finite (IsLocalRing.ResidueField (X.presheaf.stalk p))) := by
  classical
  -- Pick affine open neighborhood W ∋ p
  let idx := X.affineCover.idx p
  let W : X.Opens := (X.affineCover.f idx).opensRange
  have hW : IsAffineOpen W := isAffineOpen_opensRange (X.affineCover.f idx)
  have hpW : p ∈ W := X.affineCover.covers p
  have : Nonempty W := ⟨⟨p, hpW⟩⟩
  let B : Type := Γ(X, W)
  let φ : R_ex →+* B :=
    (f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom
  let ιB : B →+* K_ex := eK.toRingHom.comp (X.germToFunctionField W).hom
  have hιB_inj : Function.Injective ιB :=
    eK.injective.comp (X.germToFunctionField_injective W)
  have hιB_φ : ∀ r : R_ex, ιB (φ r) = R_ex_to_K_ex r := fun r => hcompat W r
  -- FiniteType of φ : R_ex →+* B
  have hφ_ft : φ.FiniteType := by
    have h1 : (f.appLE ⊤ W le_top).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of R_ex))) hW le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of R_ex)).symm.commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  let : Algebra R_ex B := φ.toAlgebra
  have hB_ft : Algebra.FiniteType R_ex B := RingHom.finiteType_algebraMap.mp hφ_ft
  obtain ⟨T, hT⟩ := hB_ft.out
  -- Define k3-algebra structure on K_ex and finitely generated k3-subalgebra S0 ≤ ιB.range
  let k3_to_Kex : k3 →+* K_ex :=
    (algebraMap K0 K_ex).comp ((algebraMap A0 K0).comp MvPolynomial.C)
  let : Algebra k3 K_ex := k3_to_Kex.toAlgebra
  let S0 : Subalgebra k3 K_ex := Algebra.adjoin k3 ({xK, yK, zK} ∪ (T.image ιB : Set K_ex))
  have hS0_ft : Algebra.FiniteType k3 S0 := by
    have hfin_set : ({xK, yK, zK} ∪ (T.image ιB : Set K_ex)).Finite :=
      (Set.toFinite _).union (Finset.finite_toSet _)
    exact Algebra.FiniteType.adjoin_of_finite hfin_set
  -- Show A0 embeds into S0, and S0 ≤ ιB.range
  let A0_to_Kex : A0 →+* K_ex := (algebraMap K0 K_ex).comp (algebraMap A0 K0)
  have hA0_in_S0 : ∀ a : A0, A0_to_Kex a ∈ S0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      change k3_to_Kex c ∈ S0
      exact S0.algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact S0.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine S0.mul_mem hf ?_
      fin_cases i
      · change A0_to_Kex (MvPolynomial.X 0) ∈ S0
        have hx : A0_to_Kex (MvPolynomial.X 0) = xK := by
          apply QuadraticAlgebra.ext
          · change algebraMap A0 K0 x0 = A_to_K0 xA; rw [xA, A_to_K0_algebraMap]
          · change (0 : K0) = A_to_K0 0; rw [map_zero]
        rw [hx]; exact Algebra.subset_adjoin (Or.inl (by simp))
      · change A0_to_Kex (MvPolynomial.X 1) ∈ S0
        have hy : A0_to_Kex (MvPolynomial.X 1) = yK := by
          apply QuadraticAlgebra.ext
          · change algebraMap A0 K0 y0 = A_to_K0 yA; rw [yA, A_to_K0_algebraMap]
          · change (0 : K0) = A_to_K0 0; rw [map_zero]
        rw [hy]; exact Algebra.subset_adjoin (Or.inl (by simp))
  have hS0_le : S0.toSubring ≤ ιB.range := by
    have hk3_mem : ∀ c : k3, k3_to_Kex c ∈ ιB.range := fun c => by
      refine ⟨φ ⟨algebraMap A0 A (MvPolynomial.C c), 0⟩, ?_⟩
      rw [hιB_φ]
      apply QuadraticAlgebra.ext
      · change A_to_K0 (algebraMap A0 A (MvPolynomial.C c)) = algebraMap A0 K0 (MvPolynomial.C c)
        rw [A_to_K0_algebraMap]
      · change A_to_K0 0 = 0; rw [map_zero]
    let ιB_alg : Subalgebra k3 K_ex :=
      { ιB.range with
        algebraMap_mem' := hk3_mem }
    change S0 ≤ ιB_alg
    rw [Algebra.adjoin_le_iff]
    rintro w ((rfl | rfl | rfl) | hTmem)
    · exact ⟨φ ⟨xA, 0⟩, hιB_φ _⟩
    · exact ⟨φ ⟨yA, 0⟩, hιB_φ _⟩
    · exact ⟨φ ⟨0, 1⟩, hιB_φ _⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hTmem
      obtain ⟨t, _, rfl⟩ := hTmem
      exact ⟨t, rfl⟩
  -- Pull back S0 into B via ιB (injective)
  let S0_to_B : S0 →+* B :=
    { toFun := fun s => (hS0_le s.2).choose
      map_one' := hιB_inj (by rw [(hS0_le (1 : S0).2).choose_spec, map_one]; rfl)
      map_mul' := fun s₁ s₂ => hιB_inj (by
        rw [map_mul, (hS0_le (s₁ * s₂).2).choose_spec, (hS0_le s₁.2).choose_spec,
          (hS0_le s₂.2).choose_spec]; rfl)
      map_zero' := hιB_inj (by rw [(hS0_le (0 : S0).2).choose_spec, map_zero]; rfl)
      map_add' := fun s₁ s₂ => hιB_inj (by
        rw [map_add, (hS0_le (s₁ + s₂).2).choose_spec, (hS0_le s₁.2).choose_spec,
          (hS0_le s₂.2).choose_spec]; rfl) }
  have hιB_S0 : ∀ s : S0, ιB (S0_to_B s) = s.1 := fun s => (hS0_le s.2).choose_spec
  have hS0_to_B_inj : Function.Injective S0_to_B := fun s₁ s₂ h =>
    Subtype.ext (by rw [← hιB_S0 s₁, ← hιB_S0 s₂, h])
  -- Submonoid M_S0 in S0 coming from m0.primeCompl ⊆ A0
  let A0_to_S0 : A0 →+* S0 := A0_to_Kex.codRestrict S0.toSubring hA0_in_S0
  let M_S0 : Submonoid S0 := m0.primeCompl.map A0_to_S0.toMonoidHom
  let : Algebra S0 B := S0_to_B.toAlgebra
  -- Show B is a localization of S0 at M_S0
  have hB_loc : IsLocalization M_S0 B := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩⟩
      have huA : IsUnit (algebraMap A0 A g) := IsLocalization.map_units A ⟨g, hg⟩
      have huR : IsUnit (⟨algebraMap A0 A g, 0⟩ : R_ex) := huA.map (algebraMap A R_ex)
      have huB : IsUnit (φ ⟨algebraMap A0 A g, 0⟩) := huR.map φ
      have heq : S0_to_B (A0_to_S0 g) = φ ⟨algebraMap A0 A g, 0⟩ := by
        apply hιB_inj
        rw [hιB_S0, hιB_φ]
        apply QuadraticAlgebra.ext
        · change algebraMap A0 K0 g = A_to_K0 (algebraMap A0 A g); rw [A_to_K0_algebraMap]
        · change (0 : K0) = A_to_K0 0; rw [map_zero]
      change IsUnit (S0_to_B (A0_to_S0 g))
      rw [heq]; exact huB
    · -- Surjectivity: every b ∈ B satisfies b * S0_to_B m = S0_to_B s for some m ∈ M_S0, s ∈ S0
      have hsub : ∀ b : B, b ∈ Algebra.adjoin R_ex (T : Set B) →
          ∃ s : S0, ∃ m : M_S0, b * S0_to_B m.1 = S0_to_B s := by
        intro b hb
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
        · intro t ht
          have ht_S0 : ιB t ∈ S0 :=
            Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιB ht)))
          refine ⟨⟨ιB t, ht_S0⟩, 1, ?_⟩
          apply hιB_inj
          rw [map_mul, hιB_S0, hιB_S0]; change ιB t * 1 = ιB t; rw [mul_one]
        · intro r
          obtain ⟨⟨a1, ⟨g1, hg1⟩⟩, hre⟩ := IsLocalization.mk'_surjective m0.primeCompl r.re
          obtain ⟨⟨a2, ⟨g2, hg2⟩⟩, him⟩ := IsLocalization.mk'_surjective m0.primeCompl r.im
          have h1 : A_to_K0 r.re * algebraMap A0 K0 g1 = algebraMap A0 K0 a1 := by
            rw [← hre, ← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
          have h2 : A_to_K0 r.im * algebraMap A0 K0 g2 = algebraMap A0 K0 a2 := by
            rw [← him, ← A_to_K0_algebraMap, ← map_mul, IsLocalization.mk'_spec, A_to_K0_algebraMap]
          have hz_S0 : zK ∈ S0 := Algebra.subset_adjoin (Or.inl (by simp))
          let s : S0 := A0_to_S0 (a1 * g2) + A0_to_S0 (a2 * g1) * ⟨zK, hz_S0⟩
          let m : M_S0 := ⟨A0_to_S0 (g1 * g2), ⟨g1 * g2, m0.primeCompl.mul_mem hg1 hg2, rfl⟩⟩
          refine ⟨s, m, ?_⟩
          apply hιB_inj
          rw [map_mul, hιB_S0, hιB_S0]
          change ιB (φ r) * A0_to_Kex (g1 * g2) =
            A0_to_Kex (a1 * g2) + A0_to_Kex (a2 * g1) * zK
          rw [hιB_φ]
          apply QuadraticAlgebra.ext
          · rw [QuadraticAlgebra.re_mul]
            change A_to_K0 r.re * algebraMap A0 K0 (g1 * g2) +
                algebraMap A0 K0 d0 * A_to_K0 r.im * 0 =
              algebraMap A0 K0 (a1 * g2) +
                (algebraMap A0 K0 (a2 * g1) * A_to_K0 0 + algebraMap A0 K0 d0 * 0 * A_to_K0 1)
            simp only [map_mul, map_zero, mul_zero, zero_mul, add_zero]
            calc A_to_K0 r.re * (algebraMap A0 K0 g1 * algebraMap A0 K0 g2)
                = (A_to_K0 r.re * algebraMap A0 K0 g1) * algebraMap A0 K0 g2 := by ring
              _ = algebraMap A0 K0 a1 * algebraMap A0 K0 g2 := by rw [h1]
          · rw [QuadraticAlgebra.im_mul]
            change A_to_K0 r.re * 0 + A_to_K0 r.im * algebraMap A0 K0 (g1 * g2) +
                0 * A_to_K0 r.im * 0 =
              0 + (algebraMap A0 K0 (a2 * g1) * A_to_K0 1 + 0 * A_to_K0 0 +
                0 * 0 * A_to_K0 1)
            simp only [map_mul, map_zero, map_one, mul_zero, zero_mul, zero_add, add_zero, mul_one]
            calc A_to_K0 r.im * (algebraMap A0 K0 g1 * algebraMap A0 K0 g2)
                = (A_to_K0 r.im * algebraMap A0 K0 g2) * algebraMap A0 K0 g1 := by ring
              _ = algebraMap A0 K0 a2 * algebraMap A0 K0 g1 := by rw [h2]
        · intro x y _ _ ⟨s1, m1, h1⟩ ⟨s2, m2, h2⟩
          refine ⟨s1 * m2.1 + s2 * m1.1, m1 * m2, ?_⟩
          simp only [Submonoid.coe_mul, map_add, map_mul, add_mul]
          calc x * (S0_to_B m1.1 * S0_to_B m2.1) + y * (S0_to_B m1.1 * S0_to_B m2.1)
              = (x * S0_to_B m1.1) * S0_to_B m2.1 + (y * S0_to_B m2.1) * S0_to_B m1.1 := by ring
            _ = S0_to_B s1 * S0_to_B m2.1 + S0_to_B s2 * S0_to_B m1.1 := by rw [h1, h2]
        · intro x y _ _ ⟨s1, m1, h1⟩ ⟨s2, m2, h2⟩
          refine ⟨s1 * s2, m1 * m2, ?_⟩
          simp only [Submonoid.coe_mul, map_mul]
          calc x * y * (S0_to_B m1.1 * S0_to_B m2.1)
              = (x * S0_to_B m1.1) * (y * S0_to_B m2.1) := by ring
            _ = S0_to_B s1 * S0_to_B s2 := by rw [h1, h2]
      intro b
      obtain ⟨s, m, hsm⟩ := hsub b (by rw [hT]; trivial)
      exact ⟨(s, m), hsm⟩
    · intro s₁ s₂ h
      exact ⟨1, by simpa using hS0_to_B_inj h⟩
  -- Stalk O_{X, p} is a localization of B at P_B, hence of S0 at P0 = P_B.comap S0_to_B!
  let P_B : Ideal B := (hW.primeIdealOf ⟨p, hpW⟩).asIdeal
  have : P_B.IsPrime := (hW.primeIdealOf ⟨p, hpW⟩).isPrime
  let : Algebra B (X.presheaf.stalk p) := (X.presheaf.germ W p hpW).hom.toAlgebra
  have hstalk_locB : IsLocalization.AtPrime (X.presheaf.stalk p) P_B :=
    hW.isLocalization_stalk ⟨p, hpW⟩
  let P0 : Ideal S0 := Ideal.comap S0_to_B P_B
  have : P0.IsPrime := Ideal.IsPrime.comap S0_to_B
  have hM_le : M_S0 ≤ P0.primeCompl := by
    intro m hm hmem
    have hu : IsUnit (S0_to_B m) := IsLocalization.map_units B ⟨m, hm⟩
    exact (hW.primeIdealOf ⟨p, hpW⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P_B hmem hu)
  let : Algebra S0 (X.presheaf.stalk p) :=
    ((X.presheaf.germ W p hpW).hom.comp S0_to_B).toAlgebra
  have htower_S0 : IsScalarTower S0 B (X.presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hstalk_locS0 : IsLocalization.AtPrime (X.presheaf.stalk p) P0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨s, hs⟩
      exact IsLocalization.map_units (X.presheaf.stalk p)
        (⟨S0_to_B s, hs⟩ : P_B.primeCompl)
    · intro z
      obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective P_B.primeCompl z
      obtain ⟨⟨s1, ⟨m1, hm1⟩⟩, hb_eq⟩ := IsLocalization.mk'_surjective M_S0 b
      obtain ⟨⟨s2, ⟨m2, hm2⟩⟩, ht_eq⟩ := IsLocalization.mk'_surjective M_S0 t
      have hs2_P0 : s2 ∈ P0.primeCompl := by
        intro hmem
        have h1 : S0_to_B s2 = t * S0_to_B m2 := by
          rw [← ht_eq]; exact (IsLocalization.mk'_spec B s2 ⟨m2, hm2⟩).symm
        have hmemB : t * S0_to_B m2 ∈ P_B := h1 ▸ hmem
        rcases (hW.primeIdealOf ⟨p, hpW⟩).isPrime.mem_or_mem hmemB with htP | hm2P
        · exact ht htP
        · exact hM_le hm2 hm2P
      refine ⟨(s1 * m2, ⟨s2 * m1, P0.primeCompl.mul_mem hs2_P0 (hM_le hm1)⟩), ?_⟩
      have hb1 : S0_to_B s1 = b * S0_to_B m1 := by
        rw [← hb_eq]; exact (IsLocalization.mk'_spec B s1 ⟨m1, hm1⟩).symm
      have ht1 : S0_to_B s2 = t * S0_to_B m2 := by
        rw [← ht_eq]; exact (IsLocalization.mk'_spec B s2 ⟨m2, hm2⟩).symm
      change IsLocalization.mk' (X.presheaf.stalk p) b ⟨t, ht⟩ *
          algebraMap B (X.presheaf.stalk p) (S0_to_B (s2 * m1)) =
        algebraMap B (X.presheaf.stalk p) (S0_to_B (s1 * m2))
      rw [map_mul, map_mul, map_mul, map_mul, ht1, hb1, map_mul, map_mul]
      have hspec : IsLocalization.mk' (X.presheaf.stalk p) b ⟨t, ht⟩ *
          algebraMap B (X.presheaf.stalk p) t = algebraMap B (X.presheaf.stalk p) b :=
        IsLocalization.mk'_spec (X.presheaf.stalk p) b ⟨t, ht⟩
      calc IsLocalization.mk' (X.presheaf.stalk p) b ⟨t, ht⟩ *
            (algebraMap B _ t * algebraMap B _ (S0_to_B m2) * algebraMap B _ (S0_to_B m1))
          = (IsLocalization.mk' (X.presheaf.stalk p) b ⟨t, ht⟩ * algebraMap B _ t) *
            (algebraMap B _ (S0_to_B m2) * algebraMap B _ (S0_to_B m1)) := by ring
        _ = algebraMap B _ b * (algebraMap B _ (S0_to_B m2) * algebraMap B _ (S0_to_B m1)) := by
            rw [hspec]
        _ = algebraMap B _ b * algebraMap B _ (S0_to_B m1) * algebraMap B _ (S0_to_B m2) := by
            ring
    · intro s₁ s₂ hab
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := P_B.primeCompl)
        (S := X.presheaf.stalk p) hab
      obtain ⟨⟨c0, ⟨m, hm⟩⟩, hc0_eq⟩ := IsLocalization.mk'_surjective M_S0 c
      have hc0_P0 : c0 ∈ P0.primeCompl := by
        intro hmem
        have h1 : S0_to_B c0 = c * S0_to_B m := by
          rw [← hc0_eq]; exact (IsLocalization.mk'_spec B c0 ⟨m, hm⟩).symm
        have hmemB : c * S0_to_B m ∈ P_B := h1 ▸ (hmem : S0_to_B c0 ∈ P_B)
        rcases (hW.primeIdealOf ⟨p, hpW⟩).isPrime.mem_or_mem hmemB with hcP | hmP
        · exact hc hcP
        · exact hM_le hm hmP
      refine ⟨⟨c0, hc0_P0⟩, hS0_to_B_inj ?_⟩
      have h1 : S0_to_B c0 = c * S0_to_B m := by
        rw [← hc0_eq]; exact (IsLocalization.mk'_spec B c0 ⟨m, hm⟩).symm
      rw [map_mul, map_mul, h1]
      linear_combination S0_to_B m * hc_eq
  exact dim_le_two_and_finite_residue_of_isLocalization_fg_k3
    ringKrullDim_eq_of_isIntegral trdeg_bound_K_ex S0 (X.presheaf.stalk p) P0
    S0.toSubring.subtype Subtype.val_injective

/-! ### Part 3B.3: Gluing lemma on integral schemes -/

private lemma exists_section_of_forall_mem_stalk
    {X : Scheme.{0}} [IsIntegral X]
    (eK : X.functionField ≃+* K_ex)
    (W : X.Opens) [Nonempty W] (w : K_ex)
    (hmem : ∀ p ∈ W, ∃ t : X.presheaf.stalk p,
      eK (algebraMap (X.presheaf.stalk p) X.functionField t) = w) :
    ∃ s : Γ(X, W), eK (X.germToFunctionField W s) = w := by
  classical
  -- For each p : W, find open W_p ≤ W containing p.1 and section s_p with image w
  have hloc : ∀ p : W, ∃ (U_p : X.Opens) (_ : p.1 ∈ U_p) (_ : U_p ≤ W) (s_p : Γ(X, U_p)),
      ∀ (hU : Nonempty U_p), eK (X.germToFunctionField U_p s_p) = w := by
    intro p
    obtain ⟨t, ht⟩ := hmem p.1 p.2
    obtain ⟨U0, hpU0, s0, hs0⟩ := X.presheaf.exists_germ_eq t
    let U_p : X.Opens := U0 ⊓ W
    have hpU : p.1 ∈ U_p := ⟨hpU0, p.2⟩
    let s_p : Γ(X, U_p) := X.presheaf.map (homOfLE inf_le_left).op s0
    refine ⟨U_p, hpU, inf_le_right, s_p, fun _ => ?_⟩
    have hg : X.presheaf.germ U_p p.1 hpU s_p = t := by
      rw [← hs0]; exact X.presheaf.germ_res_apply (homOfLE inf_le_left) p.1 hpU s0
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hpU s_p, hg, ht]
  let U : W → X.Opens := fun p => (hloc p).choose
  have hpU : ∀ p : W, p.1 ∈ U p := fun p => (hloc p).choose_spec.choose
  have hUW : ∀ p : W, U p ≤ W := fun p => (hloc p).choose_spec.choose_spec.choose
  let sf : ∀ p : W, Γ(X, U p) := fun p => (hloc p).choose_spec.choose_spec.choose_spec.choose
  have hsf : ∀ p : W, ∀ (h : Nonempty (U p)), eK (X.germToFunctionField (U p) (sf p)) = w :=
    fun p => (hloc p).choose_spec.choose_spec.choose_spec.choose_spec
  have hsup : iSup U = W := by
    apply le_antisymm
    · exact iSup_le hUW
    · intro x hx
      rw [Opens.mem_iSup]
      exact ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U sf := by
    intro p q
    by_cases hne : Nonempty (U p ⊓ U q : X.Opens)
    · have : Nonempty (U p) := ⟨⟨p.1, hpU p⟩⟩
      have : Nonempty (U q) := ⟨⟨q.1, hpU q⟩⟩
      let x := hne.some.1
      have hx : x ∈ U p ⊓ U q := hne.some.2
      apply eK.injective.comp (X.germToFunctionField_injective (U p ⊓ U q))
      have h1 : X.germToFunctionField (U p ⊓ U q) (X.presheaf.map (Opens.infLELeft (U p) (U q)).op (sf p)) =
          X.germToFunctionField (U p) (sf p) := by
        rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
          ← Scheme.algebraMap_germ_eq_germToFunctionField X hx.1,
          X.presheaf.germ_res_apply]
      have h2 : X.germToFunctionField (U p ⊓ U q) (X.presheaf.map (Opens.infLERight (U p) (U q)).op (sf q)) =
          X.germToFunctionField (U q) (sf q) := by
        rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
          ← Scheme.algebraMap_germ_eq_germToFunctionField X hx.2,
          X.presheaf.germ_res_apply]
      change eK (X.germToFunctionField (U p ⊓ U q) _) = eK (X.germToFunctionField (U p ⊓ U q) _)
      rw [h1, h2, hsf p ⟨⟨p.1, hpU p⟩⟩, hsf q ⟨⟨q.1, hpU q⟩⟩]
    · have hempty : (U p ⊓ U q : X.Opens) = ⊥ := by
        ext x; exact ⟨fun hx => absurd ⟨⟨x, hx⟩⟩ hne, False.elim⟩
      have : Subsingleton Γ(X, U p ⊓ U q) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hempty)
      exact Subsingleton.elim _ _
  have huniq := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).mp X.sheaf.2
  obtain ⟨s0, hs0_glue, _⟩ := huniq U sf hcompat
  let s : Γ(X, W) := X.presheaf.map (eqToHom hsup.symm).op s0
  refine ⟨s, ?_⟩
  obtain ⟨p0⟩ := ‹Nonempty W›
  have : Nonempty (U p0) := ⟨⟨p0.1, hpU p0⟩⟩
  have hres : X.presheaf.map (homOfLE (hUW p0)).op s = sf p0 := by
    change (X.presheaf.map (eqToHom hsup.symm).op ≫ X.presheaf.map (homOfLE (hUW p0)).op) s0 = sf p0
    rw [← X.presheaf.map_comp, ← op_comp]
    exact hs0_glue p0
  have hgerm : X.germToFunctionField W s = X.germToFunctionField (U p0) (sf p0) := by
    have hg1 : X.presheaf.germ (U p0) p0.1 (hpU p0) (sf p0) =
        X.presheaf.germ W p0.1 (hUW p0 (hpU p0)) s := by
      rw [← hres]
      exact X.presheaf.germ_res_apply (homOfLE (hUW p0)) p0.1 (hpU p0) s
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (hUW p0 (hpU p0)) s,
      ← Scheme.algebraMap_germ_eq_germToFunctionField X (hpU p0) (sf p0), hg1]
  rw [hgerm, hsf p0 ⟨⟨p0.1, hpU p0⟩⟩]

/-! ### Part 3B.4: Valuative criterion bound on sections -/

private lemma mem_integralClosure_of_section_on_open
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    [IsDomain R_ex] [IsFractionRing R_ex K_ex]
    {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of R_ex)) [IsProper f]
    (eK_iso : X.functionField ≅ CommRingCat.of K_ex)
    (hf_gen : f (genericPoint X) = genericPoint (Spec (CommRingCat.of R_ex)))
    (hspec_comm : ∀ r : R_ex,
      eK_iso.hom ((f.stalkMap (genericPoint X))
        (((Spec (CommRingCat.of R_ex)).presheaf.stalkCongr (.of_eq hf_gen.symm)).hom
          ((Spec (CommRingCat.of R_ex)).presheaf.germ ⊤ (genericPoint (Spec (CommRingCat.of R_ex))) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r)))) = R_ex_to_K_ex r)
    (U₁ U₂ : X.Opens) [Nonempty U₁]
    (w₁ w₂ : K_ex) (hinv : w₂ * w₁ = 1) (hcover : U₁ ⊔ U₂ = ⊤)
    (hU₁ : ∀ p : X, p ∈ U₁ ↔ ∃ t : X.presheaf.stalk p,
      eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = w₁)
    (hU₂ : ∀ p : X, p ∈ U₂ ↔ ∃ t : X.presheaf.stalk p,
      eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = w₂)
    (a : Γ(X, U₁)) :
    eK_iso.hom (X.germToFunctionField U₁ a) ∈
      integralClosure (Subring.closure (Set.range R_ex_to_K_ex ∪ {w₁})) K_ex := by
  have hval_ex : ValuativeCriterion.Existence f :=
    (show (ValuativeCriterion.Existence ⊓ @QuasiCompact) f by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance).1
  change eK_iso.hom (X.germToFunctionField U₁ a) ∈
    (integralClosure (Subring.closure (Set.range R_ex_to_K_ex ∪ {w₁})) K_ex).toSubring
  rw [← iInf_valuationSubring_superset]
  rw [Subring.mem_iInf]
  rintro ⟨W, hW_sub⟩
  have hR_sub : Set.range R_ex_to_K_ex ⊆ W.toSubring :=
    Set.Subset.trans Set.subset_union_left hW_sub
  have hw₁_W : w₁ ∈ W := hW_sub (Or.inr rfl)
  let ρ : R_ex →+* W := R_ex_to_K_ex.codRestrict W.toSubring (fun r => hR_sub ⟨r, rfl⟩)
  let i₁ : Spec (CommRingCat.of K_ex) ⟶ X :=
    Spec.map eK_iso.hom ≫ X.fromSpecStalk (genericPoint X)
  let i₂ : Spec (CommRingCat.of W) ⟶ Spec (CommRingCat.of R_ex) :=
    Spec.map (CommRingCat.ofHom ρ)
  have hsq_comm : i₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap W K_ex)) ≫ i₂ := by
    dsimp only [i₁, i₂]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← Spec.map_comp]
    have hfromY : (Spec (CommRingCat.of R_ex)).fromSpecStalk (f (genericPoint X)) =
        Spec.map ((Spec (CommRingCat.of R_ex)).presheaf.stalkCongr (.of_eq hf_gen.symm)).hom ≫
          (Spec (CommRingCat.of R_ex)).fromSpecStalk (genericPoint (Spec (CommRingCat.of R_ex))) := by
      have hsp : f (genericPoint X) ⤳ genericPoint (Spec (CommRingCat.of R_ex)) :=
        specializes_of_eq hf_gen
      rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp]; rfl
    rw [hfromY, Spec.fromSpecStalk_eq, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact hspec_comm r
  let vcs : ValuativeCommSq f :=
    { R := W
      K := K_ex
      i₁ := i₁
      i₂ := i₂
      commSq := ⟨hsq_comm⟩ }
  obtain ⟨l, hl₁, _⟩ := (hval_ex vcs).exists_lift
  dsimp only [vcs] at hl₁
  let p : X := l (IsLocalRing.closedPoint W)
  let ψ : X.presheaf.stalk p ⟶ CommRingCat.of W := Scheme.stalkClosedPointTo l
  have hψ_local : IsLocalHom ψ.hom := Scheme.isLocalHom_stalkClosedPointTo' l
  -- Key compatibility: algebraMap W K_ex ∘ ψ = eK_iso.hom ∘ algebraMap (O_{X, p}) X.functionField
  have hψ_compat : ∀ t : X.presheaf.stalk p,
      algebraMap W K_ex (ψ.hom t) = eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) := by
    have hcomp_hom : ψ ≫ CommRingCat.ofHom (algebraMap W K_ex) =
        X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ p)) ≫
          eK_iso.hom := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hpU
      have hU_gen : genericPoint X ∈ U :=
        ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨p, Set.mem_univ p, hpU⟩
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
      have h1 := Scheme.germ_stalkClosedPointTo l U hpU
      have : IsLocalHom eK_iso.hom.hom := isLocalHom_of_isIso eK_iso.hom
      let g : Spec (CommRingCat.of K_ex) ⟶ Spec (CommRingCat.of W) :=
        Spec.map (CommRingCat.ofHom (algebraMap W K_ex))
      have hmem2 : (g ≫ l) (IsLocalRing.closedPoint (CommRingCat.of K_ex)) ∈ U := by
        rw [hl₁]; dsimp only [i₁]
        have hpt : (Spec.map eK_iso.hom ≫ X.fromSpecStalk (genericPoint X))
            (IsLocalRing.closedPoint (CommRingCat.of K_ex)) = genericPoint X := by
          change X.fromSpecStalk (genericPoint X)
            (Spec.map eK_iso.hom (IsLocalRing.closedPoint (CommRingCat.of K_ex))) = genericPoint X
          have hsub : Spec.map eK_iso.hom (IsLocalRing.closedPoint (CommRingCat.of K_ex)) =
              IsLocalRing.closedPoint X.functionField := by
            have : Subsingleton (Spec X.functionField) :=
              inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
            exact Subsingleton.elim _ _
          rw [hsub, Scheme.fromSpecStalk_closedPoint]
        rw [hpt]; exact hU_gen
      have h2 := Scheme.germ_stalkClosedPointTo (g ≫ l) U hmem2
      have h3_gen : ∀ (m : Spec (CommRingCat.of K_ex) ⟶ X) (hm : m = i₁)
          (hmem : m (IsLocalRing.closedPoint (CommRingCat.of K_ex)) ∈ U),
          X.presheaf.germ U _ hmem ≫ Scheme.stalkClosedPointTo m =
            X.presheaf.germ U (genericPoint X) hU_gen ≫ eK_iso.hom := by
        rintro _ rfl hmem
        exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk eK_iso.hom U _
      have h3 := h3_gen (g ≫ l) hl₁ hmem2
      have htop : l ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem l hpU
      have htop2 : (g ≫ l) ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem (g ≫ l) hmem2
      have h1_le : X.presheaf.germ U p hpU ≫ ψ =
          l.appLE U ⊤ htop.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of W)).hom := by
        rw [Scheme.Hom.appLE, show homOfLE htop.ge = eqToHom htop.symm from Subsingleton.elim _ _]
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
          ← Category.assoc] using h1
      have h2_le : X.presheaf.germ U _ hmem2 ≫ Scheme.stalkClosedPointTo (g ≫ l) =
          (g ≫ l).appLE U ⊤ htop2.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of K_ex)).hom := by
        rw [Scheme.Hom.appLE, show homOfLE htop2.ge = eqToHom htop2.symm from Subsingleton.elim _ _]
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
          ← Category.assoc] using h2
      have hcomp_le : (g ≫ l).appLE U ⊤ htop2.ge =
          l.appLE U ⊤ htop.ge ≫ g.appLE ⊤ ⊤ le_top :=
        (Scheme.Hom.appLE_comp_appLE g l U ⊤ ⊤ htop.ge le_top).symm
      have hg_nat : g.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (CommRingCat.of K_ex)).hom =
          (Scheme.ΓSpecIso (CommRingCat.of W)).hom ≫ CommRingCat.ofHom (algebraMap W K_ex) := by
        have hΓ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap W K_ex))
        have hg_top : g.appLE ⊤ ⊤ le_top = g.appTop := by
          simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
          exact Category.comp_id _
        rw [hg_top]
        exact hΓ
      rw [← h3, h2_le, hcomp_le, Category.assoc, hg_nat,
        ← Category.assoc (l.appLE U ⊤ htop.ge), ← h1_le, Category.assoc]
    intro t
    exact ConcreteCategory.congr_hom hcomp_hom t
  -- Show p ∈ U₁!
  have hpU₁ : p ∈ U₁ := by
    by_contra hp_nU₁
    have hpU₂ : p ∈ U₂ := by
      have hmem : p ∈ U₁ ⊔ U₂ := by rw [hcover]; trivial
      exact hmem.resolve_left hp_nU₁
    obtain ⟨t, ht⟩ := (hU₂ p).mp hpU₂
    have ht_nu : ¬ IsUnit t := by
      intro hu
      obtain ⟨u, rfl⟩ := hu
      apply hp_nU₁
      rw [hU₁ p]
      refine ⟨(u⁻¹ : (X.presheaf.stalk p)ˣ).val, ?_⟩
      have hmul : eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.val) *
          eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.inv) = 1 := by
        rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
      rw [ht] at hmul
      calc eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.inv)
          = 1 * eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.inv) := (one_mul _).symm
        _ = (w₁ * w₂) * eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.inv) := by
            rw [mul_comm w₁ w₂, hinv]
        _ = w₁ * (w₂ * eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField u.inv)) :=
            mul_assoc _ _ _
        _ = w₁ := by rw [hmul, mul_one]
    have hψt_nu : ¬ IsUnit (ψ.hom t) := fun hu => ht_nu (isUnit_of_map_unit ψ.hom t hu)
    have hprod_one : ψ.hom t * ⟨w₁, hw₁_W⟩ = 1 := by
      apply Subtype.ext
      change algebraMap W K_ex (ψ.hom t * ⟨w₁, hw₁_W⟩) = 1
      rw [map_mul, hψ_compat t, ht]
      exact hinv
    exact hψt_nu (isUnit_iff_exists_inv.mpr ⟨⟨w₁, hw₁_W⟩, hprod_one⟩)
  -- Therefore eK_iso.hom (germToFunctionField U₁ a) = algebraMap W K_ex (ψ (germ U₁ p hpU₁ a)) ∈ W!
  have ha_eq : eK_iso.hom (X.germToFunctionField U₁ a) =
      algebraMap W K_ex (ψ.hom (X.presheaf.germ U₁ p hpU₁ a)) := by
    rw [hψ_compat, Scheme.algebraMap_germ_eq_germToFunctionField X hpU₁ a]
  rw [ha_eq]
  exact (ψ.hom (X.presheaf.germ U₁ p hpU₁ a)).2

/-! ### Part 3B.5: `R_ex` does NOT have rational singularities -/

private lemma contradiction_of_desingularization_iso
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    [IsDomain R_ex] [IsFractionRing R_ex K_ex]
    (ringKrullDim_eq_of_isIntegral :
      ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
        Function.Injective (algebraMap R S) → ringKrullDim S = ringKrullDim R)
    (regularLocalRing_isIntegrallyClosed_and_dvd :
      ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] [Algebra (ZMod 3) B],
        ringKrullDim B ≤ 2 →
        (ringKrullDim B = 2 → Finite (IsLocalRing.ResidueField B)) →
        ∀ x y z : B, x ≠ 0 → z ^ 2 + x ^ 4 + y ^ 4 = 0 →
          IsIntegrallyClosed B ∧ (x ∣ y ∨ y ∣ x))
    (trdeg_bound_K_ex :
      ∀ {s : ℕ} (g : MvPolynomial (Fin s) k3 →+* K_ex), Function.Injective g → s ≤ 2)
    (uK_eq_div : uK = yK / xK)
    (vK_eq_div : vK = xK / yK)
    (no_integral_splitting_K_ex :
      ∀ aK bK : K_ex, aK ∈ integralClosure R_U K_ex → bK ∈ integralClosure R_V K_ex →
        aK - bK = zK / (xK * yK) → False)
    (mayerVietoris_surj_of_subsingleton_H1 :
      ∀ (X : Scheme.{0}) (U V : X.Opens),
        U ⊔ V = ⊤ → Subsingleton (H1StructureSheaf X) →
        ∀ s : Γ(X, U ⊓ V), ∃ (a : Γ(X, U)) (b : Γ(X, V)),
          X.presheaf.map (homOfLE inf_le_left).op a - X.presheaf.map (homOfLE inf_le_right).op b = s)
    {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of R_ex)) [IsProper f]
    (hreg : IsRegularScheme X) (hH1 : Subsingleton (H1StructureSheaf X))
    (eK_iso : X.functionField ≅ CommRingCat.of K_ex)
    (hf_gen : f (genericPoint X) = genericPoint (Spec (CommRingCat.of R_ex)))
    (hspec_comm : ∀ r : R_ex,
      eK_iso.hom ((f.stalkMap (genericPoint X))
        (((Spec (CommRingCat.of R_ex)).presheaf.stalkCongr (.of_eq hf_gen.symm)).hom
          ((Spec (CommRingCat.of R_ex)).presheaf.germ ⊤ (genericPoint (Spec (CommRingCat.of R_ex))) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r)))) = R_ex_to_K_ex r)
    (hcompat : ∀ (W : X.Opens) [Nonempty W] (r : R_ex),
      eK_iso.commRingCatIsoToRingEquiv (X.germToFunctionField W
        ((f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r))) =
        R_ex_to_K_ex r) : False := by
  let eK : X.functionField ≃+* K_ex := eK_iso.commRingCatIsoToRingEquiv
  have heK_eq : ∀ z : X.functionField, eK z = eK_iso.hom z := fun _ => rfl
  -- Step 3: Local properties at every stalk p : X
  have hxK_ne : xK ≠ 0 := by
    intro h
    have hre : A_to_K0 xA = 0 := congrArg QuadraticAlgebra.re h
    rw [xA, A_to_K0_algebraMap] at hre
    exact MvPolynomial.X_ne_zero 0 (IsFractionRing.injective A0 K0 (hre.trans (map_zero _).symm))
  have hyK_ne : yK ≠ 0 := by
    intro h
    have hre : A_to_K0 yA = 0 := congrArg QuadraticAlgebra.re h
    rw [yA, A_to_K0_algebraMap] at hre
    exact MvPolynomial.X_ne_zero 1 (IsFractionRing.injective A0 K0 (hre.trans (map_zero _).symm))
  have hfermatK : zK ^ 2 + xK ^ 4 + yK ^ 4 = 0 := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_add]
      have hz2 : zK ^ 2 = ⟨algebraMap A0 K0 d0, 0⟩ := by
        rw [sq]; apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul]; simp [zK, R_ex_to_K_ex]
        · rw [QuadraticAlgebra.im_mul]; simp [zK, R_ex_to_K_ex]
      have hx4 : xK ^ 4 = ⟨algebraMap A0 K0 (x0 ^ 4), 0⟩ := by
        have hx : xK = algebraMap K0 K_ex (algebraMap A0 K0 x0) := by
          apply QuadraticAlgebra.ext
          · change A_to_K0 xA = algebraMap A0 K0 x0; rw [xA, A_to_K0_algebraMap]
          · change A_to_K0 0 = 0; rw [map_zero]
        rw [hx, ← map_pow, ← map_pow]; rfl
      have hy4 : yK ^ 4 = ⟨algebraMap A0 K0 (y0 ^ 4), 0⟩ := by
        have hy : yK = algebraMap K0 K_ex (algebraMap A0 K0 y0) := by
          apply QuadraticAlgebra.ext
          · change A_to_K0 yA = algebraMap A0 K0 y0; rw [yA, A_to_K0_algebraMap]
          · change A_to_K0 0 = 0; rw [map_zero]
        rw [hy, ← map_pow, ← map_pow]; rfl
      rw [hz2, hx4, hy4]
      change algebraMap A0 K0 d0 + algebraMap A0 K0 (x0 ^ 4) + algebraMap A0 K0 (y0 ^ 4) = 0
      rw [← map_add, ← map_add, d0]; simp
    · have hz2 : (zK ^ 2).im = 0 := by rw [sq, QuadraticAlgebra.im_mul]; simp [zK, R_ex_to_K_ex]
      have hx4 : (xK ^ 4).im = 0 := by
        have hx : xK = algebraMap K0 K_ex (algebraMap A0 K0 x0) := by
          apply QuadraticAlgebra.ext
          · change A_to_K0 xA = algebraMap A0 K0 x0; rw [xA, A_to_K0_algebraMap]
          · change A_to_K0 0 = 0; rw [map_zero]
        rw [hx, ← map_pow]; rfl
      have hy4 : (yK ^ 4).im = 0 := by
        have hy : yK = algebraMap K0 K_ex (algebraMap A0 K0 y0) := by
          apply QuadraticAlgebra.ext
          · change A_to_K0 yA = algebraMap A0 K0 y0; rw [yA, A_to_K0_algebraMap]
          · change A_to_K0 0 = 0; rw [map_zero]
        rw [hy, ← map_pow]; rfl
      simp [hz2, hx4, hy4]
  have hstalk_all : ∀ p : X,
      IsIntegrallyClosed (X.presheaf.stalk p) ∧
      ((∃ t : X.presheaf.stalk p, eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = uK) ∨
       (∃ t : X.presheaf.stalk p, eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = vK)) := by
    intro p
    have : IsRegularLocalRing (X.presheaf.stalk p) := hreg.2 p
    obtain ⟨hdim, hfin⟩ :=
      stalk_dim_le_two_and_finite_residue ringKrullDim_eq_of_isIntegral trdeg_bound_K_ex f eK hcompat p
    let φ_p : R_ex →+* X.presheaf.stalk p :=
      (X.presheaf.germ ⊤ p trivial).hom.comp
        ((f.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom)
    have : Nonempty (⊤ : X.Opens) := ⟨⟨p, Opens.mem_top p⟩⟩
    have hφ_p_compat : ∀ r : R_ex,
        eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField (φ_p r)) = R_ex_to_K_ex r := by
      intro r
      rw [show algebraMap (X.presheaf.stalk p) X.functionField (φ_p r) =
          X.germToFunctionField ⊤
            ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r)) from
        Scheme.algebraMap_germ_eq_germToFunctionField X (Opens.mem_top p) _]
      exact hcompat ⊤ r
    let : Algebra (ZMod 3) (X.presheaf.stalk p) :=
      (φ_p.comp ((algebraMap A R_ex).comp ((algebraMap A0 A).comp MvPolynomial.C))).toAlgebra
    let xp := φ_p ⟨xA, 0⟩
    let yp := φ_p ⟨yA, 0⟩
    let zp := φ_p ⟨0, 1⟩
    have hxpK : eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField xp) = xK := hφ_p_compat ⟨xA, 0⟩
    have hypK : eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField yp) = yK := hφ_p_compat ⟨yA, 0⟩
    have hzpK : eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField zp) = zK := hφ_p_compat ⟨0, 1⟩
    have hι_inj : Function.Injective
        (eK_iso.hom.hom.comp (algebraMap (X.presheaf.stalk p) X.functionField)) :=
      eK.injective.comp (IsFractionRing.injective (X.presheaf.stalk p) X.functionField)
    have hxp_ne : xp ≠ 0 := fun h => hxK_ne (by rw [← hxpK, h, map_zero, map_zero])
    have heq_p : zp ^ 2 + xp ^ 4 + yp ^ 4 = 0 := by
      apply hι_inj
      change eK_iso.hom (algebraMap _ _ (zp ^ 2 + xp ^ 4 + yp ^ 4)) =
        eK_iso.hom (algebraMap _ _ 0)
      simp only [map_add, map_pow, map_zero, hzpK, hxpK, hypK]
      exact hfermatK
    obtain ⟨hic, hdvd⟩ := regularLocalRing_isIntegrallyClosed_and_dvd (X.presheaf.stalk p)
      hdim hfin xp yp zp hxp_ne heq_p
    refine ⟨hic, ?_⟩
    rcases hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨q, ?_⟩
      have h1 := congrArg (fun t => eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t)) hq
      simp only [map_mul, hxpK, hypK] at h1
      rw [uK_eq_div]
      exact eq_div_of_mul_eq hxK_ne (by rw [mul_comm, ← h1])
    · right
      refine ⟨q, ?_⟩
      have h1 := congrArg (fun t => eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t)) hq
      simp only [map_mul, hxpK, hypK] at h1
      rw [vK_eq_div]
      exact eq_div_of_mul_eq hyK_ne (by rw [mul_comm, ← h1])
  -- Step 4: Define opens U, V covering X
  have hisOpen_locus : ∀ w : K_ex,
      IsOpen {p : X | ∃ t : X.presheaf.stalk p,
        eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = w} := by
    intro w
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨t, ht⟩
    obtain ⟨W, hpW, s, hs⟩ := X.presheaf.exists_germ_eq t
    have : Nonempty W := ⟨⟨p, hpW⟩⟩
    refine ⟨W, ?_, W.isOpen, hpW⟩
    intro p' hp'W
    refine ⟨X.presheaf.germ W p' hp'W s, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hp'W s,
      ← Scheme.algebraMap_germ_eq_germToFunctionField X hpW s, hs, ht]
  let U : X.Opens := ⟨{p : X | ∃ t : X.presheaf.stalk p,
    eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = uK}, hisOpen_locus uK⟩
  let V : X.Opens := ⟨{p : X | ∃ t : X.presheaf.stalk p,
    eK_iso.hom (algebraMap (X.presheaf.stalk p) X.functionField t) = vK}, hisOpen_locus vK⟩
  have hUV : U ⊔ V = ⊤ := by
    ext p; exact ⟨fun _ => Opens.mem_top p, fun _ => (hstalk_all p).2⟩
  have hgen_U : genericPoint X ∈ U := by
    refine ⟨eK.symm uK, ?_⟩
    change eK_iso.hom ((X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ _)))
      (eK.symm uK)) = uK
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact eK.apply_symm_apply uK
  have hgen_V : genericPoint X ∈ V := by
    refine ⟨eK.symm vK, ?_⟩
    change eK_iso.hom ((X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ _)))
      (eK.symm vK)) = vK
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact eK.apply_symm_apply vK
  have : Nonempty U := ⟨⟨genericPoint X, hgen_U⟩⟩
  have : Nonempty V := ⟨⟨genericPoint X, hgen_V⟩⟩
  have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨genericPoint X, hgen_U, hgen_V⟩⟩
  -- Step 5: Glue s_UV ∈ Γ(X, U ⊓ V) representing zK / (xK * yK)
  have hs_UV_ex : ∃ s_UV : Γ(X, U ⊓ V), eK_iso.hom (X.germToFunctionField (U ⊓ V) s_UV) = zK / (xK * yK) := by
    apply exists_section_of_forall_mem_stalk eK (U ⊓ V) (zK / (xK * yK))
    rintro p ⟨hpU, hpV⟩
    obtain ⟨up, hup⟩ := hpU
    obtain ⟨vp, hvp⟩ := hpV
    have hic : IsIntegrallyClosed (X.presheaf.stalk p) := (hstalk_all p).1
    have hint : IsIntegral (X.presheaf.stalk p) (eK.symm (zK / (xK * yK))) := by
      refine ⟨Polynomial.X ^ 2 + Polynomial.C (vp ^ 2 + up ^ 2), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_add_C _ two_ne_zero
      · apply eK.injective
        rw [map_zero, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
          map_add, map_pow, RingEquiv.apply_symm_apply, map_add, map_pow, map_pow,
          map_add, map_pow, map_pow, heK_eq, heK_eq, hvp, hup, uK_eq_div, vK_eq_div]
        have hident : ∀ {F : Type} [Field F] (a b c : F), a ≠ 0 → b ≠ 0 →
            c ^ 2 + a ^ 4 + b ^ 4 = 0 → (c / (a * b)) ^ 2 + ((a / b) ^ 2 + (b / a) ^ 2) = 0 := by
          intro F _ a b c ha hb heq
          field_simp [ha, hb]
          linear_combination heq
        exact hident xK yK zK hxK_ne hyK_ne hfermatK
    obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff X.functionField).mp hic hint
    refine ⟨t, ?_⟩
    rw [ht, RingEquiv.apply_symm_apply]
  obtain ⟨s_UV, hs_UV⟩ := hs_UV_ex
  -- Step 6: Mayer-Vietoris produces a ∈ Γ(X, U), b ∈ Γ(X, V) with a - b = s_UV
  obtain ⟨a, b, hab⟩ := mayerVietoris_surj_of_subsingleton_H1 X U V hUV hH1 s_UV
  let aK : K_ex := eK_iso.hom (X.germToFunctionField U a)
  let bK : K_ex := eK_iso.hom (X.germToFunctionField V b)
  have hsplit : aK - bK = zK / (xK * yK) := by
    have hgen_UV : genericPoint X ∈ (U ⊓ V : X.Opens) := ⟨hgen_U, hgen_V⟩
    have hA : X.germToFunctionField (U ⊓ V) (X.presheaf.map (homOfLE inf_le_left).op a) =
        X.germToFunctionField U a := by
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hgen_UV,
        ← Scheme.algebraMap_germ_eq_germToFunctionField X hgen_U,
        X.presheaf.germ_res_apply]
    have hB : X.germToFunctionField (U ⊓ V) (X.presheaf.map (homOfLE inf_le_right).op b) =
        X.germToFunctionField V b := by
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hgen_UV,
        ← Scheme.algebraMap_germ_eq_germToFunctionField X hgen_V,
        X.presheaf.germ_res_apply]
    have h1 := congrArg (fun t => eK_iso.hom (X.germToFunctionField (U ⊓ V) t)) hab
    rw [map_sub, map_sub, hA, hB, hs_UV] at h1
    exact h1
  -- Step 7: Valuative criterion gives aK ∈ integralClosure R_U K_ex and bK ∈ integralClosure R_V K_ex
  have hvu : vK * uK = 1 := by
    rw [vK_eq_div, uK_eq_div, div_mul_div_comm, mul_comm xK yK,
      div_self (mul_ne_zero hyK_ne hxK_ne)]
  have huv : uK * vK = 1 := by rw [mul_comm, hvu]
  have haK_int : aK ∈ integralClosure R_U K_ex :=
    mem_integralClosure_of_section_on_open f eK_iso hf_gen hspec_comm U V uK vK hvu hUV
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) a
  have hbK_int : bK ∈ integralClosure R_V K_ex :=
    mem_integralClosure_of_section_on_open f eK_iso hf_gen hspec_comm V U vK uK huv
      (by rw [sup_comm]; exact hUV) (fun _ => Iff.rfl) (fun _ => Iff.rfl) b
  -- Step 8: Contradiction with no_integral_splitting_K_ex!
  exact no_integral_splitting_K_ex aK bK haK_int hbK_int hsplit

theorem not_hasRationalSingularity_R_ex
    [Fact (∀ r : K0, r ^ 2 ≠ algebraMap A0 K0 d0 + 0 * r)]
    [IsDomain R_ex] [IsFractionRing R_ex K_ex]
    (ringKrullDim_eq_of_isIntegral :
      ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
        Function.Injective (algebraMap R S) → ringKrullDim S = ringKrullDim R)
    (regularLocalRing_isDomain :
      ∀ (B : Type) [CommRing B] [IsRegularLocalRing B], IsDomain B)
    (regularLocalRing_isIntegrallyClosed_and_dvd :
      ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] [Algebra (ZMod 3) B],
        ringKrullDim B ≤ 2 →
        (ringKrullDim B = 2 → Finite (IsLocalRing.ResidueField B)) →
        ∀ x y z : B, x ≠ 0 → z ^ 2 + x ^ 4 + y ^ 4 = 0 →
          IsIntegrallyClosed B ∧ (x ∣ y ∨ y ∣ x))
    (trdeg_bound_K_ex :
      ∀ {s : ℕ} (g : MvPolynomial (Fin s) k3 →+* K_ex), Function.Injective g → s ≤ 2)
    (uK_eq_div : uK = yK / xK)
    (vK_eq_div : vK = xK / yK)
    (no_integral_splitting_K_ex :
      ∀ aK bK : K_ex, aK ∈ integralClosure R_U K_ex → bK ∈ integralClosure R_V K_ex →
        aK - bK = zK / (xK * yK) → False)
    (mayerVietoris_surj_of_subsingleton_H1 :
      ∀ (X : Scheme.{0}) (U V : X.Opens),
        U ⊔ V = ⊤ → Subsingleton (H1StructureSheaf X) →
        ∀ s : Γ(X, U ⊓ V), ∃ (a : Γ(X, U)) (b : Γ(X, V)),
          X.presheaf.map (homOfLE inf_le_left).op a - X.presheaf.map (homOfLE inf_le_right).op b = s) :
    ¬ HasRationalSingularity R_ex := by
  rintro ⟨X, f, hf_proper, hbir, hreg, hH1⟩
  let Y := Spec (CommRingCat.of R_ex)
  -- Step 1: X is integral
  have hX_red : IsReduced X := by
    have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
      have : IsRegularLocalRing (X.presheaf.stalk x) := hreg.2 x
      have : IsDomain (X.presheaf.stalk x) := regularLocalRing_isDomain _
      infer_instance
    exact isReduced_of_isReduced_stalk X
  obtain ⟨bp, hbp_over⟩ := hbir
  have hY_ne : Nonempty Y := inferInstance
  have htgt_ne : Nonempty bp.target := by
    obtain ⟨y, _, hy⟩ := bp.dense_target.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
    exact ⟨⟨y, hy⟩⟩
  have h_tgt_int : IsIntegral bp.target.toScheme := isIntegral_of_isOpenImmersion bp.target.ι
  have h_src_int : IsIntegral bp.source.toScheme := IsIntegral.of_isIso bp.iso.inv
  have hX_irr : IrreducibleSpace X := by
    have himg : IsIrreducible (Set.range bp.source.ι.base) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ bp.source.toScheme).image
        bp.source.ι.base bp.source.ι.continuous.continuousOn
    have hcl : closure (Set.range bp.source.ι.base) = Set.univ := by
      rw [Scheme.Opens.range_ι]; exact bp.dense_source.closure_eq
    have huniv : IsIrreducible (Set.univ : Set X) := hcl ▸ himg.closure
    exact { isPreirreducible_univ := huniv.isPreirreducible, toNonempty := ⟨huniv.nonempty.some⟩ }
  have hX_int : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  -- Step 2: Function field isomorphism eK : X.functionField ≃+* K_ex
  have hbp_over' : bp.iso.hom ≫ bp.target.ι = bp.source.ι ≫ f := by
    simpa [Scheme.PartialIso.IsOver] using hbp_over
  have hsrc_gen : bp.source.ι (genericPoint bp.source.toScheme) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion bp.source.ι
  have htgt_gen : bp.target.ι (genericPoint bp.target.toScheme) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion bp.target.ι
  have hiso_gen : bp.iso.hom (genericPoint bp.source.toScheme) = genericPoint bp.target.toScheme :=
    genericPoint_eq_of_isOpenImmersion bp.iso.hom
  have hf_gen : f (genericPoint X) = genericPoint Y := by
    rw [← hsrc_gen, ← Scheme.Hom.comp_apply, ← hbp_over', Scheme.Hom.comp_apply, hiso_gen, htgt_gen]
  have hf_stalk_iso : IsIso (f.stalkMap (genericPoint X)) := by
    have hcomp_iso : IsIso ((bp.source.ι ≫ f).stalkMap (genericPoint bp.source.toScheme)) := by
      rw [← hbp_over', Scheme.Hom.stalkMap_comp]
      have h_tgt_iso : IsIso (bp.target.ι.stalkMap (bp.iso.hom (genericPoint bp.source.toScheme))) :=
        LocallyRingedSpace.IsOpenImmersion.stalk_iso bp.target.ι.toLRSHom _
      have : IsOpenImmersion bp.iso.hom := inferInstance
      have h_iso_iso : IsIso (bp.iso.hom.stalkMap (genericPoint bp.source.toScheme)) :=
        LocallyRingedSpace.IsOpenImmersion.stalk_iso bp.iso.hom.toLRSHom _
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h_tgt_iso h_iso_iso
    rw [Scheme.Hom.stalkMap_comp] at hcomp_iso
    have h_src_iso : IsIso (bp.source.ι.stalkMap (genericPoint bp.source.toScheme)) :=
      LocallyRingedSpace.IsOpenImmersion.stalk_iso bp.source.ι.toLRSHom _
    have h1 : IsIso (f.stalkMap (bp.source.ι (genericPoint bp.source.toScheme))) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h_src_iso hcomp_iso
    exact hsrc_gen ▸ h1
  let iso_YX : Y.functionField ≅ X.functionField :=
    Y.presheaf.stalkCongr (.of_eq hf_gen.symm) ≪≫ asIso (f.stalkMap (genericPoint X))
  let : Algebra R_ex Y.functionField :=
    ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.toAlgebra
  have hY_frac : IsFractionRing R_ex Y.functionField :=
    functionField_isFractionRing_of_affine (CommRingCat.of R_ex)
  let e_YK : Y.functionField ≃+* K_ex :=
    (IsLocalization.algEquiv (nonZeroDivisors R_ex) Y.functionField K_ex).toRingEquiv
  let e_YK_iso : Y.functionField ≅ CommRingCat.of K_ex :=
    { hom := CommRingCat.ofHom e_YK.toRingHom
      inv := CommRingCat.ofHom e_YK.symm.toRingHom
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x => e_YK.symm_apply_apply x)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => e_YK.apply_symm_apply x) }
  let eK_iso : X.functionField ≅ CommRingCat.of K_ex := iso_YX.symm ≪≫ e_YK_iso
  let eK : X.functionField ≃+* K_ex := eK_iso.commRingCatIsoToRingEquiv
  have hspec_comm : ∀ r : R_ex,
      eK_iso.hom ((f.stalkMap (genericPoint X))
        ((Y.presheaf.stalkCongr (.of_eq hf_gen.symm)).hom
          (Y.presheaf.germ ⊤ (genericPoint Y) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r)))) = R_ex_to_K_ex r := by
    intro r
    have h1 : (f.stalkMap (genericPoint X))
        ((Y.presheaf.stalkCongr (.of_eq hf_gen.symm)).hom
          (Y.presheaf.germ ⊤ (genericPoint Y) trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r))) =
        iso_YX.hom (Y.presheaf.germ ⊤ (genericPoint Y) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r)) := rfl
    rw [h1]
    have hcancel : iso_YX.inv (iso_YX.hom (Y.presheaf.germ ⊤ (genericPoint Y) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r))) =
        Y.presheaf.germ ⊤ (genericPoint Y) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r) := by
      change (iso_YX.hom ≫ iso_YX.inv) _ = _
      rw [iso_YX.hom_inv_id]; rfl
    change e_YK (iso_YX.inv (iso_YX.hom _)) = _
    rw [hcancel]
    exact (IsLocalization.algEquiv (nonZeroDivisors R_ex) Y.functionField K_ex).commutes r
  have hcompat : ∀ (W : X.Opens) [Nonempty W] (r : R_ex),
      eK (X.germToFunctionField W
        ((f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r))) =
        R_ex_to_K_ex r := by
    intro W _ r
    rw [← hspec_comm r]
    change eK_iso.hom _ = eK_iso.hom _
    congr 1
    have hgenW : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
    have hst := Scheme.Hom.germ_stalkMap_apply f (⊤ : Y.Opens) (genericPoint X) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r)
    have htoStalk : (Y.presheaf.stalkCongr (.of_eq hf_gen.symm)).hom
        (Y.presheaf.germ ⊤ (genericPoint Y) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv r)) =
        Y.presheaf.germ ⊤ (f (genericPoint X)) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r) := by
      change (Y.presheaf.stalkSpecializes (specializes_of_eq hf_gen))
        (Y.presheaf.germ ⊤ (genericPoint Y) trivial ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r)) = _
      exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    rw [htoStalk, hst]
    have hres : X.presheaf.germ W (genericPoint X) hgenW
        ((f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r)) =
        X.presheaf.germ (f ⁻¹ᵁ ⊤) (genericPoint X) trivial
          ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R_ex)).inv.hom r)) := by
      have hle : W ≤ f ⁻¹ᵁ ⊤ := le_top
      have hmap : f.appLE ⊤ W le_top = f.app ⊤ ≫ X.presheaf.map (homOfLE hle).op := rfl
      rw [hmap]
      exact X.presheaf.germ_res_apply (homOfLE hle) (genericPoint X) hgenW _
    exact hres
  exact contradiction_of_desingularization_iso ringKrullDim_eq_of_isIntegral
    regularLocalRing_isIntegrallyClosed_and_dvd trdeg_bound_K_ex uK_eq_div vK_eq_div
    no_integral_splitting_K_ex mayerVietoris_surj_of_subsingleton_H1 f hreg hH1
    eK_iso hf_gen hspec_comm hcompat

end Part3B

end MainProof

end OMA_mo_339825_Proof

open OMA_mo_339825_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339825.main) := by
  intro h
  have hfix : OMA.S_mo_339825.HasRationalSingularity (FixedPoints.subring R_ex G_ex) :=
    hasRationalSingularity_fixedPoints fixedPointsEquivA isRegularLocalRing_stalk_Spec_A
      subsingleton_H1_of_isLocalRing
  have hrat : OMA.S_mo_339825.HasRationalSingularity R_ex :=
    h R_ex ringKrullDim_R_ex odd_ringChar_residueField_R_ex G_ex ⟨MulEquiv.refl _⟩ hfix
  exact not_hasRationalSingularity_R_ex ringKrullDim_eq_of_isIntegral
    Part2A.regularLocalRing_isDomain Part2A.regularLocalRing_isIntegrallyClosed_and_dvd
    trdeg_bound_K_ex uK_eq_div vK_eq_div no_integral_splitting_K_ex
    mayerVietoris_surj_of_subsingleton_H1 hrat
