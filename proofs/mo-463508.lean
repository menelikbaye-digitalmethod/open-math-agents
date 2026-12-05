import OMAStatements.S_mo_463508
import Mathlib

namespace MO463508Proof

private lemma range_mulLeft_eq_span {R : Type} [CommRing R] (a : R) :
    LinearMap.range (LinearMap.mulLeft R a) = Ideal.span ({a} : Set R) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Ideal.mem_span_singleton, dvd_def]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

private lemma natCard_quot_mul_natCard_eq {R : Type} [CommRing R] (I : Ideal R) :
    Nat.card (R ⧸ I) * Nat.card I = Nat.card R := by
  have e : (R ⧸ I) ≃ (R ⧸ I.toAddSubgroup) :=
    Quotient.congrRight fun x y => by
      change I.quotientRel x y ↔ QuotientAddGroup.leftRel I.toAddSubgroup x y
      rw [Submodule.quotientRel_def, QuotientAddGroup.leftRel_apply]
      constructor
      · intro h
        have h' : -(x - y) ∈ I := I.neg_mem h
        simpa [sub_eq_add_neg, add_comm] using h'
      · intro h
        have h' : -(-x + y) ∈ I := I.neg_mem h
        simpa [sub_eq_add_neg, add_comm] using h'
  rw [Nat.card_congr e]
  simpa [AddSubgroup.index] using I.toAddSubgroup.index_mul_card

private lemma self_injective_of_finite_pir (R : Type) [CommRing R] [Finite R]
    [IsPrincipalIdealRing R] : Module.Injective R R := by
  apply Module.Baer.injective
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  change I = Ideal.span ({a} : Set R) at ha
  have ha_mem : a ∈ I := by
    rw [ha]
    exact Ideal.subset_span rfl
  let b : R := g ⟨a, ha_mem⟩
  have h_ann : ∀ r : R, r * a = 0 → r * b = 0 := by
    intro r hra
    have h1 : r • (⟨a, ha_mem⟩ : I) = 0 := Subtype.ext hra
    calc
      r * b = r • g ⟨a, ha_mem⟩ := rfl
      _ = g (r • ⟨a, ha_mem⟩) := (g.map_smul r _).symm
      _ = g 0 := by rw [h1]
      _ = 0 := g.map_zero
  let J : Ideal R := Ideal.span ({a, b} : Set R)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal J).principal
  change J = Ideal.span ({d} : Set R) at hd
  have ha_in_d : a ∈ Ideal.span ({d} : Set R) := by
    rw [← hd]
    exact Ideal.subset_span (Set.mem_insert a {b})
  have hb_in_d : b ∈ Ideal.span ({d} : Set R) := by
    rw [← hd]
    exact Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  have h_le : Ideal.span ({a} : Set R) ≤ Ideal.span ({d} : Set R) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_in_d)
  have hker : LinearMap.ker (LinearMap.mulLeft R a) = LinearMap.ker (LinearMap.mulLeft R d) := by
    ext r
    simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]
    constructor
    · intro hra
      have hd_mem : d ∈ J := by
        rw [hd]
        exact Ideal.subset_span rfl
      rw [show J = Ideal.span ({a, b} : Set R) from rfl, Ideal.mem_span_pair] at hd_mem
      obtain ⟨u, v, huv⟩ := hd_mem
      have hra' : r * a = 0 := by rw [mul_comm]; exact hra
      have hrb' : r * b = 0 := h_ann r hra'
      calc
        d * r = (u * a + v * b) * r := by rw [← huv]
        _ = u * (r * a) + v * (r * b) := by ring
        _ = 0 := by rw [hra', hrb']; ring
    · intro hrd
      rw [Ideal.mem_span_singleton] at ha_in_d
      obtain ⟨s, hs⟩ := ha_in_d
      calc
        a * r = (d * s) * r := by rw [hs]
        _ = (d * r) * s := by ring
        _ = 0 := by rw [hrd, zero_mul]
  have hcard_a : Nat.card (R ⧸ LinearMap.ker (LinearMap.mulLeft R a)) =
      Nat.card (Ideal.span ({a} : Set R)) := by
    rw [← range_mulLeft_eq_span a]
    exact Nat.card_congr (LinearMap.quotKerEquivRange (LinearMap.mulLeft R a)).toEquiv
  have hcard_d : Nat.card (R ⧸ LinearMap.ker (LinearMap.mulLeft R d)) =
      Nat.card (Ideal.span ({d} : Set R)) := by
    rw [← range_mulLeft_eq_span d]
    exact Nat.card_congr (LinearMap.quotKerEquivRange (LinearMap.mulLeft R d)).toEquiv
  have hcard_eq : Nat.card (Ideal.span ({a} : Set R)) = Nat.card (Ideal.span ({d} : Set R)) := by
    rw [← hcard_a, ← hcard_d, hker]
  have hbij : Function.Bijective (Submodule.inclusion h_le) :=
    (Submodule.inclusion_injective h_le).bijective_of_nat_card_le (le_of_eq hcard_eq.symm)
  obtain ⟨⟨x, hx⟩, hxb⟩ := hbij.2 ⟨b, hb_in_d⟩
  have hb_in_a : b ∈ Ideal.span ({a} : Set R) := by
    have : x = b := congrArg Subtype.val hxb
    rwa [← this]
  rw [Ideal.mem_span_singleton] at hb_in_a
  obtain ⟨c, hc⟩ := hb_in_a
  refine ⟨LinearMap.mulLeft R c, fun x hx => ?_⟩
  have hx' : x ∈ Ideal.span ({a} : Set R) := by rwa [← ha]
  rw [Ideal.mem_span_singleton] at hx'
  obtain ⟨r, rfl⟩ := hx'
  have hsmul : r • (⟨a, ha_mem⟩ : I) = ⟨a * r, hx⟩ := Subtype.ext (by simp [mul_comm])
  calc
    LinearMap.mulLeft R c (a * r) = r * (a * c) := by
      simp only [LinearMap.mulLeft_apply]; ring
    _ = r * b := by rw [← hc]
    _ = r • g ⟨a, ha_mem⟩ := rfl
    _ = g (r • ⟨a, ha_mem⟩) := (g.map_smul r _).symm
    _ = g ⟨a * r, hx⟩ := by rw [hsmul]

private lemma length_dual_eq_add_of_submodule {R : Type} [CommRing R] [Finite R]
    [IsPrincipalIdealRing R] {M : Type} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Module.length R (M →ₗ[R] R) =
      Module.length R ((M ⧸ N) →ₗ[R] R) + Module.length R (N →ₗ[R] R) := by
  let pStar : ((M ⧸ N) →ₗ[R] R) →ₗ[R] (M →ₗ[R] R) :=
    { toFun := fun f => f.comp N.mkQ
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun r f => by ext x; rfl }
  let iStar : (M →ₗ[R] R) →ₗ[R] (N →ₗ[R] R) :=
    { toFun := fun f => f.comp N.subtype
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun r f => by ext x; rfl }
  have hp : Function.Injective pStar := by
    intro f g hfg
    ext m
    exact LinearMap.congr_fun hfg m
  have hi : Function.Surjective iStar := by
    intro h
    have hinj := self_injective_of_finite_pir R
    obtain ⟨f, hf⟩ := hinj.out N.subtype N.injective_subtype h
    exact ⟨f, by ext x; exact hf x⟩
  have hex : Function.Exact pStar iStar := by
    intro f
    constructor
    · intro hf
      have hle : N ≤ LinearMap.ker f := by
        intro x hx
        exact LinearMap.congr_fun hf ⟨x, hx⟩
      refine ⟨N.liftQ f hle, ?_⟩
      ext m
      rfl
    · rintro ⟨g, rfl⟩
      ext ⟨x, hx⟩
      change g (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
  exact Module.length_eq_add_of_exact pStar iStar hp hi hex

private lemma length_dual_of_simple {R : Type} [CommRing R] [Finite R] [IsPrincipalIdealRing R]
    {S : Type} [AddCommGroup S] [Module R S] (hS : IsSimpleModule R S) :
    Module.length R (S →ₗ[R] R) = 1 := by
  have : IsSimpleOrder (Submodule R S) := (isSimpleModule_iff R S).mp hS
  have hntS : Nontrivial S := by
    have hbot : (⊥ : Submodule R S) ≠ ⊤ := bot_ne_top
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hbot
    ext x
    simp [Subsingleton.elim x 0]
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let ψ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s₀
  have hrange_ne : LinearMap.range ψ ≠ ⊥ := by
    intro h
    have hmem : s₀ ∈ LinearMap.range ψ := ⟨1, by simp [ψ]⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hs₀ hmem
  have hrange_top : LinearMap.range ψ = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range ψ)).resolve_left hrange_ne
  have hψ_surj : Function.Surjective ψ := LinearMap.range_eq_top.mp hrange_top
  let m : Ideal R := LinearMap.ker ψ
  let eS : (R ⧸ m) ≃ₗ[R] S := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  have h1_not_m : (1 : R) ∉ m := by
    intro h1
    have : ψ 1 = 0 := h1
    simp [ψ] at this
    exact hs₀ this
  have hm_max : m.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨?_, ?_⟩
    · intro htop
      exact h1_not_m (by rw [htop]; trivial)
    · intro I hlt
      obtain ⟨r, hrI, hrm⟩ := SetLike.exists_of_lt hlt
      have hmap_ne : Submodule.map ψ I ≠ ⊥ := by
        intro hbot
        have hmem : ψ r ∈ Submodule.map ψ I := ⟨r, hrI, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hrm hmem
      have hmap_top : Submodule.map ψ I = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (Submodule.map ψ I)).resolve_left hmap_ne
      have hs₀_mem : s₀ ∈ Submodule.map ψ I := by rw [hmap_top]; trivial
      obtain ⟨t, htI, hψt⟩ := hs₀_mem
      have h1t : (1 - t) ∈ m := by
        change ψ (1 - t) = 0
        rw [map_sub, hψt]
        simp [ψ]
      have h1I : (1 : R) ∈ I := by
        have := I.add_mem htI (hlt.le h1t)
        simpa using this
      exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal m).principal
  change m = Ideal.span ({p} : Set R) at hp
  let K : Ideal R := LinearMap.ker (LinearMap.mulLeft R p)
  have hpm : p ∈ m := by
    rw [hp]
    exact Ideal.subset_span rfl
  let e1 : ((R ⧸ m) →ₗ[R] R) ≃ₗ[R] K :=
    { toFun := fun f =>
        ⟨f (Submodule.Quotient.mk 1), by
          change p * f (Submodule.Quotient.mk 1) = 0
          calc
            p * f (Submodule.Quotient.mk 1) = f (p • Submodule.Quotient.mk 1) :=
              (f.map_smul p _).symm
            _ = f (Submodule.Quotient.mk p) := by
              congr 1
              change Submodule.Quotient.mk (p * 1) = Submodule.Quotient.mk p
              rw [mul_one]
            _ = f 0 := by rw [(Submodule.Quotient.mk_eq_zero m).mpr hpm]
            _ = 0 := map_zero f⟩
      map_add' := fun f g => by ext; rfl
      map_smul' := fun r f => by ext; rfl
      invFun := fun k =>
        m.liftQ (LinearMap.mulRight R k.1) (by
          intro x hx
          change x * k.1 = 0
          have hx' : x ∈ Ideal.span ({p} : Set R) := by rwa [← hp]
          rw [Ideal.mem_span_singleton] at hx'
          obtain ⟨r, rfl⟩ := hx'
          have hk : p * k.1 = 0 := k.2
          calc
            (p * r) * k.1 = r * (p * k.1) := by ring
            _ = 0 := by rw [hk, mul_zero])
      left_inv := fun f => LinearMap.ext fun q => by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m q
        change r * f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk r)
        calc
          r * f (Submodule.Quotient.mk 1) = f (r • Submodule.Quotient.mk 1) :=
            (f.map_smul r _).symm
          _ = f (Submodule.Quotient.mk r) := by
            congr 1
            change Submodule.Quotient.mk (r * 1) = Submodule.Quotient.mk r
            rw [mul_one]
      right_inv := fun k => by
        ext
        change (1 : R) * k.1 = k.1
        rw [one_mul] }
  have hcard_RK : Nat.card (R ⧸ K) = Nat.card m := by
    have h1 : Nat.card (R ⧸ K) = Nat.card (LinearMap.range (LinearMap.mulLeft R p)) :=
      Nat.card_congr (LinearMap.quotKerEquivRange (LinearMap.mulLeft R p)).toEquiv
    rw [h1, range_mulLeft_eq_span p, ← hp]
  have hcard_eq : Nat.card K = Nat.card (R ⧸ m) := by
    have h1 := natCard_quot_mul_natCard_eq K
    have h2 := natCard_quot_mul_natCard_eq m
    rw [hcard_RK] at h1
    have hmul : Nat.card m * Nat.card K = Nat.card m * Nat.card (R ⧸ m) := by
      rw [h1, ← h2, mul_comm]
    have hpos : 0 < Nat.card m := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have : Finite (R ⧸ m) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective m)
  have hntQ : Nontrivial (R ⧸ m) := by
    refine ⟨Submodule.Quotient.mk 1, 0, ?_⟩
    intro h
    exact h1_not_m ((Submodule.Quotient.mk_eq_zero m).mp h)
  have h1ltQ : 1 < Nat.card (R ⧸ m) := Finite.one_lt_card
  have hntK : Nontrivial K := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard_eq]
    exact h1ltQ
  obtain ⟨k, hk⟩ := exists_ne (0 : K)
  let φ : R →ₗ[R] K := LinearMap.toSpanSingleton R K k
  have hm_le_ker : m ≤ LinearMap.ker φ := by
    intro x hx
    have hx' : x ∈ Ideal.span ({p} : Set R) := by rwa [← hp]
    rw [Ideal.mem_span_singleton] at hx'
    obtain ⟨r, rfl⟩ := hx'
    apply Subtype.ext
    change (p * r) * k.1 = 0
    have hpk : p * k.1 = 0 := k.2
    calc
      (p * r) * k.1 = r * (p * k.1) := by ring
      _ = 0 := by rw [hpk, mul_zero]
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ LinearMap.ker φ := by rw [htop]; trivial
    have : φ 1 = 0 := h1
    simp [φ] at this
    exact hk this
  have hker_eq : LinearMap.ker φ = m :=
    (hm_max.eq_of_le hker_ne_top hm_le_ker).symm
  let φ' : (R ⧸ m) →ₗ[R] K := m.liftQ φ hm_le_ker
  have hφ'_inj : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m q
    have hr : r ∈ LinearMap.ker φ := hq
    rw [hker_eq] at hr
    exact (Submodule.Quotient.mk_eq_zero m).mpr hr
  have hφ'_bij : Function.Bijective φ' :=
    hφ'_inj.bijective_of_nat_card_le (le_of_eq hcard_eq)
  let e2 : (R ⧸ m) ≃ₗ[R] K := LinearEquiv.ofBijective φ' hφ'_bij
  let eDual : (S →ₗ[R] R) ≃ₗ[R] ((R ⧸ m) →ₗ[R] R) :=
    { toFun := fun f => f.comp eS.toLinearMap
      map_add' := fun f g => LinearMap.ext fun _ => rfl
      map_smul' := fun r f => LinearMap.ext fun _ => rfl
      invFun := fun g => g.comp eS.symm.toLinearMap
      left_inv := fun f => LinearMap.ext fun x => by simp
      right_inv := fun g => LinearMap.ext fun x => by simp }
  let eTotal : (S →ₗ[R] R) ≃ₗ[R] S := eDual.trans (e1.trans (e2.symm.trans eS))
  rw [eTotal.length_eq, Module.length_eq_one_iff]
  exact hS

private lemma length_dual_eq_of_length_eq_nat {R : Type} [CommRing R] [Finite R]
    [IsPrincipalIdealRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      Module.length R M = (n : ℕ∞) → Module.length R (M →ₗ[R] R) = (n : ℕ∞) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ hlen
    by_cases h0 : n = 0
    · subst h0
      have hsub : Subsingleton M := Module.length_eq_zero_iff.mp hlen
      have : Subsingleton (M →ₗ[R] R) :=
        ⟨fun f g => by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact Module.length_eq_zero_iff.mpr inferInstance
    · by_cases h1 : n = 1
      · subst h1
        have hS : IsSimpleModule R M := Module.length_eq_one_iff.mp hlen
        exact length_dual_of_simple hS
      · have hnt : Nontrivial M :=
          Module.length_pos_iff.mp (by rw [hlen]; exact_mod_cast (Nat.pos_of_ne_zero h0))
        have hns : ¬ IsSimpleModule R M := by
          rw [← Module.length_eq_one_iff, hlen]
          exact_mod_cast h1
        have hbot_ne_top : (⊥ : Submodule R M) ≠ ⊤ := by
          intro h
          obtain ⟨x, hx⟩ := exists_ne (0 : M)
          have : x ∈ (⊥ : Submodule R M) := by rw [h]; trivial
          exact hx ((Submodule.mem_bot R).mp this)
        have hexists : ∃ N : Submodule R M, N ≠ ⊥ ∧ N ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hns
          rw [isSimpleModule_iff]
          have : Nontrivial (Submodule R M) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
          exact ⟨fun N => by
            by_cases hN : N = ⊥
            · exact Or.inl hN
            · exact Or.inr (hall N hN)⟩
        obtain ⟨N, hNbot, hNtop⟩ := hexists
        have hntN : Nontrivial N := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          apply hNbot
          ext x
          simp only [Submodule.mem_bot]
          exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 0),
            fun hx => hx ▸ N.zero_mem⟩
        have hntQ : Nontrivial (M ⧸ N) := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          apply hNtop
          ext x
          simp only [Submodule.mem_top, iff_true]
          exact (Submodule.Quotient.mk_eq_zero N).mp (Subsingleton.elim (Submodule.Quotient.mk x) 0)
        have hposN : 0 < Module.length R N := Module.length_pos_iff.mpr hntN
        have hposQ : 0 < Module.length R (M ⧸ N) := Module.length_pos_iff.mpr hntQ
        have hadd : Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
          Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
            (LinearMap.exact_subtype_mkQ N)
        have hadd_n : Module.length R N + Module.length R (M ⧸ N) = (n : ℕ∞) := by
          rw [← hadd, hlen]
        have hN_ne_top : Module.length R N ≠ ⊤ := by
          intro htop
          rw [htop, top_add] at hadd_n
          exact ENat.top_ne_natCast n hadd_n
        have hQ_ne_top : Module.length R (M ⧸ N) ≠ ⊤ := by
          intro htop
          rw [htop, add_top] at hadd_n
          exact ENat.top_ne_natCast n hadd_n
        lift Module.length R N to ℕ using hN_ne_top with a ha
        lift Module.length R (M ⧸ N) to ℕ using hQ_ne_top with b hb
        have hab : a + b = n := by
          have : ((a + b : ℕ) : ℕ∞) = (n : ℕ∞) := by
            push_cast
            exact hadd_n
          exact_mod_cast this
        have ha_pos : 0 < a := by exact_mod_cast hposN
        have hb_pos : 0 < b := by exact_mod_cast hposQ
        have ha_lt : a < n := by omega
        have hb_lt : b < n := by omega
        have hdualN : Module.length R (N →ₗ[R] R) = (a : ℕ∞) := ih a ha_lt N ha.symm
        have hdualQ : Module.length R ((M ⧸ N) →ₗ[R] R) = (b : ℕ∞) := ih b hb_lt (M ⧸ N) hb.symm
        rw [length_dual_eq_add_of_submodule N, hdualQ, hdualN]
        norm_cast
        omega

private lemma length_ne_top_of_finite (R : Type) [CommRing R] [Finite R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R M ≠ ⊤ := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hsurj : Function.Surjective (Fintype.linearCombination R f) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hf]
  have : Finite M := Finite.of_surjective _ hsurj
  have : Finite (Submodule R M) :=
    Finite.of_injective (fun N : Submodule R M => (N : Set M)) SetLike.coe_injective
  have hNoeth : IsNoetherian R M := by
    rw [isNoetherian_iff']
    exact inferInstance
  have hArt : IsArtinian R M := by
    rw [isArtinian_iff]
    exact Finite.wellFounded_of_trans_of_irrefl _
  rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨hNoeth, hArt⟩

end MO463508Proof

theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  intro R _ _ _ M _ _ _
  have hne : Module.length R M ≠ ⊤ := MO463508Proof.length_ne_top_of_finite R M
  lift Module.length R M to ℕ using hne with n hn
  exact MO463508Proof.length_dual_eq_of_length_eq_nat n M hn.symm
