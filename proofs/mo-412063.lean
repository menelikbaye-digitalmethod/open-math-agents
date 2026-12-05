import OMAStatements.S_mo_412063

namespace OMA.P_mo_412063

universe u v w

open Ideal Submodule RingTheory.Sequence CategoryTheory Abelian Pointwise

section LocalIntegral

private lemma algebraMap_mem_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
  have hne : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
      htop ▸ Submodule.mem_top
    have hmul_mem : ∀ y ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S),
        ∀ s : S, s * y ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R S) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        intro s
        obtain ⟨r', hr', rfl⟩ := hz
        rw [mul_comm s (algebraMap R S r'), ← smul_eq_mul, algebraMap_smul]
        exact Submodule.smul_mem_smul hr' Submodule.mem_top
      | zero => intro s; simp
      | add a b _ _ ha hb =>
        intro s
        rw [mul_add]
        exact Submodule.add_mem _ (ha s) (hb s)
      | smul t a _ ha =>
        intro s
        change s * (t * a) ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R S)
        rw [← mul_assoc]
        exact ha (s * t)
    have hsmul : (⊤ : Submodule R S) = IsLocalRing.maximalIdeal R • (⊤ : Submodule R S) :=
      (Submodule.eq_top_iff'.mpr fun x => by simpa using hmul_mem 1 h1 x).symm
    exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _) hsmul
  exact IsLocalRing.le_maximalIdeal hne (Ideal.mem_map_of_mem _ hr)

private lemma exists_pow_le_map_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [Module.Finite R S] :
    ∃ e : ℕ, IsLocalRing.maximalIdeal S ^ e ≤
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
  have hInt : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hrad : IsLocalRing.maximalIdeal S ≤
      ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hP⟩ => ?_
    have hcomap_max : (P.comap (algebraMap R S)).IsMaximal := by
      have hle : IsLocalRing.maximalIdeal R ≤ P.comap (algebraMap R S) :=
        Ideal.map_le_iff_le_comap.mp hIP
      have heq : IsLocalRing.maximalIdeal R = P.comap (algebraMap R S) :=
        (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.comap_ne_top _ hP.ne_top) hle
      rw [← heq]
      exact IsLocalRing.maximalIdeal.isMaximal R
    have hPmax : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' (algebraMap R S) hInt.isIntegral P hcomap_max
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hPmax).symm
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal S))

private lemma smul_top_lt_top_of_nontrivial {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
  lt_of_le_of_ne le_top
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)).symm

end LocalIntegral

section Depth

private def HasRegSeq (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (k : ℕ) : Prop :=
  ∃ rs : List R, rs.length = k ∧
    (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ IsRegular M rs

private lemma hasRegSeq_S_of_R {R S M : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {k : ℕ} (h : HasRegSeq R M k) : HasRegSeq S M k := by
  obtain ⟨rs, hlen, hmem, hreg⟩ := h
  refine ⟨rs.map (algebraMap R S), by simpa using hlen, ?_, ?_⟩
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact algebraMap_mem_maximalIdeal (hmem r hr)
  · refine (AddEquiv.isRegular_congr (e := AddEquiv.refl M) ?_).mp hreg
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x =>
      (algebraMap_smul S r x).symm)

private lemma quotSMulTop_algebraMap_isRegular_iff {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (r : R) (rs : List R) :
    IsRegular (QuotSMulTop (algebraMap R S r) M) rs ↔
      IsRegular (QuotSMulTop r M) rs := by
  have hsub : (r • (⊤ : Submodule R M)).toAddSubgroup =
      (algebraMap R S r • (⊤ : Submodule S M)).toAddSubgroup := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, algebraMap_smul]
  let e : QuotSMulTop r M ≃+ QuotSMulTop (algebraMap R S r) M :=
    QuotientAddGroup.congr _ _ (AddEquiv.refl M) (by simpa using hsub)
  symm
  refine AddEquiv.isRegular_congr (e := e) (List.forall₂_same.mpr fun a _ q => ?_)
  induction q using Submodule.Quotient.induction_on with
  | H x => rfl

private lemma hasRegSeq_quot_of_hasRegSeq {S : Type*} {M : Type v}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Small.{v} S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M]
    {n : ℕ} (h : HasRegSeq S M (n + 1)) {s : S}
    (hs_mem : s ∈ IsLocalRing.maximalIdeal S) (hs_reg : IsSMulRegular M s) :
    HasRegSeq S (QuotSMulTop s M) n := by
  have hsmulS : IsLocalRing.maximalIdeal S • (⊤ : Submodule S M) < ⊤ :=
    smul_top_lt_top_of_nontrivial
  let Mc : ModuleCat.{v} S := ModuleCat.of S M
  have hExtS : ∀ i < n + 1,
      Subsingleton (Ext (ModuleCat.of S (Shrink.{v} (S ⧸ IsLocalRing.maximalIdeal S))) Mc i) := by
    refine ((ModuleCat.exists_isRegular_tfae (IsLocalRing.maximalIdeal S) (n + 1)
      Mc hsmulS).out 3 1).mp ?_
    obtain ⟨ss, hlen, hmem, hreg⟩ := h
    exact ⟨ss, hlen, hmem, hreg⟩
  have hs_reg' : IsSMulRegular Mc s := hs_reg
  have hExtS' : ∀ i < n,
      Subsingleton (Ext (ModuleCat.of S (Shrink.{v} (S ⧸ IsLocalRing.maximalIdeal S)))
        (ModuleCat.of S (QuotSMulTop s M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExtS i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExtS (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃'
        (ModuleCat.of S (Shrink.{v} (S ⧸ IsLocalRing.maximalIdeal S)))
        hs_reg'.smulShortComplex_shortExact) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  have hsmulS' : IsLocalRing.maximalIdeal S • (⊤ : Submodule S (QuotSMulTop s M)) < ⊤ := by
    refine lt_of_le_of_ne le_top fun eq => ?_
    absurd congrArg (Submodule.comap (Submodule.mkQ _)) eq
    simpa [Submodule.comap_smul_top_of_surjective (IsLocalRing.maximalIdeal S) _
      (Submodule.mkQ_surjective _),
      Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hs_mem),
      ← Submodule.ideal_span_singleton_smul] using hsmulS.ne
  have _ : Module.Finite S (QuotSMulTop s M) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact ((ModuleCat.exists_isRegular_tfae (IsLocalRing.maximalIdeal S) n
    (ModuleCat.of S (QuotSMulTop s M)) hsmulS').out 1 3).mp hExtS'

private lemma hasRegSeq_R_of_S_aux {R : Type u} {S : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Finite R S]
    [Small.{max u v w} R] [Small.{max u v w} S] :
    ∀ (k : ℕ) (M : Type (max u v w)) [AddCommGroup M] [Module R M] [Module S M]
      [IsScalarTower R S M] [Module.Finite S M],
      HasRegSeq S M k → HasRegSeq R M k := by
  obtain ⟨e, he⟩ := exists_pow_le_map_maximalIdeal (R := R) (S := S)
  intro k
  induction k with
  | zero =>
    intro M _ _ _ _ _ ⟨ss, hlen, _, hreg⟩
    have hne : Nontrivial M := by
      rw [← Submodule.nontrivial_iff S]
      exact nontrivial_of_ne _ _ hreg.top_ne_smul
    exact ⟨[], rfl, fun _ h => by simp at h, IsRegular.nil R M⟩
  | succ n ih =>
    intro M _ _ _ _ _ hS_full
    obtain ⟨ss, hlen, hmem, hreg⟩ := hS_full
    obtain ⟨s₀, ss', rfl, _⟩ := List.length_eq_succ_iff.mp hlen
    have hnt : Nontrivial M := by
      rw [← Submodule.nontrivial_iff S]
      exact nontrivial_of_ne _ _ hreg.top_ne_smul
    have hFinRM : Module.Finite R M := Module.Finite.trans S M
    have hsmulR : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
      @smul_top_lt_top_of_nontrivial R M _ _ _ _ hFinRM hnt
    by_cases hR1 : ∃ r ∈ IsLocalRing.maximalIdeal R, IsSMulRegular M r
    · obtain ⟨r, hr, hr_reg⟩ := hR1
      have hs_mem : algebraMap R S r ∈ IsLocalRing.maximalIdeal S :=
        algebraMap_mem_maximalIdeal hr
      have hs_reg : IsSMulRegular M (algebraMap R S r) := by
        intro x y hxy
        apply hr_reg
        simpa [algebraMap_smul] using hxy
      have hS' : HasRegSeq S (QuotSMulTop (algebraMap R S r) M) n :=
        hasRegSeq_quot_of_hasRegSeq ⟨s₀ :: ss', hlen, hmem, hreg⟩ hs_mem hs_reg
      let M' := QuotSMulTop (algebraMap R S r) M
      have hFin' : Module.Finite S M' := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
      obtain ⟨rs, rslen, rsmem, rsreg⟩ := ih M' hS'
      refine ⟨r :: rs, by simpa using rslen, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hr
        · exact rsmem a ha'
      · rw [isRegular_cons_iff]
        refine ⟨hr_reg, ?_⟩
        exact (quotSMulTop_algebraMap_isRegular_iff r rs).mp rsreg
    · exfalso
      have hnoR1 : ¬ ∃ rs : List R, rs.length = 1 ∧
          (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ IsRegular M rs := by
        rintro ⟨rs, hlen1, hmem1, hreg1⟩
        obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hlen1
        exact hR1 ⟨r, hmem1 r (by simp), ((isRegular_cons_iff M r []).mp hreg1).1⟩
      have hnotExt : ¬ ∀ i < 1,
          Subsingleton (Ext (ModuleCat.of R (Shrink.{max u v w} (R ⧸ IsLocalRing.maximalIdeal R)))
            (ModuleCat.of R M) i) := by
        intro hExt
        exact hnoR1 (((ModuleCat.exists_isRegular_tfae (IsLocalRing.maximalIdeal R) 1
          (ModuleCat.of R M) hsmulR).out 1 3).mp hExt)
      obtain ⟨i, hi_all⟩ := not_forall.mp hnotExt
      obtain ⟨hi, hns⟩ := Classical.not_imp.mp hi_all
      obtain rfl : i = 0 := by omega
      have hns0 : ¬ Subsingleton (Shrink.{max u v w} (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] M) := by
        intro hs
        apply hns
        have hHom : Subsingleton (ModuleCat.of R (Shrink.{max u v w} (R ⧸ IsLocalRing.maximalIdeal R)) ⟶
            ModuleCat.of R M) := ModuleCat.homAddEquiv.injective.subsingleton
        exact Ext.addEquiv₀.injective.subsingleton
      rw [not_subsingleton_iff_nontrivial] at hns0
      obtain ⟨φ, φ_ne⟩ := exists_ne (0 : Shrink.{max u v w} (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] M)
      let eR := Shrink.linearEquiv.{max u v w} R (R ⧸ IsLocalRing.maximalIdeal R)
      let ψ : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] M := φ.comp eR.symm.toLinearMap
      have hψ_ne : ψ ≠ 0 := by
        intro h0
        apply φ_ne
        ext x
        have := LinearMap.congr_fun h0 (eR x)
        simpa [ψ, eR] using this
      let z : M := ψ (Submodule.Quotient.mk 1)
      have hz_ne : z ≠ 0 := by
        intro hz0
        apply hψ_ne
        refine LinearMap.ext fun q => ?_
        induction q using Submodule.Quotient.induction_on with
        | H r =>
          have hmk : (Submodule.Quotient.mk r : R ⧸ IsLocalRing.maximalIdeal R) =
              r • Submodule.Quotient.mk 1 := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          rw [hmk, map_smul]
          change r • z = 0
          rw [hz0, smul_zero]
      have hz_ann_R : ∀ r ∈ IsLocalRing.maximalIdeal R, r • z = 0 := by
        intro r hr
        rw [← map_smul]
        have hq : r • (Submodule.Quotient.mk 1 : R ⧸ IsLocalRing.maximalIdeal R) = 0 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
          exact hr
        rw [hq, map_zero]
      have hz_ann_map : ∀ x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S), x • z = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨r, hr, rfl⟩ := hy
          rw [algebraMap_smul]
          exact hz_ann_R r hr
        | zero => simp
        | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
        | smul s a _ ha =>
          change (s * a) • z = 0
          rw [mul_smul, ha, smul_zero]
      have hpow : ∃ j : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal S ^ j, x • z = 0 :=
        ⟨e, fun x hx => hz_ann_map x (he hx)⟩
      classical
      let j := Nat.find hpow
      have hj : ∀ x ∈ IsLocalRing.maximalIdeal S ^ j, x • z = 0 := Nat.find_spec hpow
      have hj_pos : 0 < j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        have h1 := hj 1 (by simp [hjz])
        rw [one_smul] at h1
        exact hz_ne h1
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      have hm_lt : m < j := by omega
      have hnotm : ¬ ∀ x ∈ IsLocalRing.maximalIdeal S ^ m, x • z = 0 :=
        Nat.find_min hpow hm_lt
      push Not at hnotm
      obtain ⟨y, hy_mem, hy_ne⟩ := hnotm
      have hs0_reg : IsSMulRegular M s₀ := ((isRegular_cons_iff M s₀ ss').mp hreg).1
      have hs0_mem : s₀ ∈ IsLocalRing.maximalIdeal S := hmem s₀ (by simp)
      have hs0_ann : s₀ • (y • z) = 0 := by
        rw [← mul_smul]
        apply hj
        rw [hm, pow_succ']
        exact Ideal.mul_mem_mul hs0_mem hy_mem
      exact hy_ne (hs0_reg (by simpa using hs0_ann))

private lemma hasRegSeq_R_of_S {R : Type u} {S : Type v} {M : Type w}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Finite R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    {k : ℕ} (h : HasRegSeq S M k) : HasRegSeq R M k := by
  have hSmR : Small.{max u v w} R :=
    ⟨⟨ULift.{max u v w, u} R, ⟨Equiv.ulift.symm⟩⟩⟩
  have hSmS : Small.{max u v w} S :=
    ⟨⟨ULift.{max u v w, v} S, ⟨Equiv.ulift.symm⟩⟩⟩
  let M₀ : Type (max u v w) := ULift.{max u v, w} M
  let eS : M ≃ₗ[S] M₀ := ULift.moduleEquiv.symm
  let eR : M ≃ₗ[R] M₀ := ULift.moduleEquiv.symm
  have hTower : IsScalarTower R S M₀ := IsScalarTower.of_algebraMap_smul fun r x => by
    ext; simp [algebraMap_smul]
  have hFin : Module.Finite S M₀ := Module.Finite.equiv eS
  have hS0 : HasRegSeq S M₀ k := by
    obtain ⟨ss, hlen, hmem, hreg⟩ := h
    exact ⟨ss, hlen, hmem, (eS.isRegular_congr ss).mp hreg⟩
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    @hasRegSeq_R_of_S_aux R S _ _ _ _ _ _ _ _ hSmR hSmS k M₀ _ _ _ hTower hFin hS0
  exact ⟨rs, hlen, hmem, (eR.isRegular_congr rs).mpr hreg⟩

private lemma depth_eq_of_finite {R S M : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Finite R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M] :
    OMA.S_mo_412063.moduleDepth R M = OMA.S_mo_412063.moduleDepth S M := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨rs, hmem, hreg⟩ => ?_
    obtain ⟨ss, hlen, hmemS, hregS⟩ :=
      hasRegSeq_S_of_R (R := R) (S := S) (M := M) ⟨rs, rfl, hmem, hreg⟩
    have hle : (ss.length : ℕ∞) ≤ OMA.S_mo_412063.moduleDepth S M :=
      le_iSup (fun (x : { ss : List S //
          (∀ s ∈ ss, s ∈ IsLocalRing.maximalIdeal S) ∧ IsRegular M ss }) =>
        (x.1.length : ℕ∞)) ⟨ss, hmemS, hregS⟩
    simpa [hlen] using hle
  · refine iSup_le fun ⟨ss, hmem, hreg⟩ => ?_
    obtain ⟨rs, hlen, hmemR, hregR⟩ :=
      hasRegSeq_R_of_S (R := R) (S := S) (M := M) ⟨ss, rfl, hmem, hreg⟩
    have hle : (rs.length : ℕ∞) ≤ OMA.S_mo_412063.moduleDepth R M :=
      le_iSup (fun (x : { rs : List R //
          (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ IsRegular M rs }) =>
        (x.1.length : ℕ∞)) ⟨rs, hmemR, hregR⟩
    simpa [hlen] using hle

end Depth

section Dimension

private lemma exists_prime_chain_over_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ∀ (n : ℕ) (p : Fin (n + 1) → Ideal A), (∀ i, (p i).IsPrime) → StrictMono p →
      ∃ q : Fin (n + 1) → Ideal B, (∀ i, (q i).IsPrime) ∧ StrictMono q ∧
        ∀ i, (q i).comap (algebraMap A B) = p i := by
  intro n
  induction n with
  | zero =>
    intro p hp _
    obtain ⟨Q, _, hQp, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (p 0) (⊥ : Ideal B)
        (by
          rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
          exact bot_le)
    refine ⟨fun _ => Q, fun _ => hQp, ?_, fun i => by fin_cases i; exact hQcomap⟩
    intro i j hij
    omega
  | succ n ih =>
    intro p hp hmono
    let p_init : Fin (n + 1) → Ideal A := fun i => p i.castSucc
    obtain ⟨q_init, hq_prime, hq_mono, hq_comap⟩ :=
      ih p_init (fun i => hp i.castSucc) (fun i j hij => hmono (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hle : (q_init (Fin.last n)).comap (algebraMap A B) ≤ p (Fin.last (n + 1)) := by
      rw [hq_comap (Fin.last n)]
      exact (hmono (Fin.castSucc_lt_last (Fin.last n))).le
    have hpLast : (p (Fin.last (n + 1))).IsPrime := hp (Fin.last (n + 1))
    have hqLast : (q_init (Fin.last n)).IsPrime := hq_prime (Fin.last n)
    obtain ⟨Q_top, hQ_ge, hQ_prime, hQ_comap⟩ :=
      @Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime A _ B _ _ _ (p (Fin.last (n + 1)))
        hpLast (q_init (Fin.last n)) hqLast hle
    refine ⟨Fin.snoc q_init Q_top, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hQ_prime
      · intro j
        simpa using hq_prime j
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · intro hij'
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij'.ne
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        refine lt_of_le_of_lt (hq_mono.monotone (Fin.le_last i')) ?_
        refine lt_of_le_of_ne hQ_ge ?_
        intro heq
        have hcomap_eq : (q_init (Fin.last n)).comap (algebraMap A B) =
            Q_top.comap (algebraMap A B) := congrArg (Ideal.comap (algebraMap A B)) heq
        rw [hq_comap (Fin.last n), hQ_comap] at hcomap_eq
        exact (hmono (Fin.castSucc_lt_last (Fin.last n))).ne hcomap_eq
      · intro j' hij'
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (hij'.trans (Fin.castSucc_lt_last j')))
        simpa using hq_mono (Fin.castSucc_lt_castSucc_iff.mp hij')
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hQ_comap
      · intro j
        simpa using hq_comap j

private lemma ringKrullDim_eq_of_injective_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    obtain ⟨q, hq_prime, hq_mono, _⟩ := exists_prime_chain_over_isIntegral hinj p.length
      (fun i => (p i).asIdeal) (fun i => (p i).isPrime)
      (fun i j hij => p.strictMono hij)
    let q' : LTSeries (PrimeSpectrum B) :=
      ⟨p.length, fun i => ⟨q i, hq_prime i⟩,
        fun i => hq_mono (Fin.lt_def.mpr (Nat.lt_succ_self i))⟩
    exact le_iSup (fun (s : LTSeries (PrimeSpectrum B)) => (s.length : WithBot ℕ∞)) q'
  · exact Order.krullDim_le_of_strictMono
      (fun Q => ⟨Q.asIdeal.comap (algebraMap A B), inferInstance⟩)
      fun Q₁ Q₂ hlt => Ideal.IsIntegral.comap_lt_comap hlt

private lemma supportDim_eq_of_finite {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] [Module.Finite R M] [Nontrivial M] :
    Module.supportDim R M = Module.supportDim S M := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator (R := R) (M := M),
    Module.supportDim_eq_ringKrullDim_quotient_annihilator (R := S) (M := M)]
  have hle : Module.annihilator R M ≤ (Module.annihilator S M).comap (algebraMap R S) := by
    intro r hr
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro m
    rw [algebraMap_smul]
    exact Module.mem_annihilator.mp hr m
  let g : (R ⧸ Module.annihilator R M) →+* (S ⧸ Module.annihilator S M) :=
    Ideal.quotientMap (Module.annihilator S M) (algebraMap R S) hle
  let algAB : Algebra (R ⧸ Module.annihilator R M) (S ⧸ Module.annihilator S M) := g.toAlgebra
  have hginj : Function.Injective g := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro m
    have hmem : algebraMap R S r ∈ Module.annihilator S M :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [g] using ha)
    rw [← algebraMap_smul S r m]
    exact Module.mem_annihilator.mp hmem m
  have hIntRS : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hInt : Algebra.IsIntegral (R ⧸ Module.annihilator R M) (S ⧸ Module.annihilator S M) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, hp_monic, hp_eval⟩ := @Algebra.IsIntegral.isIntegral R S _ _ _ hIntRS s
    refine ⟨p.map (Ideal.Quotient.mk (Module.annihilator R M)), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g.comp (Ideal.Quotient.mk (Module.annihilator R M)) =
        (Ideal.Quotient.mk (Module.annihilator S M)).comp (algebraMap R S) := rfl
    change Polynomial.eval₂ (g.comp (Ideal.Quotient.mk (Module.annihilator R M)))
      (Ideal.Quotient.mk (Module.annihilator S M) s) p = 0
    rw [hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  exact @ringKrullDim_eq_of_injective_isIntegral _ _ _ _ algAB hInt hginj

private lemma main_aux {R S M : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (f : R →+* S) (hf : letI : Algebra R S := f.toAlgebra; Module.Finite R S)
    [AddCommGroup M] [Module S M] [Module.Finite S M] :
    letI : Module R M := Module.compHom M f
    (OMA.S_mo_412063.moduleDepth R M = OMA.S_mo_412063.moduleDepth S M) ∧
      (OMA.S_mo_412063.IsCohenMacaulayModule R M ↔ OMA.S_mo_412063.IsCohenMacaulayModule S M) := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Module R M := Module.compHom M f
  have hTower : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hdepth : OMA.S_mo_412063.moduleDepth R M = OMA.S_mo_412063.moduleDepth S M :=
    @depth_eq_of_finite R S M _ _ _ _ _ _ f.toAlgebra hf _ (Module.compHom M f) _ hTower _
  refine ⟨hdepth, ?_⟩
  by_cases hsub : Subsingleton M
  · simp [OMA.S_mo_412063.IsCohenMacaulayModule, hsub]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hFinRM : Module.Finite R M := Module.Finite.trans S M
    have hdim : Module.supportDim R M = Module.supportDim S M :=
      @supportDim_eq_of_finite R S M _ _ f.toAlgebra hf _ (Module.compHom M f) _ hTower _ hFinRM hsub
    simp [OMA.S_mo_412063.IsCohenMacaulayModule, hdepth, hdim]

end Dimension

end OMA.P_mo_412063

theorem OMA.solution : type_of% @OMA.S_mo_412063.main := @OMA.P_mo_412063.main_aux
