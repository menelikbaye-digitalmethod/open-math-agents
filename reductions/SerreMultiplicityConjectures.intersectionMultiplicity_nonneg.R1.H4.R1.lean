import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1
import Mathlib

/-! Principal quotients and properly intersecting nonprincipal primes in Serre nonnegativity.
Credit: @avatarneil. The regular-local domain and module-support lemmas below
are from @ppleskov's merged additivity proof, PR 36118. -/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1

open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function Classical

/-- The two-term resolution computes intersection multiplicity against a principal quotient in both orders. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (P : Ideal R) [P.IsPrime] (x : R), x ≠ 0 →
    let A := R ⧸ P
    let B := R ⧸ Ideal.span {x}
    let v : ℤ := if x ∈ P then 0 else ((Module.length R (A ⊗[R] B)).toNat : ℤ)
    Module.intersectionMultiplicity R A B = v ∧ Module.intersectionMultiplicity R B A = v

/-- The remaining intersection is supported at the closed point. Neither prime contains the other. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal → ¬ P ≤ Q → ¬ Q ≤ P →
    (P ⊔ Q).radical = maximalIdeal S →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

lemma isRegularLocalRing_quotient_span_singleton
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I := Ideal.span ({x} : Set R)
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    IsRegularLocalRing (R ⧸ I) ∧ (maximalIdeal (R ⧸ I)).spanFinrank = n := by
  classical
  intro I _ _
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hkrull_R : ringKrullDim R = (n + 1 : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim]
  have hspan_le_n : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n := by
    let k := ResidueField R
    have hfinrank : Module.finrank k (CotangentSpace R) = n + 1 := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
      rw [hkrull_R] at h1
      exact_mod_cast h1
    let v : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      exact hx2 (by simpa [pow_two] using h0)
    let L : Submodule k (CotangentSpace R) := Submodule.span k {v}
    have hL_rank : Module.finrank k L = 1 := finrank_span_singleton hv
    let Q := CotangentSpace R ⧸ L
    have hQ_rank : Module.finrank k Q = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    let b := Module.finBasisOfFinrankEq k Q hQ_rank
    have hlift (i : Fin n) : ∃ y : maximalIdeal R,
        L.mkQ ((maximalIdeal R).toCotangent y) = b i := by
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (b i)
      obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (maximalIdeal R) w
      exact ⟨y, by rw [hy, hw]⟩
    choose y hy using hlift
    let yf : Fin n → R := fun i => (y i : R)
    let s : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range y)
    have hspan_cot : Submodule.span k ((maximalIdeal R).toCotangent '' s) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hbw : L.mkQ w ∈ Submodule.span k (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hbw
      obtain ⟨c, hc⟩ := hbw
      have hdiff : w - ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) ∈ L := by
        rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sum]
        simp_rw [map_smul, hy]
        rw [hc, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff
      obtain ⟨a, ha⟩ := hdiff
      have hw_eq : w = a • v + ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) := by
        rw [ha]; abel
      rw [hw_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_insert _ _, rfl⟩)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
          (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    have hspan_top : Submodule.span R s = ⊤ :=
      (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
    have hm_eq : maximalIdeal R = Ideal.span (insert x (Set.range yf)) := by
      have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan_top
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
      convert hmap.symm using 2
      ext z
      simp [s, yf, eq_comm]
    have hmq_eq : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) := by
      rw [← hm_map, hm_eq, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | ⟨i, rfl⟩
        · have hx0 : Ideal.Quotient.mk I z = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hx0]
          exact Submodule.zero_mem _
        · exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨yf i, Or.inr ⟨i, rfl⟩, rfl⟩
    rw [hmq_eq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ n := by
          have h1 : (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) =
              ((Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk I (yf i))) : Set (R ⧸ I)) := by
            ext z; simp
          rw [h1, Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by simp)
  have hI_sf : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
  have hI_jac : I ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun m hm => (IsLocalRing.eq_maximalIdeal hm).symm ▸ hI_le
  have hkd := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hI_jac
  have hkd_ge : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    rw [hkrull_R] at hkd
    have h1 : (I.spanFinrank : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hI_sf
    have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 :=
      hkd.trans (add_le_add le_rfl h1)
    cases hd : ringKrullDim (R ⧸ I) with
    | bot =>
      rw [hd] at h2
      simp at h2
    | coe a =>
      rw [hd] at h2
      have h2' : ((n + 1 : ℕ) : ℕ∞) ≤ a + 1 := WithBot.coe_le_coe.mp h2
      have ha : (n : ℕ∞) ≤ a := by
        cases a with
        | top => exact le_top
        | coe m =>
          norm_cast at h2' ⊢
          omega
      exact WithBot.coe_le_coe.mpr ha
  have hreg : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
      ((Nat.cast_le.mpr hspan_le_n).trans hkd_ge)
  have hkd_le : ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact_mod_cast hspan_le_n
  have heq : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact le_antisymm hkd_le hkd_ge
  exact ⟨hreg, by exact_mod_cast heq⟩

lemma maximalIdeal_not_le_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1) :
    ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  have hm_bot : maximalIdeal R = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
      (IsNoetherian.noetherian _)
      (by simpa [smul_eq_mul, pow_two] using hle)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
  have h0 : (maximalIdeal R).spanFinrank = 0 := by simp [hm_bot]
  omega

/-- Every regular local ring is an integral domain. -/
theorem isDomain_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ h0
    have hm_bot : maximalIdeal R = ⊥ := by
      have h1 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
        have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), h0] at h2
        exact_mod_cast h2
      have hsub : Subsingleton (CotangentSpace R) :=
        Module.finrank_zero_iff.mp h1
      have hfield : IsField R := subsingleton_cotangentSpace_iff.mp hsub
      exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
    infer_instance
  | succ n ih =>
    intro R _ _ hdim
    have hm_ne_sq := maximalIdeal_not_le_sq hdim
    have hm_not_min (p : Ideal R) (hp : p ∈ minimalPrimes R) : ¬ (maximalIdeal R ≤ p) := by
      intro hle
      have hp_prime : p.IsPrime := hp.1.1
      have hp_eq : p = maximalIdeal R :=
        le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hle
      have hkd0 : Ring.KrullDimLE 0 R := by
        rw [Ring.krullDimLE_zero_iff]
        intro q hq
        have hqp : q ≤ p := hp_eq ▸ IsLocalRing.le_maximalIdeal hq.ne_top
        have heq : q = p := le_antisymm hqp (hp.2 ⟨hq, bot_le⟩ hqp)
        rw [heq, hp_eq]
        exact maximalIdeal.isMaximal R
      have hle0 : ringKrullDim R ≤ 0 := Ring.krullDimLE_iff.mp hkd0
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim] at hle0
      have : (n + 1 : ℕ) ≤ 0 := by exact_mod_cast hle0
      omega
    have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hex : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
      by_contra! hall
      have hsub' : (maximalIdeal R : Set R) ⊆
          ⋃ I ∈ insert (maximalIdeal R ^ 2) (minimalPrimes R), (I : Set R) := by
        intro x hx
        by_cases hx2 : x ∈ maximalIdeal R ^ 2
        · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
        · obtain ⟨p, hp, hxp⟩ := hall x hx hx2
          exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
      have havoid := Ideal.subset_union_prime_finite (I := maximalIdeal R)
        (hfin.insert (maximalIdeal R ^ 2))
        (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
        (fun I hI hne1 _ => by
          rcases Set.mem_insert_iff.mp hI with rfl | hmin
          · exact (hne1 rfl).elim
          · exact hmin.1.1)
      obtain ⟨I, hI, hle⟩ := havoid.mp hsub'
      rcases Set.mem_insert_iff.mp hI with rfl | hmin
      · exact hm_ne_sq hle
      · exact hm_not_min I hmin hle
    obtain ⟨x, hx, hx2, hx_min⟩ := hex
    let I := Ideal.span ({x} : Set R)
    have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
    have hdom_q : IsDomain (R ⧸ I) := ih (R ⧸ I) hdim_q
    have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_q
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := I) bot_le
    have hp_prime : p.IsPrime := hp_min.1.1
    have hp_le_mul : p ≤ maximalIdeal R • p := by
      intro y hy
      have hyI : y ∈ I := hp_le hy
      rw [Ideal.mem_span_singleton] at hyI
      obtain ⟨r, rfl⟩ := hyI
      have hr : r ∈ p := (hp_prime.mem_or_mem hy).resolve_left (hx_min p hp_min)
      simpa [smul_eq_mul] using Submodule.smul_mem_smul hx hr
    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian p)
        hp_le_mul
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
    have hbot_prime : (⊥ : Ideal R).IsPrime := hp_bot ▸ hp_prime
    let _ : NoZeroDivisors R := ⟨fun {a b} hab => by
      have hmem : a * b ∈ (⊥ : Ideal R) := by simpa using hab
      rcases hbot_prime.mem_or_mem hmem with ha | hb
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using hb)⟩
    exact NoZeroDivisors.to_isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

lemma support_subset_closedPoint_of_isFiniteLength {R : Type*} [CommRing R] [IsLocalRing R]
    {X : Type*} [AddCommGroup X] [Module R X] (h : IsFiniteLength R X) :
    Module.support R X ⊆ {IsLocalRing.closedPoint R} := by
  induction h with
  | of_subsingleton =>
    simp [Module.support_eq_empty]
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hsupp := Module.support_of_exact (f := N.subtype) (g := N.mkQ)
      (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
      N.injective_subtype N.mkQ_surjective
    rw [hsupp]
    refine Set.union_subset ih ?_
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R (M ⧸ N)›
    rw [IsLocalRing.eq_maximalIdeal hm] at e
    rw [e.support_eq]
    intro p hp
    have hle := Module.annihilator_le_of_mem_support hp
    rw [Ideal.annihilator_quotient] at hle
    simp only [Set.mem_singleton_iff]
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) hle)

lemma mem_support_tensorProduct_of_mem {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    {p : PrimeSpectrum R} (hM : p ∈ Module.support R M) (hN : p ∈ Module.support R N) :
    p ∈ Module.support R (M ⊗[R] N) := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hM hN ⊢
  let K := p.asIdeal.ResidueField
  have : Nontrivial (K ⊗[R] M) := hM
  have : Nontrivial (K ⊗[R] N) := hN
  have e : K ⊗[R] (M ⊗[R] N) ≃ₗ[K] (K ⊗[R] M) ⊗[K] (K ⊗[R] N) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
  refine e.toEquiv.nontrivial_congr.mpr ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : K ⊗[R] M)
  obtain ⟨v, hv⟩ := exists_ne (0 : K ⊗[R] N)
  let bM := Module.Basis.ofVectorSpace K (K ⊗[R] M)
  let bN := Module.Basis.ofVectorSpace K (K ⊗[R] N)
  have hcoordM : ∃ i, bM.repr u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (bM.repr.injective (by ext i; simp [h i]))
  obtain ⟨i, hφ⟩ := hcoordM
  have hcoordN : ∃ j, bN.repr v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (bN.repr.injective (by ext j; simp [h j]))
  obtain ⟨j, hψ⟩ := hcoordN
  let φ : (K ⊗[R] M) →ₗ[K] K := bM.coord i
  let ψ : (K ⊗[R] N) →ₗ[K] K := bN.coord j
  let B : (K ⊗[R] M) ⊗[K] (K ⊗[R] N) →ₗ[K] K :=
    TensorProduct.lift (LinearMap.mk₂ K (fun x y => φ x * ψ y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm]))
  refine ⟨⟨u ⊗ₜ[K] v, 0, fun h => ?_⟩⟩
  have hB : B (u ⊗ₜ[K] v) = B 0 := congrArg B h
  simp only [B, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_zero, mul_eq_zero] at hB
  rcases hB with h1 | h2
  · exact hφ h1
  · exact hψ h2


lemma radical_of_finite {S : Type} [CommRing S] [IsLocalRing S] (P Q : Ideal S)
    [P.IsPrime] [Q.IsPrime] (h : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) :
    (P ⊔ Q).radical = maximalIdeal S := by
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨sup_le (le_maximalIdeal ‹P.IsPrime›.ne_top)
    (le_maximalIdeal ‹Q.IsPrime›.ne_top), inferInstance⟩) (le_sInf ?_)
  rintro J ⟨hs, hj⟩
  let j : PrimeSpectrum S := ⟨J, hj⟩
  have hp : j ∈ Module.support S (S ⧸ P) := by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    exact le_sup_left.trans hs
  have hq : j ∈ Module.support S (S ⧸ Q) := by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    exact le_sup_right.trans hs
  have hclosed := support_subset_closedPoint_of_isFiniteLength h (mem_support_tensorProduct_of_mem hp hq)
  have he : j = IsLocalRing.closedPoint S := hclosed
  exact (congrArg PrimeSpectrum.asIdeal he).ge

lemma not_le_of_complement {S : Type} [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime] (hp : P ≠ ⊥)
    (hr : (P ⊔ Q).radical = maximalIdeal S)
    (h : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) :
    ¬ P ≤ Q := by
  intro hle
  rw [sup_eq_right.mpr hle, Ideal.IsPrime.radical ‹Q.IsPrime›] at hr
  have : Q.IsMaximal := hr ▸ inferInstanceAs (maximalIdeal S).IsMaximal
  let _ := Ideal.Quotient.field Q
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField _), add_zero] at h
  obtain ⟨x, hxp, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hl := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero hx) (Ideal.Quotient.eq_zero_iff_mem.mpr hxp)
  rw [h, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at hl
  have impossible : (maximalIdeal S).spanFinrank + 1 ≤ (maximalIdeal S).spanFinrank := by exact_mod_cast hl
  omega

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H4 := by
  classical
  intro principal residual S _ _ _ P Q _ _ hp hq hfin hdim
  have branch (I J : Ideal S) [I.IsPrime] [J.IsPrime] (hI : I ≠ ⊥) (hgen : I.IsPrincipal) :
      0 ≤ Module.intersectionMultiplicity S (S ⧸ J) (S ⧸ I) ∧
      0 ≤ Module.intersectionMultiplicity S (S ⧸ I) (S ⧸ J) := by
    obtain ⟨x, hx⟩ := hgen
    have hn : x ≠ 0 := by rintro rfl; simp_all
    have hv := principal S J x hn
    have hspan : I = Ideal.span {x} := hx
    rw [hspan, hv.1, hv.2]
    split <;> constructor <;> positivity
  by_cases hP : P.IsPrincipal
  · exact (branch P Q hp hP).2
  by_cases hQ : Q.IsPrincipal
  · exact (branch Q P hq hQ).1
  have := isDomain_of_isRegularLocalRing S
  have hr := radical_of_finite P Q hfin
  exact residual S P Q hP hQ (not_le_of_complement P Q hp hr hdim)
    (not_le_of_complement Q P hq (sup_comm P Q ▸ hr) (by rwa [add_comm])) hr hdim

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1
