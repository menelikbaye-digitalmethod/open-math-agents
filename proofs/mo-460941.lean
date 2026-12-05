import OMAStatements.S_mo_460941

open CategoryTheory Limits OMA.S_mo_460941

private lemma isMCM_of_shortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {φ : A →ₗ[R] B} {ψ : B →ₗ[R] C}
    (hse : IsShortExact φ ψ) (hfinB : Module.Finite R B)
    (hA : IsMCM R A) (hC : IsMCM R C) :
    IsMCM R B := by
  refine ⟨hfinB, fun n hn ↦ ?_⟩
  have hcomp : ψ.comp φ = 0 := by
    apply LinearMap.ext
    intro a
    exact (hse.2.2 (φ a)).mpr ⟨a, rfl⟩
  let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.moduleCatMk φ ψ hcomp
  have hSexact : S.Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr hse.2.2
  have hSmono : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr hse.1
  have hSepi : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hse.2.1
  have hS : S.ShortExact := { exact := hSexact, mono_f := hSmono, epi_g := hSepi }
  have hsubA : Subsingleton (Abelian.Ext (ModuleCat.of R A) (ModuleCat.of R R) n) := hA.2 n hn
  have hsubC : Subsingleton (Abelian.Ext (ModuleCat.of R C) (ModuleCat.of R R) n) := hC.2 n hn
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hxA : (Abelian.Ext.mk₀ S.f).comp x (zero_add n) = 0 := hsubA.elim _ _
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS (ModuleCat.of R R) x hxA
  have hx₃0 : x₃ = 0 := hsubC.elim _ _
  rw [← hx₃, hx₃0]
  exact ((Abelian.Ext.mk₀ S.g).precomp (ModuleCat.of R R) (zero_add n)).map_zero

private lemma isMCM_of_projective {R : Type} [CommRing R]
    (P : Type) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] :
    IsMCM R P := by
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact Abelian.Ext.subsingleton_of_projective (ModuleCat.of R P) (ModuleCat.of R R) m

private lemma isMCM_prod_projective {R : Type} [CommRing R]
    (N I : Type) [AddCommGroup N] [Module R N] [AddCommGroup I] [Module R I]
    (hN : IsMCM R N) (hIfin : Module.Finite R I) (hIproj : Module.Projective R I) :
    IsMCM R (N × I) := by
  have : Module.Finite R N := hN.1
  have : Module.Finite R I := hIfin
  have : Module.Projective R I := hIproj
  have hse : IsShortExact (LinearMap.inl R N I) (LinearMap.snd R N I) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact congrArg Prod.fst hab
    · intro y
      exact ⟨(0, y), rfl⟩
    · intro x
      simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
      constructor
      · intro hx
        exact ⟨x.1, Prod.ext rfl hx.symm⟩
      · rintro ⟨a, rfl⟩
        rfl
  exact isMCM_of_shortExact hse inferInstance hN (isMCM_of_projective I)

private lemma projectivelyIso_of_stableIso {R : Type} [CommRing R]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (α : A →ₗ[R] B) (α' : B →ₗ[R] A)
    (h1 : StableEq (α'.comp α) LinearMap.id)
    (h2 : StableEq (α.comp α') LinearMap.id) :
    ProjectivelyIso R A B := by
  rcases h1 with ⟨P₁, _, _, hP₁fin, hP₁proj, k₁, h₁, hk₁⟩
  rcases h2 with ⟨P₂, _, _, hP₂fin, hP₂proj, k₂, h₂, hk₂⟩
  have : Module.Finite R P₁ := hP₁fin
  have : Module.Projective R P₁ := hP₁proj
  have : Module.Finite R P₂ := hP₂fin
  have : Module.Projective R P₂ := hP₂proj
  have ha_id : ∀ a : A, α' (α a) - h₁ (k₁ a) = a := fun a ↦ by
    have := LinearMap.congr_fun hk₁ a
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq this)
  have hb_id : ∀ b : B, α (α' b) - h₂ (k₂ b) = b := fun b ↦ by
    have := LinearMap.congr_fun hk₂ b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq this)
  let Φ : A × P₂ →ₗ[R] B := α.coprod (-h₂)
  let s : B →ₗ[R] A × P₂ := LinearMap.prod α' k₂
  have hΦs : ∀ b : B, Φ (s b) = b := fun b ↦ by
    change α (α' b) + -(h₂ (k₂ b)) = b
    rw [← sub_eq_add_neg]
    exact hb_id b
  let Q : Submodule R (A × P₂) := LinearMap.ker Φ
  let toFunMap : A × P₂ →ₗ[R] B × Q :=
    LinearMap.prod Φ (LinearMap.codRestrict Q (LinearMap.id - s.comp Φ) fun x ↦ by
      simp only [Q, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, hΦs, sub_self])
  let invFunMap : B × Q →ₗ[R] A × P₂ := s.coprod Q.subtype
  let e : (A × P₂) ≃ₗ[R] (B × Q) :=
    { toFun := toFunMap
      invFun := invFunMap
      map_add' := toFunMap.map_add
      map_smul' := toFunMap.map_smul
      left_inv := fun x ↦ by
        change s (Φ x) + (x - s (Φ x)) = x
        exact add_sub_cancel (s (Φ x)) x
      right_inv := fun ⟨b, ⟨q, hq⟩⟩ ↦ by
        have hΦq : Φ q = 0 := LinearMap.mem_ker.mp hq
        apply Prod.ext
        · change Φ (s b + q) = b
          rw [map_add, hΦs, hΦq, add_zero]
        · apply Subtype.ext
          change (s b + q) - s (Φ (s b + q)) = q
          rw [map_add, hΦs, hΦq, add_zero, add_sub_cancel_left] }
  let ι : Q →ₗ[R] P₁ × P₂ :=
    (LinearMap.prod (k₁.comp (LinearMap.fst R A P₂)) (LinearMap.snd R A P₂)).comp Q.subtype
  let liftMap : P₁ × P₂ →ₗ[R] A × P₂ :=
    LinearMap.prod ((-h₁).coprod (α'.comp h₂)) (LinearMap.snd R P₁ P₂)
  let ρ : P₁ × P₂ →ₗ[R] Q :=
    LinearMap.codRestrict Q ((LinearMap.id - s.comp Φ).comp liftMap) fun x ↦ by
      simp only [Q, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_sub, hΦs, sub_self]
  have hρι : ρ.comp ι = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨⟨a, q⟩, hq⟩
    apply Subtype.ext
    have hΦaq : Φ (a, q) = 0 := LinearMap.mem_ker.mp hq
    have hker : α a = h₂ q := by
      have hq' : α a + -(h₂ q) = 0 := hΦaq
      exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    have h1st : -(h₁ (k₁ a)) + α' (h₂ q) = a := by
      rw [← hker, add_comm, ← sub_eq_add_neg]
      exact ha_id a
    have hlift : liftMap (k₁ a, q) = (a, q) := Prod.ext h1st rfl
    change liftMap (k₁ a, q) - s (Φ (liftMap (k₁ a, q))) = (a, q)
    rw [hlift, hΦaq, map_zero, sub_zero]
  have hQfin : Module.Finite R Q :=
    Module.Finite.of_surjective ρ (Function.LeftInverse.surjective (LinearMap.congr_fun hρι))
  have hQproj : Module.Projective R Q := Module.Projective.of_split ι ρ hρι
  exact ⟨P₂, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    hP₂fin, hP₂proj, hQfin, hQproj, ⟨e⟩⟩

private lemma projectivelyIso_prod_right {R : Type} [CommRing R]
    {N N₀ I₀ : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup N₀] [Module R N₀] [AddCommGroup I₀] [Module R I₀]
    (h : ProjectivelyIso R N N₀)
    (hIfin : Module.Finite R I₀) (hIproj : Module.Projective R I₀) :
    ProjectivelyIso R N (N₀ × I₀) := by
  rcases h with ⟨P, Q, _, _, _, _, hPfin, hPproj, hQfin, hQproj, ⟨e⟩⟩
  have : Module.Finite R P := hPfin
  have : Module.Projective R P := hPproj
  have : Module.Finite R I₀ := hIfin
  have : Module.Projective R I₀ := hIproj
  let e' : (N × (P × I₀)) ≃ₗ[R] ((N₀ × I₀) × Q) :=
    ((LinearEquiv.prodAssoc R N P I₀).symm.trans
      (e.prodCongr (LinearEquiv.refl R I₀))).trans
      ((LinearEquiv.prodAssoc R N₀ Q I₀).trans
        ((LinearEquiv.refl R N₀).prodCongr (LinearEquiv.prodComm R Q I₀) |>.trans
          (LinearEquiv.prodAssoc R N₀ I₀ Q).symm))
  exact ⟨P × I₀, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hQfin, hQproj, ⟨e'⟩⟩

private lemma projectivelyIso_trans_equiv {R : Type} [CommRing R]
    {L C C' : Type} [AddCommGroup L] [Module R L]
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    (h : ProjectivelyIso R L C) (e₂ : C ≃ₗ[R] C') :
    ProjectivelyIso R L C' := by
  rcases h with ⟨P, Q, _, _, _, _, hPfin, hPproj, hQfin, hQproj, ⟨e₁⟩⟩
  exact ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    hPfin, hPproj, hQfin, hQproj, ⟨e₁.trans (e₂.prodCongr (LinearEquiv.refl R Q))⟩⟩

private lemma isPushout_quotient {R : Type} [CommRing R]
    {M₀ N₀ I₀ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup N₀] [Module R N₀] [AddCommGroup I₀] [Module R I₀]
    (f : M₀ →ₗ[R] N₀) (i₀ : M₀ →ₗ[R] I₀) :
    let K : Submodule R (N₀ × I₀) := LinearMap.range (LinearMap.prod f (-i₀))
    let g_std : N₀ →ₗ[R] ((N₀ × I₀) ⧸ K) := K.mkQ.comp (LinearMap.inl R N₀ I₀)
    let q_std : I₀ →ₗ[R] ((N₀ × I₀) ⧸ K) := K.mkQ.comp (LinearMap.inr R N₀ I₀)
    IsPushout (ModuleCat.ofHom f) (ModuleCat.ofHom i₀)
      (ModuleCat.ofHom g_std) (ModuleCat.ofHom q_std) := by
  intro K g_std q_std
  have hw : ModuleCat.ofHom f ≫ ModuleCat.ofHom g_std =
      ModuleCat.ofHom i₀ ≫ ModuleCat.ofHom q_std := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change K.mkQ (f m, 0) = K.mkQ (0, i₀ m)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨m, ?_⟩
    change (f m, -i₀ m) = (f m, 0) - (0, i₀ m)
    ext <;> simp
  let descMap : ∀ s : PushoutCocone (ModuleCat.ofHom f) (ModuleCat.ofHom i₀),
      ModuleCat.of R ((N₀ × I₀) ⧸ K) ⟶ s.pt := fun s ↦
    ModuleCat.ofHom <| K.liftQ (s.inl.hom.coprod s.inr.hom) (by
      rintro _ ⟨m, rfl⟩
      change s.inl.hom (f m) + s.inr.hom (-i₀ m) = 0
      rw [map_neg]
      have hcond := ModuleCat.hom_ext_iff.mp s.condition
      have hm : s.inl.hom (f m) = s.inr.hom (i₀ m) := LinearMap.congr_fun hcond m
      rw [hm, add_neg_cancel])
  have hc : IsColimit (PushoutCocone.mk (ModuleCat.ofHom g_std) (ModuleCat.ofHom q_std) hw) := by
    refine PushoutCocone.IsColimit.mk hw descMap ?_ ?_ ?_
    · intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro n
      change (s.inl.hom.coprod s.inr.hom) (n, 0) = s.inl.hom n
      simp
    · intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (s.inl.hom.coprod s.inr.hom) (0, x) = s.inr.hom x
      simp
    · intro s m hm1 hm2
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | _ nx =>
        have hdecomp : K.mkQ nx = g_std nx.1 + q_std nx.2 := by
          change K.mkQ nx = K.mkQ (nx.1, 0) + K.mkQ (0, nx.2)
          rw [← map_add]
          congr 1
          ext <;> simp
        change m.hom (K.mkQ nx) = (s.inl.hom.coprod s.inr.hom) nx
        rw [hdecomp, map_add]
        have h1 : m.hom (g_std nx.1) = s.inl.hom nx.1 :=
          LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hm1) nx.1
        have h2 : m.hom (q_std nx.2) = s.inr.hom nx.2 :=
          LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hm2) nx.2
        rw [h1, h2]
        rfl
  exact IsPushout.of_isColimit hc

theorem OMA.solution : type_of% @OMA.S_mo_460941.main := by
  intro R _ _ _ _ M N L SM _ _ _ _ _ _ _ _ u v w htri
  rcases htri with ⟨_, _, _, _, I_M, _, _, i_M, p_M, _, _, _,
    M₀, N₀, I₀, SM₀, C, _, _, _, _, _, _, _, _, _, _,
    i₀, p₀, f, g, q, h, hM₀, hN₀, hSM₀, hI₀fin, hI₀proj, hi₀p₀, hpo, _, _,
    α, α', β, β', γ, γ', δ, δ', k, hα1, hα2, hβ1, hβ2, hγ1, hγ2, _, _, _, _, _, _, _⟩
  let φ : M₀ →ₗ[R] N₀ × I₀ := LinearMap.prod f (-i₀)
  let K : Submodule R (N₀ × I₀) := LinearMap.range φ
  let C_std : Type := (N₀ × I₀) ⧸ K
  let ψ : N₀ × I₀ →ₗ[R] C_std := K.mkQ
  have hse1 : IsShortExact φ ψ := by
    refine ⟨?_, Submodule.mkQ_surjective K, ?_⟩
    · intro m₁ m₂ hm
      have h2 : -i₀ m₁ = -i₀ m₂ := congrArg Prod.snd hm
      exact hi₀p₀.1 (neg_inj.mp h2)
    · exact LinearMap.exact_iff.mpr (Submodule.ker_mkQ K)
  let g_std : N₀ →ₗ[R] C_std := K.mkQ.comp (LinearMap.inl R N₀ I₀)
  let h_std : C_std →ₗ[R] SM₀ := K.liftQ (p₀.comp (LinearMap.snd R N₀ I₀)) (by
    rintro _ ⟨m, rfl⟩
    change p₀ (-i₀ m) = 0
    rw [map_neg, neg_eq_zero]
    exact (hi₀p₀.2.2 (i₀ m)).mpr ⟨m, rfl⟩)
  have hse2 : IsShortExact g_std h_std := by
    refine ⟨?_, ?_, ?_⟩
    · intro n₁ n₂ hn
      have hsub : K.mkQ (n₁ - n₂, 0) = 0 := by
        have hpair : (n₁ - n₂, (0 : I₀)) = (n₁, 0) - (n₂, 0) := by ext <;> simp
        rw [hpair, map_sub, sub_eq_zero]
        exact hn
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
      rcases hsub with ⟨m, hm⟩
      have hm2 : -i₀ m = 0 := congrArg Prod.snd hm
      have hm0 : m = 0 := hi₀p₀.1 (by simpa using hm2)
      have hm1 : f m = n₁ - n₂ := congrArg Prod.fst hm
      rw [hm0, map_zero] at hm1
      exact sub_eq_zero.mp hm1.symm
    · intro y
      obtain ⟨x, rfl⟩ := hi₀p₀.2.1 y
      exact ⟨K.mkQ (0, x), rfl⟩
    · intro z
      induction z using Submodule.Quotient.induction_on with
      | _ nx =>
        change p₀ nx.2 = 0 ↔ K.mkQ nx ∈ Set.range g_std
        constructor
        · intro hpx
          obtain ⟨m, hm⟩ := (hi₀p₀.2.2 nx.2).mp hpx
          refine ⟨nx.1 + f m, ?_⟩
          change K.mkQ (nx.1 + f m, 0) = K.mkQ nx
          rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine ⟨m, ?_⟩
          change (f m, -i₀ m) = (nx.1 + f m, 0) - nx
          ext
          · simp
          · simp [hm]
        · rintro ⟨n, hn⟩
          have hsub : K.mkQ ((n, 0) - nx) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact hn
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
          rcases hsub with ⟨m, hm⟩
          have hm2 : -i₀ m = 0 - nx.2 := congrArg Prod.snd hm
          rw [zero_sub] at hm2
          rw [← neg_inj.mp hm2]
          exact (hi₀p₀.2.2 (i₀ m)).mpr ⟨m, rfl⟩
  have hN₀I₀ : IsMCM R (N₀ × I₀) := isMCM_prod_projective N₀ I₀ hN₀ hI₀fin hI₀proj
  have : Module.Finite R (N₀ × I₀) := hN₀I₀.1
  have hCstdFin : Module.Finite R C_std := Module.Finite.of_surjective ψ (Submodule.mkQ_surjective K)
  have hCstdMCM : IsMCM R C_std := isMCM_of_shortExact hse2 hCstdFin hN₀ hSM₀
  have hpo_std := isPushout_quotient f i₀
  let iso : ModuleCat.of R C ≅ ModuleCat.of R C_std :=
    IsColimit.coconePointUniqueUpToIso hpo.isColimit hpo_std.isColimit
  let eC : C ≃ₗ[R] C_std :=
    { toFun := iso.hom.hom
      invFun := iso.inv.hom
      map_add' := iso.hom.hom.map_add
      map_smul' := iso.hom.hom.map_smul
      left_inv := fun c ↦ LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp iso.hom_inv_id) c
      right_inv := fun c ↦ LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp iso.inv_hom_id) c }
  have hMiso : ProjectivelyIso R M M₀ := projectivelyIso_of_stableIso α α' hα1 hα2
  have hNiso : ProjectivelyIso R N (N₀ × I₀) :=
    projectivelyIso_prod_right (projectivelyIso_of_stableIso β β' hβ1 hβ2) hI₀fin hI₀proj
  have hLiso : ProjectivelyIso R L C_std :=
    projectivelyIso_trans_equiv (projectivelyIso_of_stableIso γ γ' hγ1 hγ2) eC
  exact ⟨M₀, N₀ × I₀, C_std, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, ψ, hM₀, hN₀I₀, hCstdMCM, hse1, hMiso, hNiso, hLiso⟩
