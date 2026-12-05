import OMAStatements.S_mo_370016

namespace OMA.P370016

open CategoryTheory Limits ZeroObject HomologicalComplex CochainComplex OMA.S_mo_370016

section GeneralCriteria

variable {R : Type} [Ring R]

private lemma isIso_of_isZero {X Y : ModuleCat.{0} R}
    (hX : IsZero X) (hY : IsZero Y) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

private lemma isZero_eq_zero {X : ModuleCat.{0} R} (hX : IsZero X) (x : X) : x = 0 := by
  have hm : ModuleCat.ofHom (LinearMap.toSpanSingleton R X x) = 0 := hX.eq_of_tgt _ _
  have h1 := congrArg (fun m : ModuleCat.of R R ⟶ X => m (1 : R)) hm
  simpa using h1

private lemma isZero_homology_of_isZero {K : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ}
    (hX : IsZero (K.X i)) : IsZero (K.homology i) :=
  ((K.sc i).exact_iff_isZero_homology).mp (ShortComplex.exact_of_isZero_X₂ _ hX)

private lemma shortComplex_quasiIso_of_moduleCat_criteria
    {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (ψ : S₁ ⟶ S₂)
    (hsurj : ∀ x₂ : S₂.X₂, S₂.g x₂ = 0 →
      ∃ (x₁ : S₁.X₂) (y₂ : S₂.X₁), S₁.g x₁ = 0 ∧ ψ.τ₂ x₁ + S₂.f y₂ = x₂)
    (hinj : ∀ x₁ : S₁.X₂, S₁.g x₁ = 0 →
      (∃ y₂ : S₂.X₁, S₂.f y₂ = ψ.τ₂ x₁) → ∃ y₁ : S₁.X₁, S₁.f y₁ = x₁) :
    ShortComplex.QuasiIso ψ := by
  rw [ShortComplex.quasiIso_iff, isIso_iff_mono_and_epi,
    ModuleCat.mono_iff_injective, ModuleCat.epi_iff_surjective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have hpi₁ : Function.Surjective S₁.homologyπ :=
      (ModuleCat.epi_iff_surjective S₁.homologyπ).1 inferInstance
    obtain ⟨c₁, rfl⟩ := hpi₁ z
    set x₁ : S₁.X₂ := S₁.iCycles c₁
    have hx₁ : S₁.g x₁ = 0 := by
      change (S₁.iCycles ≫ S₁.g) c₁ = 0
      rw [S₁.iCycles_g]
      rfl
    have hzero : S₂.homologyπ (ShortComplex.cyclesMap ψ c₁) = 0 := by
      have hnat := congrArg (fun m : S₁.cycles ⟶ S₂.homology => m c₁)
        (ShortComplex.homologyπ_naturality ψ)
      change ShortComplex.homologyMap ψ (S₁.homologyπ c₁) =
        S₂.homologyπ (ShortComplex.cyclesMap ψ c₁) at hnat
      rw [← hnat]
      exact hz
    have hmk : (LinearMap.range S₂.moduleCatToCycles).mkQ
        (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)) = 0 := by
      have hpi := congrArg (fun m : S₂.cycles ⟶ S₂.moduleCatLeftHomologyData.H => m
        (ShortComplex.cyclesMap ψ c₁)) S₂.π_moduleCatCyclesIso_hom
      change S₂.moduleCatHomologyIso.hom (S₂.homologyπ (ShortComplex.cyclesMap ψ c₁)) =
        (LinearMap.range S₂.moduleCatToCycles).mkQ
          (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)) at hpi
      rw [← hpi, hzero, map_zero]
      rfl
    have hmk' : Submodule.Quotient.mk
        (p := LinearMap.range S₂.moduleCatToCycles)
        (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)) = 0 := hmk
    have hmem : (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁) :
        LinearMap.ker S₂.g.hom) ∈ LinearMap.range S₂.moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range S₂.moduleCatToCycles)).mp hmk'
    obtain ⟨y₂, hy₂⟩ := hmem
    have hy₂' : S₂.f y₂ = ψ.τ₂ x₁ := by
      have hi2 := congrArg Subtype.val hy₂
      have hci := congrArg (fun m : S₂.cycles ⟶ S₂.X₂ => m (ShortComplex.cyclesMap ψ c₁))
        S₂.moduleCatCyclesIso_hom_i
      have hcm := congrArg (fun m : S₁.cycles ⟶ S₂.X₂ => m c₁) (ShortComplex.cyclesMap_i ψ)
      change (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)).1 =
        S₂.iCycles (ShortComplex.cyclesMap ψ c₁) at hci
      change S₂.iCycles (ShortComplex.cyclesMap ψ c₁) = ψ.τ₂ x₁ at hcm
      rw [hci, hcm] at hi2
      exact hi2
    obtain ⟨y₁, hy₁⟩ := hinj x₁ hx₁ ⟨y₂, hy₂'⟩
    have hy₁_cyc : S₁.moduleCatToCycles y₁ = S₁.moduleCatCyclesIso.hom c₁ := by
      ext
      have hci := congrArg (fun m : S₁.cycles ⟶ S₁.X₂ => m c₁) S₁.moduleCatCyclesIso_hom_i
      change (S₁.moduleCatCyclesIso.hom c₁).1 = x₁ at hci
      rw [hci]
      exact hy₁
    have hiso0 : S₁.moduleCatHomologyIso.hom (S₁.homologyπ c₁) = 0 := by
      have hpi := congrArg (fun m : S₁.cycles ⟶ S₁.moduleCatLeftHomologyData.H => m c₁)
        S₁.π_moduleCatCyclesIso_hom
      change S₁.moduleCatHomologyIso.hom (S₁.homologyπ c₁) =
        (LinearMap.range S₁.moduleCatToCycles).mkQ (S₁.moduleCatCyclesIso.hom c₁) at hpi
      rw [hpi, ← hy₁_cyc]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range S₁.moduleCatToCycles)).mpr ⟨y₁, rfl⟩
    exact (ModuleCat.mono_iff_injective S₁.moduleCatHomologyIso.hom).1 inferInstance
      (by simpa using hiso0)
  · intro z
    have hpi₂ : Function.Surjective S₂.homologyπ :=
      (ModuleCat.epi_iff_surjective S₂.homologyπ).1 inferInstance
    obtain ⟨c₂, rfl⟩ := hpi₂ z
    set x₂ : S₂.X₂ := S₂.iCycles c₂
    have hx₂ : S₂.g x₂ = 0 := by
      change (S₂.iCycles ≫ S₂.g) c₂ = 0
      rw [S₂.iCycles_g]
      rfl
    obtain ⟨x₁, y₂, hx₁, hxy⟩ := hsurj x₂ hx₂
    set c₁ : S₁.cycles := S₁.moduleCatCyclesIso.inv ⟨x₁, hx₁⟩
    refine ⟨S₁.homologyπ c₁, ?_⟩
    have hnat := congrArg (fun m : S₁.cycles ⟶ S₂.homology => m c₁)
      (ShortComplex.homologyπ_naturality ψ)
    change ShortComplex.homologyMap ψ (S₁.homologyπ c₁) =
      S₂.homologyπ (ShortComplex.cyclesMap ψ c₁) at hnat
    rw [hnat]
    apply (ModuleCat.mono_iff_injective S₂.moduleCatHomologyIso.hom).1 inferInstance
    have hpi1 := congrArg (fun m : S₂.cycles ⟶ S₂.moduleCatLeftHomologyData.H => m
      (ShortComplex.cyclesMap ψ c₁)) S₂.π_moduleCatCyclesIso_hom
    have hpi2 := congrArg (fun m : S₂.cycles ⟶ S₂.moduleCatLeftHomologyData.H => m c₂)
      S₂.π_moduleCatCyclesIso_hom
    change S₂.moduleCatHomologyIso.hom (S₂.homologyπ (ShortComplex.cyclesMap ψ c₁)) =
      Submodule.Quotient.mk (p := LinearMap.range S₂.moduleCatToCycles)
        (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)) at hpi1
    change S₂.moduleCatHomologyIso.hom (S₂.homologyπ c₂) =
      Submodule.Quotient.mk (p := LinearMap.range S₂.moduleCatToCycles)
        (S₂.moduleCatCyclesIso.hom c₂) at hpi2
    rw [hpi1, hpi2]
    refine (Submodule.Quotient.eq (LinearMap.range S₂.moduleCatToCycles)).mpr ⟨-y₂, ?_⟩
    ext
    have hci1 := congrArg (fun m : S₂.cycles ⟶ S₂.X₂ => m (ShortComplex.cyclesMap ψ c₁))
      S₂.moduleCatCyclesIso_hom_i
    have hci2 := congrArg (fun m : S₂.cycles ⟶ S₂.X₂ => m c₂) S₂.moduleCatCyclesIso_hom_i
    have hcm := congrArg (fun m : S₁.cycles ⟶ S₂.X₂ => m c₁) (ShortComplex.cyclesMap_i ψ)
    have hinv := congrArg (fun m : S₁.moduleCatLeftHomologyData.K ⟶ S₁.X₂ => m ⟨x₁, hx₁⟩)
      S₁.moduleCatCyclesIso_inv_iCycles
    change (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)).1 =
      S₂.iCycles (ShortComplex.cyclesMap ψ c₁) at hci1
    change (S₂.moduleCatCyclesIso.hom c₂).1 = x₂ at hci2
    change S₂.iCycles (ShortComplex.cyclesMap ψ c₁) = ψ.τ₂ (S₁.iCycles c₁) at hcm
    change S₁.iCycles c₁ = x₁ at hinv
    change (S₂.moduleCatToCycles (-y₂)).1 =
      (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ c₁)).1 -
        (S₂.moduleCatCyclesIso.hom c₂).1
    rw [hci1, hci2, hcm, hinv]
    change S₂.f (-y₂) = ψ.τ₂ x₁ - x₂
    rw [map_neg, ← hxy]
    abel

end GeneralCriteria

section TwoTermHelpers

private lemma twoTermX_isZero {R : Type} [Ring R] (A B : ModuleCat.{0} R) {i : ℤ}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) : IsZero (twoTermX A B i) := by
  match i with
  | 0 => exact absurd rfl hi0
  | 1 => exact absurd rfl hi1
  | Int.ofNat (_ + 2) => exact Limits.isZero_zero _
  | Int.negSucc _ => exact Limits.isZero_zero _

private lemma twoTermComplex_isZero_X {R : Type} [Ring R] {A B : ModuleCat.{0} R}
    (u : A ⟶ B) {i : ℤ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    IsZero ((twoTermComplex u).X i) :=
  twoTermX_isZero A B hi0 hi1

private lemma twoTermComplex_d_zero_one_apply {R : Type} [Ring R] {A B : ModuleCat.{0} R}
    (u : A ⟶ B) (x : (twoTermComplex u).X 0) :
    (twoTermComplex u).d 0 1 x = u x := rfl

private lemma twoTermComplex_d_of_ne_zero_apply {R : Type} [Ring R] {A B : ModuleCat.{0} R}
    (u : A ⟶ B) {i j : ℤ} (hi : i ≠ 0) (x : (twoTermComplex u).X i) :
    (twoTermComplex u).d i j x = 0 := by
  have hd : (twoTermComplex u).d i j = 0 := by
    match i, j with
    | 0, _ => exact absurd rfl hi
    | Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc _, _ => rfl
  rw [hd]
  rfl

private lemma twoTermHom_f_zero_apply {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u')
    (x : (twoTermComplex u).X 0) :
    (twoTermHom hcomm).f 0 x = f x := rfl

private lemma twoTermHom_f_one_apply {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u')
    (x : (twoTermComplex u).X 1) :
    (twoTermHom hcomm).f 1 x = g x := rfl

private lemma cokernel_exact_elem {R : Type} [Ring R] {X Y : ModuleCat.{0} R}
    (m : X ⟶ Y) (y : Y) (hy : Limits.cokernel.π m y = 0) : ∃ x : X, m x = y := by
  have hsc := ShortComplex.cokernelSequence_exact m
  rw [ShortComplex.moduleCat_exact_iff] at hsc
  exact hsc y hy

private lemma cokernel_pi_surjective {R : Type} [Ring R] {X Y : ModuleCat.{0} R}
    (m : X ⟶ Y) : Function.Surjective (Limits.cokernel.π m) :=
  (ModuleCat.epi_iff_surjective (Limits.cokernel.π m)).1 inferInstance

private lemma cokerDifferential_apply {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u') (a' : A') :
    (cokerDifferential hcomm) (Limits.cokernel.π f a') = Limits.cokernel.π g (u' a') := by
  have hc : Limits.cokernel.π f ≫ cokerDifferential hcomm = u' ≫ Limits.cokernel.π g := by
    simp [cokerDifferential]
  exact congrArg (fun m : A' ⟶ Limits.cokernel g => m a') hc

private lemma fstX_inlX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) (x : F.X j) :
    homotopyCofiber.fstX φ i j hij (homotopyCofiber.inlX φ j i hij x) = x := by
  change (homotopyCofiber.inlX φ j i hij ≫ homotopyCofiber.fstX φ i j hij) x = x
  rw [homotopyCofiber.inlX_fstX]
  rfl

private lemma fstX_inrX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) (y : G.X i) :
    homotopyCofiber.fstX φ i j hij (homotopyCofiber.inrX φ i y) = 0 := by
  change (homotopyCofiber.inrX φ i ≫ homotopyCofiber.fstX φ i j hij) y = 0
  rw [homotopyCofiber.inrX_fstX]
  rfl

private lemma sndX_inlX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) (x : F.X j) :
    homotopyCofiber.sndX φ i (homotopyCofiber.inlX φ j i hij x) = 0 := by
  change (homotopyCofiber.inlX φ j i hij ≫ homotopyCofiber.sndX φ i) x = 0
  rw [homotopyCofiber.inlX_sndX]
  rfl

private lemma sndX_inrX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G) (i : ℤ) (y : G.X i) :
    homotopyCofiber.sndX φ i (homotopyCofiber.inrX φ i y) = y := by
  change (homotopyCofiber.inrX φ i ≫ homotopyCofiber.sndX φ i) y = y
  rw [homotopyCofiber.inrX_sndX]
  rfl

private lemma homotopyCofiber_d_sndX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) (x : (homotopyCofiber φ).X i) :
    homotopyCofiber.sndX φ j (homotopyCofiber.d φ i j x) =
      φ.f j (homotopyCofiber.fstX φ i j hij x) + G.d i j (homotopyCofiber.sndX φ i x) := by
  change (homotopyCofiber.d φ i j ≫ homotopyCofiber.sndX φ j) x =
    (homotopyCofiber.fstX φ i j hij ≫ φ.f j) x + (homotopyCofiber.sndX φ i ≫ G.d i j) x
  rw [homotopyCofiber.d_sndX φ i j hij]
  rfl

private lemma homotopyCofiber_d_fstX_apply {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j k : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) (hjk : (ComplexShape.up ℤ).Rel j k)
    (x : (homotopyCofiber φ).X i) :
    homotopyCofiber.fstX φ j k hjk (homotopyCofiber.d φ i j x) =
      -F.d j k (homotopyCofiber.fstX φ i j hij x) := by
  change (homotopyCofiber.d φ i j ≫ homotopyCofiber.fstX φ j k hjk) x =
    (-homotopyCofiber.fstX φ i j hij ≫ F.d j k) x
  rw [homotopyCofiber.d_fstX φ i j k hij hjk]

private lemma homotopyCofiber_eq_zero_of_proj {R : Type} [Ring R]
    {F G : CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)
    {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j)
    (x : (homotopyCofiber φ).X i)
    (hfst : homotopyCofiber.fstX φ i j hij x = 0)
    (hsnd : homotopyCofiber.sndX φ i x = 0) : x = 0 := by
  let mx : ModuleCat.of R R ⟶ (homotopyCofiber φ).X i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R ((homotopyCofiber φ).X i) x)
  have hmx : mx = 0 := by
    apply homotopyCofiber.ext_to_X φ i j hij
    · apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change homotopyCofiber.fstX φ i j hij ((LinearMap.toSpanSingleton R _ x) (1 : R)) =
        homotopyCofiber.fstX φ i j hij ((0 : ModuleCat.of R R ⟶ (homotopyCofiber φ).X i) (1 : R))
      rw [LinearMap.toSpanSingleton_apply, one_smul, hfst]
      change (0 : F.X j) = homotopyCofiber.fstX φ i j hij 0
      exact (map_zero _).symm
    · apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change homotopyCofiber.sndX φ i ((LinearMap.toSpanSingleton R _ x) (1 : R)) =
        homotopyCofiber.sndX φ i ((0 : ModuleCat.of R R ⟶ (homotopyCofiber φ).X i) (1 : R))
      rw [LinearMap.toSpanSingleton_apply, one_smul, hsnd]
      change (0 : G.X i) = homotopyCofiber.sndX φ i 0
      exact (map_zero _).symm
  have h1 := congrArg (fun m : ModuleCat.of R R ⟶ (homotopyCofiber φ).X i => m (1 : R)) hmx
  change (1 : R) • x = 0 at h1
  rwa [one_smul] at h1

end TwoTermHelpers

section PositivePart

private noncomputable def coneToCoker {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u') :
    CochainComplex.mappingCone (twoTermHom hcomm) ⟶
      twoTermComplex (cokerDifferential hcomm) where
  f
    | 0 => homotopyCofiber.sndX (twoTermHom hcomm) 0 ≫ Limits.cokernel.π f
    | 1 => homotopyCofiber.sndX (twoTermHom hcomm) 1 ≫ Limits.cokernel.π g
    | _ => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    let h := twoTermHom hcomm
    match i with
    | 0 =>
      apply ModuleCat.hom_ext
      ext x
      let x' : (homotopyCofiber h).X 0 := x
      have hL : ((homotopyCofiber.sndX h 0 ≫ Limits.cokernel.π f) ≫
          (twoTermComplex (cokerDifferential hcomm)).d 0 (0 + 1)) x' =
          Limits.cokernel.π g (u' (homotopyCofiber.sndX h 0 x')) := by
        change (cokerDifferential hcomm) (Limits.cokernel.π f (homotopyCofiber.sndX h 0 x')) = _
        exact cokerDifferential_apply hcomm _
      have hR : ((CochainComplex.mappingCone h).d 0 (0 + 1) ≫
          (homotopyCofiber.sndX h 1 ≫ Limits.cokernel.π g)) x' =
          Limits.cokernel.π g (u' (homotopyCofiber.sndX h 0 x')) := by
        change Limits.cokernel.π g (homotopyCofiber.sndX h 1 (homotopyCofiber.d h 0 1 x')) = _
        have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel 0 1) x'
        let b : B := homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1) x'
        let a' : A' := homotopyCofiber.sndX h 0 x'
        have hds' : homotopyCofiber.sndX h 1 (homotopyCofiber.d h 0 1 x') = g b + u' a' := hds
        rw [hds', map_add]
        have hg0 : Limits.cokernel.π g (g b) = 0 := by
          change (g ≫ Limits.cokernel.π g) b = 0
          rw [Limits.cokernel.condition]
          rfl
        rw [hg0, zero_add]
      exact hL.trans hR.symm
    | Int.negSucc 0 =>
      apply ModuleCat.hom_ext
      ext x
      let x' : (homotopyCofiber h).X (-1) := x
      have hL : ((0 : (CochainComplex.mappingCone h).X (Int.negSucc 0) ⟶
          (twoTermComplex (cokerDifferential hcomm)).X (Int.negSucc 0)) ≫
          (twoTermComplex (cokerDifferential hcomm)).d (Int.negSucc 0) (Int.negSucc 0 + 1)) x = 0 := by
        simp
      have hR : ((CochainComplex.mappingCone h).d (Int.negSucc 0) (Int.negSucc 0 + 1) ≫
          (homotopyCofiber.sndX h 0 ≫ Limits.cokernel.π f)) x = 0 := by
        change Limits.cokernel.π f (homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 x')) = 0
        have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x'
        let a : A := homotopyCofiber.fstX h (-1) 0 (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x'
        have hd0 : (twoTermComplex u').d (-1) 0 (homotopyCofiber.sndX h (-1) x') = 0 :=
          twoTermComplex_d_of_ne_zero_apply u' (by decide) _
        have hds' : homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 x') = f a := by
          rw [hds, hd0, add_zero]
          rfl
        rw [hds']
        change (f ≫ Limits.cokernel.π f) a = 0
        rw [Limits.cokernel.condition]
        rfl
      exact hL.trans hR.symm
    | Int.ofNat 1 =>
      exact (twoTermComplex_isZero_X (cokerDifferential hcomm)
        (by decide) (by decide)).eq_of_tgt _ _
    | Int.ofNat (n + 2) =>
      exact (twoTermComplex_isZero_X (cokerDifferential hcomm)
        (by rw [Int.ofNat_eq_natCast]; omega) (by rw [Int.ofNat_eq_natCast]; omega)).eq_of_tgt _ _
    | Int.negSucc (n + 1) =>
      exact (twoTermComplex_isZero_X (cokerDifferential hcomm)
        (by rw [Int.negSucc_eq]; omega) (by rw [Int.negSucc_eq]; omega)).eq_of_tgt _ _

private lemma coneToCoker_quasiIsoAt_negOne {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u')
    (hf : Function.Injective f) :
    QuasiIsoAt (coneToCoker hcomm) (-1) := by
  let h := twoTermHom hcomm
  let C := CochainComplex.mappingCone h
  let D := twoTermComplex (cokerDifferential hcomm)
  have hDX : IsZero (D.X (-1)) := twoTermComplex_isZero_X _ (by decide) (by decide)
  have hDH : IsZero (D.homology (-1)) := isZero_homology_of_isZero hDX
  have hCex : C.ExactAt (-1) := by
    rw [exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x hx
    let x' : (homotopyCofiber h).X (-1) := x
    have hxg : homotopyCofiber.d h (-1) 0 x' = 0 := hx
    have hsnd_d : homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 x') = 0 := by
      rw [hxg, map_zero]
    have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x'
    let a : A := homotopyCofiber.fstX h (-1) 0 (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x'
    have hd0 : (twoTermComplex u').d (-1) 0 (homotopyCofiber.sndX h (-1) x') = 0 :=
      twoTermComplex_d_of_ne_zero_apply u' (by decide) _
    have hfa : f a = 0 := by
      have hds' : homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 x') = f a := by
        rw [hds, hd0, add_zero]
        rfl
      exact hds'.symm.trans hsnd_d
    have ha0 : a = 0 := hf (by rw [hfa, map_zero])
    have hfst0 : homotopyCofiber.fstX h (-1) 0 (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x' = 0 :=
      ha0
    have hsnd0 : homotopyCofiber.sndX h (-1) x' = 0 :=
      isZero_eq_zero (twoTermComplex_isZero_X u' (by decide) (by decide)) _
    exact ⟨0, by
      rw [map_zero]
      exact (homotopyCofiber_eq_zero_of_proj h (by simp : (ComplexShape.up ℤ).Rel (-1) 0)
        x' hfst0 hsnd0).symm⟩
  have hCH : IsZero (C.homology (-1)) := by
    rw [exactAt_iff, ShortComplex.exact_iff_isZero_homology] at hCex
    exact hCex
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_isZero hCH hDH _

private lemma coneToCoker_quasiIsoAt_zero {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u')
    (hg : Function.Injective g) :
    QuasiIsoAt (coneToCoker hcomm) 0 := by
  let h := twoTermHom hcomm
  let D := twoTermComplex (cokerDifferential hcomm)
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  refine shortComplex_quasiIso_of_moduleCat_criteria _ ?_ ?_
  · intro a_bar ha_bar
    obtain ⟨a', ha'⟩ := cokernel_pi_surjective f a_bar
    have hu'a' : Limits.cokernel.π g (u' a') = 0 := by
      rw [← cokerDifferential_apply hcomm a', ha']
      exact ha_bar
    obtain ⟨b, hb⟩ := cokernel_exact_elem g (u' a') hu'a'
    let x₁ : (homotopyCofiber h).X 0 :=
      homotopyCofiber.inlX h 1 0 (by simp : (ComplexShape.up ℤ).Rel 0 1) (-b) +
        homotopyCofiber.inrX h 0 a'
    refine ⟨x₁, 0, ?_, ?_⟩
    · change homotopyCofiber.d h 0 1 x₁ = 0
      apply homotopyCofiber_eq_zero_of_proj h (j := 2) (by simp : (ComplexShape.up ℤ).Rel 1 2)
      · exact isZero_eq_zero (twoTermComplex_isZero_X u (by decide) (by decide)) _
      · have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel 0 1) x₁
        have hfst : homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1) x₁ = -b := by
          dsimp [x₁]
          erw [map_add, fstX_inlX_apply, fstX_inrX_apply, add_zero]
        have hsnd : homotopyCofiber.sndX h 0 x₁ = a' := by
          dsimp [x₁]
          erw [map_add, sndX_inlX_apply, sndX_inrX_apply, zero_add]
        have hsum : g (-b) + u' a' = 0 := by rw [map_neg, hb, neg_add_cancel]
        have hds' : homotopyCofiber.sndX h 1 (homotopyCofiber.d h 0 1 x₁) = g (-b) + u' a' := by
          rw [hds, hfst, hsnd]
          rfl
        exact hds'.trans hsum
    · simp only [map_zero, add_zero]
      change Limits.cokernel.π f (homotopyCofiber.sndX h 0 x₁) = a_bar
      have hsnd : homotopyCofiber.sndX h 0 x₁ = a' := by
        dsimp [x₁]
        erw [map_add, sndX_inlX_apply, sndX_inrX_apply, zero_add]
      rw [hsnd, ha']
  · intro x₁ hx₁ hy₂
    obtain ⟨y₂, hy₂⟩ := hy₂
    let x₁' : (homotopyCofiber h).X 0 := x₁
    have hphi0 : (coneToCoker hcomm).f 0 x₁' = 0 := by
      have hy2' : D.d (-1) 0 y₂ = (coneToCoker hcomm).f 0 x₁' := hy₂
      rw [twoTermComplex_d_of_ne_zero_apply (cokerDifferential hcomm) (by decide) y₂] at hy2'
      exact hy2'.symm
    let b : B := homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1) x₁'
    let a' : A' := homotopyCofiber.sndX h 0 x₁'
    obtain ⟨a, ha⟩ := cokernel_exact_elem f a' hphi0
    have hd_snd : g b + u' a' = 0 := by
      have h0 : homotopyCofiber.sndX h 1 (homotopyCofiber.d h 0 1 x₁') = 0 := by
        rw [show homotopyCofiber.d h 0 1 x₁' = 0 from hx₁, map_zero]
      rw [homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel 0 1) x₁',
        twoTermHom_f_one_apply, twoTermComplex_d_zero_one_apply] at h0
      exact h0
    have hgbu : g (b + u a) = 0 := by
      have hc : g (u a) = u' (f a) := by
        change (u ≫ g) a = (f ≫ u') a
        rw [hcomm]
      rw [map_add, hc, ha]
      exact hd_snd
    have hb_eq : b = -u a := eq_neg_of_add_eq_zero_left (hg (by rw [hgbu, map_zero]))
    let y₁ : (homotopyCofiber h).X (-1) :=
      homotopyCofiber.inlX h 0 (-1) (by simp : (ComplexShape.up ℤ).Rel (-1) 0) a
    refine ⟨y₁, ?_⟩
    change homotopyCofiber.d h (-1) 0 y₁ = x₁'
    have h_fst : homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1)
        (homotopyCofiber.d h (-1) 0 y₁) =
        homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1) x₁' := by
      rw [homotopyCofiber_d_fstX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0)
        (by simp : (ComplexShape.up ℤ).Rel 0 1) y₁, twoTermComplex_d_zero_one_apply]
      have hfst_y : homotopyCofiber.fstX h (-1) 0
          (by simp : (ComplexShape.up ℤ).Rel (-1) 0) y₁ = a :=
        fstX_inlX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) a
      rw [hfst_y]
      exact hb_eq.symm
    have h_snd : homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 y₁) =
        homotopyCofiber.sndX h 0 x₁' := by
      have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) y₁
      have hfst_y : homotopyCofiber.fstX h (-1) 0
          (by simp : (ComplexShape.up ℤ).Rel (-1) 0) y₁ = a :=
        fstX_inlX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) a
      have hd0 : (twoTermComplex u').d (-1) 0 (homotopyCofiber.sndX h (-1) y₁) = 0 :=
        twoTermComplex_d_of_ne_zero_apply u' (by decide) _
      have hds' : homotopyCofiber.sndX h 0 (homotopyCofiber.d h (-1) 0 y₁) = f a := by
        rw [hds, hd0, add_zero]
        change (twoTermHom hcomm).f 0 (homotopyCofiber.fstX h (-1) 0
          (by simp : (ComplexShape.up ℤ).Rel (-1) 0) y₁) = f a
        rw [hfst_y]
        rfl
      rw [hds', ha]
    exact sub_eq_zero.mp (homotopyCofiber_eq_zero_of_proj h (by simp : (ComplexShape.up ℤ).Rel 0 1)
      ((homotopyCofiber h).d (-1) 0 y₁ - x₁')
      (by rw [map_sub]; exact sub_eq_zero.mpr h_fst)
      (by rw [map_sub]; exact sub_eq_zero.mpr h_snd))

private lemma coneToCoker_quasiIsoAt_one {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u') :
    QuasiIsoAt (coneToCoker hcomm) 1 := by
  let h := twoTermHom hcomm
  let D := twoTermComplex (cokerDifferential hcomm)
  rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp)]
  refine shortComplex_quasiIso_of_moduleCat_criteria _ ?_ ?_
  · intro b_bar _
    obtain ⟨b', hb'⟩ := cokernel_pi_surjective g b_bar
    let x₁ : (homotopyCofiber h).X 1 := homotopyCofiber.inrX h 1 b'
    refine ⟨x₁, 0, ?_, ?_⟩
    · have hz2 : IsZero ((CochainComplex.mappingCone h).X 2) := by
        rw [CochainComplex.mappingCone.isZero_X_iff]
        exact ⟨twoTermComplex_isZero_X u (by decide) (by decide),
          twoTermComplex_isZero_X u' (by decide) (by decide)⟩
      exact isZero_eq_zero hz2 _
    · simp only [map_zero, add_zero]
      change Limits.cokernel.π g (homotopyCofiber.sndX h 1 x₁) = b_bar
      have hsnd : homotopyCofiber.sndX h 1 x₁ = b' := sndX_inrX_apply h 1 b'
      rw [hsnd, hb']
  · intro x₁ _ hy₂
    obtain ⟨a_bar, ha_bar⟩ := hy₂
    obtain ⟨a', ha'⟩ := cokernel_pi_surjective f a_bar
    let x₁' : (homotopyCofiber h).X 1 := x₁
    let b' : B' := homotopyCofiber.sndX h 1 x₁'
    have hcok_eq : Limits.cokernel.π g (b' - u' a') = 0 := by
      have ha_bar' : D.d 0 1 a_bar = (coneToCoker hcomm).f 1 x₁' := ha_bar
      have hD01 : D.d 0 1 a_bar = (cokerDifferential hcomm) a_bar := rfl
      have hphi1 : (coneToCoker hcomm).f 1 x₁' = Limits.cokernel.π g b' := rfl
      rw [hD01, ← ha', cokerDifferential_apply hcomm a', hphi1] at ha_bar'
      rw [map_sub, ha_bar', sub_self]
    obtain ⟨b, hb⟩ := cokernel_exact_elem g (b' - u' a') hcok_eq
    let y₁ : (homotopyCofiber h).X 0 :=
      homotopyCofiber.inlX h 1 0 (by simp : (ComplexShape.up ℤ).Rel 0 1) b +
        homotopyCofiber.inrX h 0 a'
    refine ⟨y₁, ?_⟩
    change homotopyCofiber.d h 0 1 y₁ = x₁'
    have h_fst : homotopyCofiber.fstX h 1 2 (by simp : (ComplexShape.up ℤ).Rel 1 2)
        ((homotopyCofiber h).d 0 1 y₁ - x₁') = 0 :=
      isZero_eq_zero (twoTermComplex_isZero_X u (by decide) (by decide)) _
    have h_snd : homotopyCofiber.sndX h 1 ((homotopyCofiber h).d 0 1 y₁ - x₁') = 0 := by
      rw [map_sub]
      have hds := homotopyCofiber_d_sndX_apply h (by simp : (ComplexShape.up ℤ).Rel 0 1) y₁
      have hfst : homotopyCofiber.fstX h 0 1 (by simp : (ComplexShape.up ℤ).Rel 0 1) y₁ = b := by
        dsimp [y₁]
        erw [map_add, fstX_inlX_apply, fstX_inrX_apply, add_zero]
      have hsnd : homotopyCofiber.sndX h 0 y₁ = a' := by
        dsimp [y₁]
        erw [map_add, sndX_inlX_apply, sndX_inrX_apply, zero_add]
      have hds' : homotopyCofiber.sndX h 1 ((homotopyCofiber h).d 0 1 y₁) = g b + u' a' := by
        change homotopyCofiber.sndX h 1 (homotopyCofiber.d h 0 1 y₁) = g b + u' a'
        rw [hds, hfst, hsnd]
        rfl
      rw [hds', hb]
      change (b' - u' a') + u' a' - b' = 0
      abel
    exact sub_eq_zero.mp (homotopyCofiber_eq_zero_of_proj h
      (j := 2) (by simp : (ComplexShape.up ℤ).Rel 1 2) _ h_fst h_snd)

private lemma coneToCoker_quasiIso {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R} {u : A ⟶ B} {u' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (hcomm : u ≫ g = f ≫ u')
    (hf : Function.Injective f) (hg : Function.Injective g) :
    QuasiIso (coneToCoker hcomm) := by
  refine ⟨fun i => ?_⟩
  by_cases hm1 : i = -1
  · subst hm1; exact coneToCoker_quasiIsoAt_negOne hcomm hf
  · by_cases h0 : i = 0
    · subst h0; exact coneToCoker_quasiIsoAt_zero hcomm hg
    · by_cases h1 : i = 1
      · subst h1; exact coneToCoker_quasiIsoAt_one hcomm
      · have hCX : IsZero ((CochainComplex.mappingCone (twoTermHom hcomm)).X i) := by
          rw [CochainComplex.mappingCone.isZero_X_iff]
          exact ⟨twoTermComplex_isZero_X u (by omega) (by omega),
            twoTermComplex_isZero_X u' h0 h1⟩
        have hDX : IsZero ((twoTermComplex (cokerDifferential hcomm)).X i) :=
          twoTermComplex_isZero_X _ h0 h1
        rw [quasiIsoAt_iff_isIso_homologyMap]
        exact isIso_of_isZero (isZero_homology_of_isZero hCX) (isZero_homology_of_isZero hDX) _

end PositivePart

section Counterexample

private lemma counterexample_exists :
    ∃ (R : Type) (_ : Ring R) (A A' B B' : ModuleCat.{0} R)
      (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
      (hcomm : u ≫ g = f ≫ u'),
      ∃ i : ℤ, ¬ Nonempty
        ((CochainComplex.mappingCone (twoTermHom hcomm)).homology i ≅
          (twoTermComplex (cokerDifferential hcomm)).homology i) := by
  refine ⟨ℤ, inferInstance, ModuleCat.of ℤ ℤ, 0, 0, 0, 0, 0, 0, 0, rfl, -1, ?_⟩
  rintro ⟨e⟩
  let h := twoTermHom (R := ℤ) (A := ModuleCat.of ℤ ℤ) (A' := 0) (B := 0) (B' := 0)
    (u := 0) (u' := 0) (f := 0) (g := 0) rfl
  let C := CochainComplex.mappingCone h
  let D := twoTermComplex (cokerDifferential (R := ℤ) (A := ModuleCat.of ℤ ℤ)
    (A' := 0) (B := 0) (B' := 0) (u := 0) (u' := 0) (f := 0) (g := 0) rfl)
  have hDX : IsZero (D.X (-1)) := twoTermComplex_isZero_X _ (by decide) (by decide)
  have hDH : IsZero (D.homology (-1)) := isZero_homology_of_isZero hDX
  have hCH : IsZero (C.homology (-1)) := IsZero.of_iso hDH e
  have hCex : C.ExactAt (-1) := by
    rw [exactAt_iff, ShortComplex.exact_iff_isZero_homology]
    exact hCH
  let x₀ : (homotopyCofiber h).X (-1) :=
    homotopyCofiber.inlX h 0 (-1) (by simp : (ComplexShape.up ℤ).Rel (-1) 0) (1 : ℤ)
  have hxd : homotopyCofiber.d h (-1) 0 x₀ = 0 := by
    apply homotopyCofiber_eq_zero_of_proj h (j := 1) (by simp : (ComplexShape.up ℤ).Rel 0 1)
    · exact isZero_eq_zero (Limits.isZero_zero _) _
    · exact isZero_eq_zero (Limits.isZero_zero _) _
  have hCX2 : IsZero (C.X (-2)) := by
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨twoTermComplex_isZero_X _ (by decide) (by decide),
      twoTermComplex_isZero_X _ (by decide) (by decide)⟩
  have hsc_ex : (C.sc' (-2) (-1) 0).Exact := by
    rwa [exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)] at hCex
  have hmono : Mono (C.sc' (-2) (-1) 0).g :=
    hsc_ex.mono_g (hCX2.eq_of_src _ _)
  have hinj : Function.Injective (C.sc' (-2) (-1) 0).g :=
    (ModuleCat.mono_iff_injective (C.sc' (-2) (-1) 0).g).1 hmono
  have hx0_zero : x₀ = 0 := hinj (by
    change C.d (-1) 0 x₀ = C.d (-1) 0 0
    rw [map_zero]
    exact hxd)
  have h1 : homotopyCofiber.fstX h (-1) 0 (by simp : (ComplexShape.up ℤ).Rel (-1) 0) x₀ =
      (1 : ℤ) :=
    fstX_inlX_apply h (by simp : (ComplexShape.up ℤ).Rel (-1) 0) (1 : ℤ)
  rw [hx0_zero, map_zero] at h1
  change (0 : ℤ) = (1 : ℤ) at h1
  exact one_ne_zero h1.symm

end Counterexample

theorem main_proof :
    (∀ (R : Type) [Ring R] (A A' B B' : ModuleCat.{0} R)
      (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
      (hcomm : u ≫ g = f ≫ u'),
      Function.Injective f → Function.Injective g →
      ∃ φ : CochainComplex.mappingCone (twoTermHom hcomm) ⟶
          twoTermComplex (cokerDifferential hcomm),
        QuasiIso φ) ∧
    (∃ (R : Type) (_ : Ring R) (A A' B B' : ModuleCat.{0} R)
      (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
      (hcomm : u ≫ g = f ≫ u'),
      ∃ i : ℤ, ¬ Nonempty
        ((CochainComplex.mappingCone (twoTermHom hcomm)).homology i ≅
          (twoTermComplex (cokerDifferential hcomm)).homology i)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hcomm hf hg => ⟨coneToCoker hcomm,
    coneToCoker_quasiIso hcomm hf hg⟩, counterexample_exists⟩

end OMA.P370016

theorem OMA.solution : type_of% @OMA.S_mo_370016.main := OMA.P370016.main_proof
