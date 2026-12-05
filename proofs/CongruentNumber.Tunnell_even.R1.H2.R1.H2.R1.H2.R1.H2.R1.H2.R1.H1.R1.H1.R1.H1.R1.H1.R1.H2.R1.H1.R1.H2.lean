import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
noncomputable section
universe u v
open scoped Classical BigOperators Topology Pointwise IsMulCommutative
open CategoryTheory
abbrev Ý : type_of% @Multiplicative.ofAdd := @Multiplicative.ofAdd
abbrev ό : type_of% @Multiplicative.toAdd := @Multiplicative.toAdd
abbrev ĵ : type_of% @Multiplicative.ext := @Multiplicative.ext
abbrev ἀ : type_of% @Additive.ofMul := @Additive.ofMul
abbrev è : type_of% @Subtype.ext := @Subtype.ext
abbrev Ÿ : type_of% @Subtype.val := @Subtype.val
abbrev ñ : type_of% @QuotientGroup.mk' := @QuotientGroup.mk'
abbrev ş : type_of% @QuotientGroup.eq_one_iff := @QuotientGroup.eq_one_iff
abbrev Ž : type_of% @QuotientGroup.mk'_surjective := @QuotientGroup.mk'_surjective
abbrev Ϧ : type_of% @QuotientGroup.leftRel_apply := @QuotientGroup.leftRel_apply
abbrev ᾃ : type_of% @QuotientAddGroup.mk' := @QuotientAddGroup.mk'
abbrev Ψ : type_of% @QuotientAddGroup.eq_zero_iff := @QuotientAddGroup.eq_zero_iff
abbrev ö : type_of% @Fintype.ofFinite := @Fintype.ofFinite
abbrev ĥ : type_of% @Subgroup.inclusion := @Subgroup.inclusion
abbrev ᾴ : type_of% @Subgroup.relIndex_top_right := @Subgroup.relIndex_top_right
abbrev Ϟ : type_of% @Subgroup.index_ne_zero_of_finite := @Subgroup.index_ne_zero_of_finite
abbrev ῆ : type_of% @Subgroup.topologicalClosure_minimal := @Subgroup.topologicalClosure_minimal
abbrev Ρ : type_of% @Subgroup.index_eq_card := @Subgroup.index_eq_card
abbrev Ϝ : type_of% @Function.Bijective := @Function.Bijective
abbrev č : type_of% @Rep.FiniteCyclicGroup.normHomCompSub := @Rep.FiniteCyclicGroup.normHomCompSub
abbrev ℋ : type_of% @Rep.FiniteCyclicGroup.subCompNormHom := @Rep.FiniteCyclicGroup.subCompNormHom
abbrev ά : type_of% @Quotient.out_eq' := @Quotient.out_eq'
abbrev ύ : type_of% @Quotient.out := @Quotient.out
abbrev ὡ : type_of% @Nat.finite_of_card_ne_zero := @Nat.finite_of_card_ne_zero
abbrev ģ : type_of% @Nat.card := @Nat.card
abbrev ļ : type_of% @IsCyclic.commGroup := @IsCyclic.commGroup
abbrev Ω : type_of% @IsCyclic.exists_generator := @IsCyclic.exists_generator
abbrev ť : type_of% @Int.castRingHom := @Int.castRingHom
abbrev ᾋ : type_of% @Subring.le_topologicalClosure := @Subring.le_topologicalClosure
abbrev ᾄ : type_of% @CategoryTheory.Limits.IsZero := @CategoryTheory.Limits.IsZero
abbrev ᾅ : type_of% @MonoidHom.toAdditive := @MonoidHom.toAdditive
abbrev Τ : type_of% @Finset.sum_congr := @Finset.sum_congr
abbrev ė : type_of% @tateCohomology := @tateCohomology
abbrev ď : type_of% @congrArg := @congrArg
abbrev ἃ : type_of% @inferInstance := @inferInstance
abbrev Â := ClosedSubgroup
abbrev Æ := IsTopologicalGroup
abbrev Í := TopologicalSpace
abbrev ð := CompactSpace
abbrev ā := TotallyDisconnectedSpace
abbrev Ğ := T2Space
abbrev Ë := Finite
abbrev ὲ := Fintype
abbrev Ú := Subgroup
abbrev ϊ := AddSubgroup
abbrev Ļ := Multiplicative
abbrev ὢ := Additive
abbrev ῂ := Cardinal
abbrev ē := Group
abbrev Ź := CommGroup
abbrev ϟ := ZMod
abbrev ΰ {G : Type*} [ē G] [Í G] (K L : Â G) := L.1.subgroupOf K.1
abbrev ῤ {G : Type*} [ē G] [Í G] (K L : Â G) := K.1 ⧸ ΰ K L
abbrev ῥ {G : Type*} [ē G] [Í G] (K L : Â G) := (ΰ K L).Normal
abbrev ῦ {G : Type*} [ē G] [Í G] (K L : Â G) := Ë (ῤ K L)
abbrev À : type_of% @Subgroup.mem_subgroupOf := @Subgroup.mem_subgroupOf
abbrev ῧ : type_of% @Cardinal.lt_aleph0_of_finite := @Cardinal.lt_aleph0_of_finite
abbrev Ῠ : type_of% @Cardinal.aleph0 := @Cardinal.aleph0
abbrev Ῡ : type_of% @Classical.choose_spec := @Classical.choose_spec
abbrev Ὺ : type_of% @Classical.choose := @Classical.choose
abbrev Ύ : type_of% @Nat.bijective_iff_surjective_and_card := @Nat.bijective_iff_surjective_and_card
abbrev Ῥ : type_of% @QuotientGroup.quotientMulEquivOfEq := @QuotientGroup.quotientMulEquivOfEq
abbrev ῲ : type_of% @Nat.card_congr := @Nat.card_congr
abbrev ῳ : type_of% @Subgroup.zpowers_eq_closure := @Subgroup.zpowers_eq_closure
abbrev ῴ : type_of% @QuotientGroup.map := @QuotientGroup.map
abbrev ῶ : type_of% @Subgroup.closure_le := @Subgroup.closure_le
abbrev ῷ : type_of% @Quotient.map' := @Quotient.map'
abbrev Α : type_of% @QuotientGroup.mk := @QuotientGroup.mk
abbrev Β : type_of% @Subgroup.zpowers := @Subgroup.zpowers
abbrev Δ : type_of% @Function.Surjective := @Function.Surjective
abbrev Ε : type_of% @Function.Injective := @Function.Injective
abbrev Ζ := IsCyclic
abbrev Η : type_of% @Set.range := @Set.range
abbrev Θ : type_of% @LinearMap.range := @LinearMap.range
abbrev Ι : type_of% @LinearMap.ker := @LinearMap.ker
abbrev Λ : type_of% @Subgroup.closure := @Subgroup.closure
abbrev Ν : type_of% @Finite.of_equiv := @Finite.of_equiv
section
namespace TateCohomology
def Ὺm {R G : Type u} [CommRing R] [ē G] [ὲ G]
    (A : Rep R G) :
    ė A 0 ≅
      (ShortComplex.mk A.norm.toModuleCatHom (groupCohomology.d₀₁ A)
        (Rep.norm_comp_d_eq_zero A)).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk A.norm.toModuleCatHom (groupCohomology.d₀₁ A)
      (Rep.norm_comp_d_eq_zero A)
  let j : (tateComplex A).sc 0 ≅ S :=
    (tateComplex A).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
      ShortComplex.isoMk
        (by exact groupHomology.chainsIso₀ A)
        (groupCohomology.cochainsIso₀ A)
        (groupCohomology.cochainsIso₁ A)
        (by
          change
            CategoryStruct.comp (groupHomology.chainsIso₀ A).hom A.norm.toModuleCatHom =
              CategoryStruct.comp A.tateNorm (groupCohomology.cochainsIso₀ A).hom
          rw [Rep.tateNorm]
          simp)
        (groupCohomology.comp_d₀₁_eq A)
  exact ShortComplex.homologyMapIso j
def ᾐ {R G : Type u} [CommRing R] [Ź G] [ὲ G]
    (A : Rep R G) (g : G) (J : ∀ x, x ∈ Β g) :
    ė A 0 ≅
      (č A g).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk A.norm.toModuleCatHom (groupCohomology.d₀₁ A)
      (Rep.norm_comp_d_eq_zero A)
  let T := č A g
  have B : LinearMap.ker S.g.hom = LinearMap.ker T.g.hom := by
    dsimp [S, T]
    rw [groupCohomology.d₀₁_ker_eq_invariants]
    ext x
    simpa [Rep.sub_hom, sub_eq_zero] using
      Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ g J x
  let F : Ι S.g.hom ≃ₗ[R] Ι T.g.hom :=
    LinearEquiv.ofEq _ _ B
  have j :
      (Θ S.moduleCatToCycles).map F.toLinearMap =
        Θ T.moduleCatToCycles := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      apply è
      rfl
    · rintro ⟨z, rfl⟩
      refine ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
      apply è
      rfl
  let N : S.moduleCatLeftHomologyData.H ≅ T.moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.equiv _ _ F j).toModuleIso
  exact Ὺm A ≪≫
    S.moduleCatHomologyIso ≪≫ N ≪≫ T.moduleCatHomologyIso.symm
def ℱ {R G : Type u} [CommRing R] [Ź G] [ὲ G]
    (A : Rep R G) (g : G) (U : ∀ x, x ∈ Subgroup.zpowers g) :
    ė A (-1) ≅
      (ℋ A g).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk (groupHomology.d₁₀ A) A.norm.toModuleCatHom (Rep.comp_eq_zero A)
  let W : (tateComplex A).sc (-1) ≅ S :=
    (tateComplex A).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.isoMk
        (groupHomology.chainsIso₁ A)
        (groupHomology.chainsIso₀ A)
        (groupCohomology.cochainsIso₀ A)
        (groupHomology.comp_d₁₀_eq A)
        (by simp [S, tateComplex, Rep.tateNorm]; rfl)
  let T := ℋ A g
  have B : LinearMap.range S.f.hom = LinearMap.range T.f.hom := by
    dsimp [S, T]
    rw [groupHomology.range_d₁₀_eq_coinvariantsKer]
    exact Representation.FiniteCyclicGroup.coinvariantsKer_eq_range A.ρ g U
  let P : LinearMap.ker S.g.hom ≃ₗ[R] LinearMap.ker T.g.hom :=
    LinearEquiv.ofEq _ _ rfl
  have j :
      (LinearMap.range S.moduleCatToCycles).map P.toLinearMap =
        LinearMap.range T.moduleCatToCycles := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      have J : S.f z ∈ LinearMap.range T.f.hom := by
        rw [← B]
        exact ⟨z, rfl⟩
      rcases J with ⟨w, O⟩
      refine ⟨w, ?_⟩
      exact è O
    · rintro ⟨w, rfl⟩
      have O : T.f w ∈ LinearMap.range S.f.hom := by
        rw [B]
        exact ⟨w, rfl⟩
      rcases O with ⟨z, J⟩
      refine ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
      exact è J
  let V : S.moduleCatLeftHomologyData.H ≅ T.moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.equiv _ _ P j).toModuleIso
  exact ShortComplex.homologyMapIso W ≪≫
    S.moduleCatHomologyIso ≪≫ V ≪≫ T.moduleCatHomologyIso.symm
end TateCohomology
namespace î
lemma Ġ {G : Type} [ē G] (g : G)
    (d : ∀ x : G, x ∈ Subgroup.zpowers g) : IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact d x
def ë {G : Type} [ē G]
    [Í G] (A : Rep.{0} ℤ G) (K L : Â G)
    (_ : L ≤ K)
    (j : ῥ K L) :
    Rep ℤ (ῤ K L) := Rep.quotientToInvariants
    (Rep.res K.1.subtype A)
    (ΰ K L)
def ῦm {G : Type} [ē G] [ὲ G]
    (A : Rep.{0} ℤ G) (g : G) (j : ∀ x, x ∈ Β g) :
    groupCohomology.H1 A ≅ ė A (-1) := by
  let := Ġ g j
  let := ļ (α := G)
  let e :
      groupCohomology.H1 A ≅
        (ℋ A g).homology := by
    simpa using
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g j 1 (by simp))
  exact e ≪≫ (TateCohomology.ℱ A g j).symm
lemma ϝ
    {G : Type} [ē G] [ὲ G]
    (A : Rep.{0} ℤ G) (g : G) (D : ∀ x, x ∈ Β g)
    (B : ᾄ (ė A (-1))) :
    ∀ x : A.V, A.norm.hom x = 0 →
      ∃ y : A.V, A.ρ g y - y = x := by
  let := Ġ g D
  let := ļ (α := G)
  have E :=
    Limits.IsZero.of_iso B (ῦm A g D)
  let :=
    ModuleCat.subsingleton_of_isZero E
  intro x J
  let := A.hV2
  let x' : Ι A.norm.hom.toLinearMap := ⟨x, J⟩
  have j :
      Rep.FiniteCyclicGroup.groupCohomologyπOdd A g D 1 (by simp) x' = 0 :=
    Subsingleton.elim _ _
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g D 1 (by simp) x').1 j with ⟨y, hy⟩
  exact ⟨y, by simpa [Rep.sub_hom] using hy⟩
end î
section
namespace Subgroup
variable {G : Type u} [ē G]
def Ῠi {H K M : Ú G} (z : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := ῷ (subgroupOfEquivOfLe z) (by
    intro x y j
    rw [Ϧ] at j ⊢
    exact j)
  invFun := ῷ (subgroupOfEquivOfLe z).symm (by
    intro x y j
    rw [Ϧ] at j ⊢
    exact j)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    simpa only [Quotient.map'_mk''] using
      ď Quotient.mk'' ((subgroupOfEquivOfLe z).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    simpa only [Quotient.map'_mk''] using
      ď Quotient.mk'' ((subgroupOfEquivOfLe z).apply_symm_apply x)
def ἒ {M L K : Ú G} (j : M ≤ L) (c : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K j)).trans
    (Equiv.prodCongr (Equiv.refl _) (Ῠi c))
end Subgroup
namespace Ð
variable {G : Type u} {D : Type v} [ē G] [ē D]
def ℎ (d : G →* D) (L K : Ú G) :
    ↑(K ⊓ d.ker) →* ↑(K ⊓ (L ⊔ d.ker)) :=
  ĥ (inf_le_inf le_rfl le_sup_right)
lemma Ⅎ (d : G →* D) (L K : Ú G)
    (x y : ↑(K ⊓ d.ker)) :
    QuotientGroup.leftRel ((L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) x y ↔
      QuotientGroup.leftRel (L.subgroupOf (K ⊓ (L ⊔ d.ker)))
        (ℎ d L K x) (ℎ d L K y) := by
  simp only [Ϧ, À, Subgroup.mem_inf]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, d.ker.mul_mem (d.ker.inv_mem x.2.2) y.2.2⟩
def ϣ (d : G →* D) (L K : Ú G) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) →
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  ῷ (ℎ d L K) fun x y h ↦
    (Ⅎ d L K x y).mp h
lemma ΰz (d : G →* D) (L K : Ú G) :
    Ε (ϣ d L K) := by
  intro j v
  refine Quotient.inductionOn₂ j v ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (Ⅎ d L K x y).mpr
  apply Quotient.eq''.mp
  simpa only [ϣ, Quotient.map'_mk''] using h
lemma ΰp (d : G →* D) {L K : Ú G}
    (H : L ≤ K) : Δ (ϣ d L K) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  have B : (z : G) ∈ d.ker ⊔ L := by
    rw [sup_comm]
    exact z.2.2
  obtain ⟨n, A, l, C, E⟩ :=
    (Subgroup.mem_sup_of_normal_left (s := d.ker) (t := L)).mp B
  have I : n ∈ K := by
    rw [show n = (z : G) * l⁻¹ by rw [← E]; simp]
    exact K.mul_mem z.2.1 (K.inv_mem (H C))
  let n' : ↑(K ⊓ d.ker) := ⟨n, I, A⟩
  refine ⟨Quotient.mk'' n', ?_⟩
  simp only [ϣ, Quotient.map'_mk'']
  apply Quotient.eq''.mpr
  rw [Ϧ, À]
  change n⁻¹ * (z : G) ∈ L
  rw [← E]
  simpa using C
def ℳ (d : G →* D) {L K : Ú G} (a : L ≤ K) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) ≃
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  Equiv.ofBijective (ϣ d L K)
    ⟨ΰz d L K,
      ΰp d a⟩
lemma ΰl (d : G →* D)
    {L K : Ú G} (i : L ≤ K) :
    L.relIndex (K ⊓ (L ⊔ d.ker)) =
      (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  unfold Subgroup.relIndex
  exact ῲ (ℳ d i).symm
lemma ῤx (d : G →* D)
    (L K : Ú G) :
    (L.map d).relIndex (K.map d) =
      (K ⊓ (L ⊔ d.ker)).relIndex K := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, ← Subgroup.inf_relIndex_right,
    inf_comm]
lemma Ἔ (d : G →* D) {L K : Ú G}
    (j : L ≤ K) :
    L.relIndex K =
      (L.map d).relIndex (K.map d) * (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  rw [ῤx,
    ← ΰl d j, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex L (K ⊓ (L ⊔ d.ker)) K
    (fun x hx ↦ ⟨j hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) inf_le_left).symm
def đ (L K : Ú G) : ῂ :=
  Cardinal.mk (K ⧸ L.subgroupOf K)
def Ă {L K : Ú G} (_ : L ≤ K) : ῂ :=
  đ L K
lemma ί {M L K : Ú G}
    (q : M ≤ L) (j : L ≤ K) :
    Ă q * Ă j =
      Ă (q.trans j) := by
  rw [mul_comm, Ă, Ă,
    Ă, đ, đ,
    đ, Cardinal.mul_def]
  exact Cardinal.mk_congr (Subgroup.ἒ q j).symm
def ὕ (d : G →* D) (K : Ú G) :
    K →* K.map d where
  toFun x := ⟨d x.1, ⟨x.1, x.2, rfl⟩⟩
  map_one' := è (map_one d)
  map_mul' x y := è (map_mul d x.1 y.1)
lemma ῥo (d : G →* D) (K : Ú G) :
    Δ (ὕ d K) := by
  rintro ⟨_, x, g, rfl⟩
  exact ⟨⟨x, g⟩, rfl⟩
lemma ᾛ (d : G →* D)
    (H : Ú D) (K : Ú G) (x y : K) :
    QuotientGroup.leftRel ((H.comap d).subgroupOf K) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (K.map d))
        (ὕ d K x) (ὕ d K y) := by
  simp only [Ϧ, À,
    Subgroup.mem_comap]
  change d (x.1⁻¹ * y.1) ∈ H ↔ (d x.1)⁻¹ * d y.1 ∈ H
  rw [map_mul, map_inv]
def ἱ (d : G →* D)
    (H : Ú D) (K : Ú G) :
    (K ⧸ (H.comap d).subgroupOf K) →
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  ῷ (ὕ d K) fun x y h ↦
    (ᾛ d H K x y).mp h
lemma ῦc (d : G →* D)
    (H : Ú D) (K : Ú G) :
    Ε (ἱ d H K) := by
  intro j v
  refine Quotient.inductionOn₂ j v ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (ᾛ d H K x y).mpr
  apply Quotient.eq''.mp
  simpa only [ἱ, Quotient.map'_mk''] using h
lemma ῥy (d : G →* D)
    (H : Ú D) (K : Ú G) :
    Δ (ἱ d H K) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro z
  obtain ⟨x, rfl⟩ := ῥo d K z
  exact ⟨Quotient.mk'' x, by
    simp only [ἱ, Quotient.map'_mk'']⟩
def Ῠk (d : G →* D)
    (H : Ú D) (K : Ú G) :
    (K ⧸ (H.comap d).subgroupOf K) ≃
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  Equiv.ofBijective (ἱ d H K)
    ⟨ῦc d H K,
      ῥy d H K⟩
def ῧs (d : G →* D)
    (L K : Ú G) :
    (K ⧸ (K ⊓ (L ⊔ d.ker)).subgroupOf K) ≃
      (K.map d ⧸ (L.map d).subgroupOf (K.map d)) := by
  have j :
      ((L.map d).comap d).subgroupOf K =
        (K ⊓ (L ⊔ d.ker)).subgroupOf K := by
    ext x
    simp only [À, Subgroup.mem_inf]
    rw [Subgroup.comap_map_eq]
    exact (and_iff_right x.2).symm
  exact (Subgroup.quotientEquivOfEq j.symm).trans
    (Ῠk d (L.map d) K)
lemma ᾗ (d : G →* D)
    (L K : Ú G) :
    Cardinal.lift.{u} (đ (L.map d) (K.map d)) =
      Cardinal.lift.{v}
        (đ (K ⊓ (L ⊔ d.ker)) K) := (ῧs d L K).lift_cardinal_eq.symm
lemma Ὰ (d : G →* D)
    {L K : Ú G} (j : L ≤ K) :
    Ă
      (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf j le_rfl) =
      Ă
        (show L ≤ K ⊓ (L ⊔ d.ker) from fun _ hx ↦
          ⟨j hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) := Cardinal.mk_congr (ℳ d j)
lemma ΰh (d : G →* D)
    {L K : Ú G} (j : L ≤ K) :
    Cardinal.lift.{v} (Ă j) =
      Cardinal.lift.{u}
          (Ă (Subgroup.map_mono (f := d) j)) *
        Cardinal.lift.{v}
          (Ă
            (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf j le_rfl)) := by
  have A : L ≤ K ⊓ (L ⊔ d.ker) := fun _ hx ↦
    ⟨j hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩
  have z : K ⊓ (L ⊔ d.ker) ≤ K := inf_le_left
  calc
    Cardinal.lift.{v} (Ă j) =
        Cardinal.lift.{v}
            (Ă A) *
          Cardinal.lift.{v}
            (Ă z) := by
      rw [← Cardinal.lift_mul, ί A z]
    _ = Cardinal.lift.{v}
            (Ă
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf j le_rfl)) *
          Cardinal.lift.{u}
            (Ă (Subgroup.map_mono (f := d) j)) := by
      have q :
          đ (L ⊓ d.ker) (K ⊓ d.ker) =
            đ L (K ⊓ (L ⊔ d.ker)) := by
        simpa only [Ă] using
          Ὰ d j
      change
        Cardinal.lift.{v}
            (đ L (K ⊓ (L ⊔ d.ker))) *
          Cardinal.lift.{v}
            (đ (K ⊓ (L ⊔ d.ker)) K) =
          Cardinal.lift.{v}
            (đ (L ⊓ d.ker) (K ⊓ d.ker)) *
          Cardinal.lift.{u}
            (đ (L.map d) (K.map d))
      rw [q, ᾗ d L K]
    _ = Cardinal.lift.{u}
            (Ă (Subgroup.map_mono (f := d) j)) *
          Cardinal.lift.{v}
            (Ă
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf j le_rfl)) := mul_comm _ _
open Set
section
variable {G : Type u} [ē G] [Í G] [Æ G]
def Ę (X : Set G) : Prop :=
  (Λ X).topologicalClosure = ⊤
lemma ῥx {X : Set G} :
    Ę (G := G) X ↔
      Dense ((Λ X : Ú G) : Set G) := by
  rw [Ę, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]
def ć (X : Set G) : Â G where
  toSubgroup := (Λ X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _
def ϕ {A : Type v} (φ : A → G) :
    A → (ć (G := G) (Η φ) : Ú G) :=
  fun a ↦
    ⟨φ a, Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨a, rfl⟩)⟩
lemma ύ {A : Type v}
    (φ : A → G) :
    Ę
      (G := (ć (G := G) (Η φ) : Ú G))
      (Η (ϕ (G := G) φ)) := by
  let K := ć (G := G) (Η φ)
  let C : A → (K : Ú G) := ϕ (G := G) φ
  let L := Λ (Η C)
  have k :
      Subgroup.map (K : Ú G).subtype L =
        Λ (Η φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, ῶ]
      rintro y ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · rw [ῶ]
      rintro y ⟨a, rfl⟩
      exact ⟨C a, Subgroup.subset_closure ⟨a, rfl⟩, rfl⟩
  have j :
      ((Ÿ : ↥(K : Ú G) → G) ''
          ((L : Ú ↥(K : Ú G)) : Set ↥(K : Ú G))) =
        ((Subgroup.map (K : Ú G).subtype L : Ú G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, B, rfl⟩
      exact ⟨z, B, rfl⟩
    · rintro ⟨z, B, D⟩
      exact ⟨z, B, D⟩
  rw [ῥx, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp
  · intro _
    rw [closure_subtype]
    rw [j, k]
    exact y.2
lemma ῤc
    {H : Type v} [ē H] [Í H] [Æ H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (k : y ∈ (ć (G := G) X : Ú G)) :
    φ y ∈ (ć (G := H) (φ '' X) : Ú H) := by
  let K :=
    (ć (G := H) (φ '' X) : Ú H).comap
      (φ : G →* H)
  have q : X ⊆ K := by
    intro x w
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨x, w, rfl⟩)
  have j := (ć (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (ῆ _
      ((ῶ (K := K)).2 q) j) k
lemma ϩ
    {H : Type v} [ē H] [Í H] [Æ H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (d : y ∈
      (ć (G := G) ({x} : Set G) : Ú G)) :
    φ y ∈
      (ć (G := H) ({φ x} : Set H) : Ú H) := by
  simpa using
    (ῤc (G := G) (H := H) φ
      (X := ({x} : Set G)) d)
lemma Ὣ
    {H : Type v} [ē H] [Í H] [Æ H]
    (f : Ļ ℤ →* H) (hf : DenseRange f) :
    Ę
      (G := H) ({f (Ý 1)} : Set H) := by
  let g := f (Ý 1)
  have k :
      Η f ⊆
        (((Λ ({g} : Set H)).topologicalClosure : Ú H) :
          Set H) := by
    intro y F
    rcases F with ⟨n, rfl⟩
    have I : f n ∈ Β g := by
      have B : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [B]
      exact (Β g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact Subgroup.le_topologicalClosure _
      (by simpa [g, ῳ] using I)
  have j :
      closure (Η f) ⊆
        (((Λ ({g} : Set H)).topologicalClosure : Ú H) :
          Set H) :=
    closure_minimal k (Subgroup.isClosed_topologicalClosure _)
  rw [Ę]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Η f) := by
    rw [hf.closure_range]
    simp
  exact j hx'
lemma ὣ
    {H : Type v} [ē H] [Í H] [Æ H]
    (f : G →* H) (hf : Continuous f) (k : Δ f)
    {X : Set G} (A : Ę (G := G) X) :
    Ę (G := H) (f '' X) := by
  have z :
      (Λ X).map f = Λ (f '' X) := by
    simpa using MonoidHom.map_closure f X
  have q := DenseRange.topologicalClosure_map_subgroup
      (f := f) (hf := hf) (hf' := k.denseRange)
      (by simpa [Ę] using A)
  rw [Ę, ← z]
  exact q
lemma ὒ
    (N : Ú G) [N.Normal]
    {X : Set G} (b : Ę (G := G) X) :
    Ę
      (G := G ⧸ N) ((ñ N) '' X) :=
  ὣ
    (G := G) (H := G ⧸ N) (ñ N)
    continuous_quotient_mk' (Ž N) b
end
structure ℐ where
  modulus : ℕ
  positive : 0 < modulus
instance (i : ℐ) : NeZero i.modulus :=
  ⟨Nat.ne_of_gt i.positive⟩
def Ο (n : ℕ) (hn : 0 < n) : ℐ :=
  ⟨n, hn⟩
abbrev ῗ : Type 0 :=
  ∀ i : ℐ, ϟ i.modulus
def Ὸ : ℤ →+* ῗ where
  toFun a i := (a : ϟ i.modulus)
  map_zero' := by
    funext i
    exact Int.cast_zero
  map_one' := by
    funext i
    exact Int.cast_one
  map_add' a b := by
    funext i
    exact Int.cast_add a b
  map_mul' a b := by
    funext i
    exact Int.cast_mul a b
def ώ : Subring ῗ :=
  Ὸ.range
abbrev Ἥ : Type 0 :=
  ώ.topologicalClosure
def ú : Type 0 :=
  Ἥ
instance : CommRing ú := by
  change CommRing Ἥ
  infer_instance
instance : Í ú := by
  change Í Ἥ
  infer_instance
instance : IsTopologicalRing ú := by
  change IsTopologicalRing Ἥ
  infer_instance
instance : Ğ ú := by
  change Ğ Ἥ
  infer_instance
instance : ð ú :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure ώ).isClosedEmbedding_subtypeVal
def Ć (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ú (ϟ n) where
  toFun x := (show Ἥ from x).1 (Ο n hn)
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous
      (fun x : Ἥ ↦ x.1 (Ο n hn))
    exact (continuous_apply (Ο n hn)).comp continuous_subtype_val
@[simp] lemma ΐ (n : ℕ) (hn : 0 < n) (a : ℤ) :
    Ć n hn (a : ú) = (a : ϟ n) :=
  rfl
@[simp] lemma Ύq (n : ℕ) (hn : 0 < n) :
    Ć n hn (1 : ú) = 1 := by
  simpa using ΐ n hn 1
namespace ú
lemma ext {x y : ú}
    (h : ∀ n (hn : 0 < n), Ć n hn x = Ć n hn y) :
    x = y := by
  apply è
  funext i
  rcases i with ⟨n, hn⟩
  exact h n hn
end ú
lemma ℴ {m n : ℕ}
    (w : 0 < m) (hn : 0 < n) (j : m ∣ n) (x : ú) :
    ZMod.castHom j (ϟ m) (Ć n hn x) =
      Ć m w x := by
  let f : ῗ → ϟ m :=
    fun z ↦ ZMod.castHom j (ϟ m) (z (Ο n hn))
  let g : ῗ → ϟ m :=
    fun z ↦ z (Ο m w)
  have k : Set.EqOn f g (ώ : Set ῗ) := by
    rintro _ ⟨a, rfl⟩
    exact map_intCast (ZMod.castHom j (ϟ m)) a
  have hf : Continuous f :=
    continuous_of_discreteTopology.comp (continuous_apply (Ο n hn))
  have A : Continuous g :=
    continuous_apply (Ο m w)
  exact k.closure hf A x.2
lemma ᾔ :
    DenseRange (ť ú) := by
  have k : DenseRange
      (Set.inclusion (ᾋ ώ)) := by
    apply (denseRange_inclusion_iff
      (ᾋ ώ)).2
    exact Set.Subset.rfl
  have z :=
    Ὸ.rangeRestrict_surjective.denseRange
  have A :=
    k.comp z
      (continuous_inclusion
        (ᾋ ώ))
  have B :
      Set.inclusion (ᾋ ώ) ∘
          Ὸ.rangeRestrict =
        (fun a : ℤ ↦ ť ú a) := by
    funext a
    apply è
    funext i
    rfl
  rw [B] at A
  exact A
lemma ῦl :
    Ę
      (G := Ļ ú)
      ({Ý (1 : ú)} : Set (Ļ ú)) := by
  let f :=
    AddMonoidHom.toMultiplicative (ť ú).toAddMonoidHom
  have hf : DenseRange f := by
    have q :
        DenseRange (Ý : ú → Ļ ú) :=
      (show Δ
          (Ý : ú → Ļ ú) from
        fun x ↦ ⟨ό x, rfl⟩).denseRange
    have z :=
      q.comp ᾔ continuous_id
    have k :
        DenseRange (ό : Ļ ℤ → ℤ) :=
      (show Δ
          (ό : Ļ ℤ → ℤ) from
        fun a ↦ ⟨Ý a, rfl⟩).denseRange
    simpa [f, Function.comp_def] using
      z.comp k continuous_of_discreteTopology
  simpa [f] using
    (Ὣ f hf)
lemma Ϯ :
    Ε (fun n : ℕ ↦
      (Ý (1 : ú)) ^ n) := by
  intro a b E
  let m := a + b + 1
  have D : 0 < m := by simp [m]
  have G : a < m := by omega
  have H : b < m := by omega
  have x := ď ό E
  have habAdd' : a • (1 : ú) = b • (1 : ú) := by
    simpa using x
  have k := ď (fun z : ú ↦ Ć m D z) habAdd'
  have q : Ć m D (1 : ú) = 1 :=
    rfl
  change Ć m D (a • (1 : ú)) =
      Ć m D (b • (1 : ú)) at k
  rw [map_nsmul, map_nsmul, q] at k
  have B := ď ZMod.val k
  simpa [ZMod.val_natCast_of_lt G, ZMod.val_natCast_of_lt H] using B
def Ĳ (n : ℕ) : ContinuousAddMonoidHom ú ú where
  toFun := fun x ↦ n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y ↦ nsmul_add x y n
  continuous_toFun := continuous_nsmul n
@[simp]
lemma Ὺk (n : ℕ) (x : ú) :
    Ĳ n x = n • x :=
  rfl
lemma ῧy
    {n m : ℕ} (hn : 0 < n) {a b : ϟ (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ϟ m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ϟ m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ϟ m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ϟ m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have k : (n • ((a - b : ℤ) : ϟ (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have A : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using k
  have B : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left B).mp
  simpa [Nat.cast_mul] using A
lemma ō {n : ℕ} (hn : 0 < n) :
    Ε (Ĳ n) := by
  intro x y B
  apply ú.ext
  intro m C
  have q := Nat.mul_pos hn C
  have A : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have D : n • Ć (n * m) q x =
      n • Ć (n * m) q y := by
    simpa only [Ὺk, map_nsmul] using
      ď (fun z : ú ↦ Ć (n * m) q z) B
  rw [← ℴ C q A x,
    ← ℴ C q A y]
  exact ῧy hn D
lemma ℹ (n : ℕ) :
    IsClosed ((Ĳ n).1.range : Set ú) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (Ĳ n))).isClosed
@[simp]
lemma Ὺb (n : ℕ) (hn : 0 < n) (a : ℤ) :
    Ć n hn
        ((ť ú) a) =
      (a : ϟ n) :=
  rfl
lemma Ῠd (n : ℕ) (hn : 0 < n) :
    Δ (Ć n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(ť ú) a, rfl⟩
@[simp]
lemma Ὺu (n : ℕ) (a : ℤ) :
    Ĳ n ((ť ú) a) =
      (ť ú) ((n : ℤ) * a) := by
  apply ú.ext
  intro m d
  simp [nsmul_eq_mul]
lemma ό (n : ℕ) (hn : 0 < n) :
    (Ĳ n).1.range =
      (Ć n hn).1.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change Ć n hn (Ĳ n x) = 0
    change n • Ć n hn x = 0
    simp [nsmul_eq_mul]
  · intro N
    let K :=
      ((Ć n hn).1.ker : Set ú)
    let D :=
      Η (ť ú)
    have F : IsOpen K := by
      have B : IsOpen ({0} : Set (ϟ n)) := isOpen_discrete _
      exact B.preimage (map_continuous (Ć n hn))
    have E : Dense D := ᾔ
    have L : K ∩ D ⊆
        ((Ĳ n).1.range : Set ú) := by
      rintro _ ⟨hzK, a, rfl⟩
      have J : (a : ϟ n) = 0 := by
        simpa [K] using hzK
      have G :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp J
      rcases G with ⟨b, rfl⟩
      refine ⟨(ť ú) b, ?_⟩
      exact Ὺu n b
    have j :=
      (E.open_subset_closure_inter F) N
    exact (closure_minimal L (ℹ n)) j
lemma ᾰ (n : ℕ) (hn : 0 < n) :
    (Ĳ n).1.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [ό n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (Ć n hn).1 (Ῠd n hn)]
  calc
    ģ (↑(⊤ : ϊ (ϟ n))) = ģ (ϟ n) :=
      ῲ
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x ↦ è rfl
          right_inv := fun _ ↦ rfl }
    _ = n := Nat.card_zmod n
lemma Ἁ
    (H : ϊ ú) (C : H.index ≠ 0) :
    H = (Ĳ H.index).1.range := by
  have w : (Ĳ H.index).1.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have j :=
    ᾰ H.index (Nat.pos_of_ne_zero C)
  have k :
      (Ĳ H.index).1.range.relIndex H = 1 := by
    have B :=
      (AddSubgroup.relIndex_mul_index w).trans j
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero C)
    simpa using B
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp k) w
lemma ᾲ
    (H : ϊ ú) {n : ℕ} (hn : 0 < n) (j : H.index = n) :
    H = (Ĳ n).1.range := by
  subst n
  exact Ἁ H
    (Nat.ne_of_gt hn)
def ϲ (n : ℕ) (hn : 0 < n) :
    ú ≃ₜ+ (Ĳ n).1.range := by
  let e :=
    AddMonoidHom.ofInjective (ō hn)
  have z : Continuous e := Continuous.subtype_mk (map_continuous (Ĳ n)) fun x ↦ ⟨x, rfl⟩
  let h :=
    z.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
def Ϣ (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((Ĳ n).1.range) ú :=
  (ϲ n hn).symm
@[simp]
lemma Ῑ (n : ℕ) (hn : 0 < n)
    (y : (Ĳ n).1.range) :
    Ĳ n (Ϣ n hn y) = y.1 := ď Ÿ ((ϲ n hn).apply_symm_apply y)
@[simp]
lemma ℼ (n : ℕ) (hn : 0 < n) (x : ú) :
    Ϣ n hn
      ⟨Ĳ n x, ⟨x, rfl⟩⟩ = x := (ϲ n hn).symm_apply_apply x
open î
section
abbrev Ŋ : Type 0 := Ļ ú
structure Ã (G : Type*) [ē G] [Í G] where
  Þ : G →ₜ* Ŋ
  Ὺc : Δ Þ
variable {G : Type u} [ē G] [Í G]
def å (G : Type u) [ē G] [Í G] : Â G where
  toSubgroup := ⊤
  isClosed' := isClosed_univ
@[simp]
lemma Ῡa (G : Type u) [ē G] [Í G] :
    (å G).1 = ⊤ :=
  rfl
lemma ø (K : Â G) :
    K.1 ≤ (å G).1 :=
  le_top
namespace Ã
def Υ (D : Ã G) : Â G where
  toSubgroup := D.Þ.1.ker
  isClosed' := by
    change IsClosed {g : G | (D.Þ g).toAdd = 0}
    exact isClosed_eq D.Þ.continuous_toFun continuous_const
def ἲ (D : Ã G) (K : Â G) :
    K.1 →ₜ* Ŋ where
  toMonoidHom := D.Þ.1.comp K.1.subtype
  continuous_toFun := D.Þ.continuous_toFun.comp continuous_subtype_val
def Ὥ (D : Ã G) (K : Â G) : Ú Ŋ :=
  (D.ἲ K).1.range
lemma ῇ (D : Ã G) (K : Â G) :
    D.Ὥ K = K.1.map D.Þ.1 := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨g, j, rfl⟩
    exact ⟨⟨g, j⟩, rfl⟩
def ὰ (D : Ã G) (K : Â G) : Â G :=
  K ⊓ D.Υ
@[simp]
lemma Ῡf (D : Ã G) (K : Â G) (g : G) :
    g ∈ D.ὰ K ↔ g ∈ K ∧ D.Þ g = 1 :=
  Iff.rfl
def Ė (D : Ã G) (K : Â G) :
    Ú K.1 :=
  (D.ἲ K).1.ker
instance Ύb (D : Ã G) (K : Â G) :
    (D.Ė K).Normal := by
  rw [Ė]
  infer_instance
@[simp]
lemma œ (D : Ã G) (K : Â G)
    (k : K.1) : k ∈ D.Ė K ↔ D.Þ k.1 = 1 :=
  Iff.rfl
def ϐ (D : Ã G)
    (K : Â G) : ῂ :=
  Ă
    (show D.Ὥ K ≤ (⊤ : Ú Ŋ) from le_top)
def Ἅ (D : Ã G) (K : Â G) : Type :=
  (⊤ : Ú Ŋ) ⧸ (D.Ὥ K).subgroupOf ⊤
@[simp] lemma ἥ
    (D : Ã G) (K : Â G) :
    D.ϐ K = Cardinal.mk (D.Ἅ K) :=
  rfl
structure Ó (D : Ã G) where
  Á : Â G
  Ῐ : Ë (D.Ἅ Á)
namespace Ó
variable {D : Ã G}
abbrev toSubgroup (K : Ó D) : Ú G :=
  K.Á.1
instance (K : Ó D) :
    Ë (D.Ἅ K.Á) :=
  K.Ῐ
def È (K : Ó D) : ℕ+ := by
  let : Nonempty (D.Ἅ K.Á) := ⟨Α 1⟩
  exact ⟨ģ (D.Ἅ K.Á), Nat.card_pos⟩
@[simp] lemma ℑ (K : Ó D) :
    (K.È : ℕ) = ģ (D.Ἅ K.Á) :=
  rfl
@[simp] lemma Ἑ
    (K : Ó D) :
    D.ϐ K.Á = ((K.È : ℕ) : ῂ) := by
  change Cardinal.mk (D.Ἅ K.Á) =
    (ģ (D.Ἅ K.Á) : ῂ)
  exact Nat.cast_card.symm
end Ó
structure Ù (G : Type*) [ē G] [Í G] where
  Á : Â G
  Ê : Â G
  Ä : Á.1 ≤ Ê.1
namespace Ù
def Φ (E : Ù G) : Ú E.Ê.1 :=
  ΰ E.Ê E.Á
def Ϥ (E : Ù G) : Type u :=
  E.Ê.1 ⧸ E.Φ
def Ὗ (E : Ù G) : ῂ :=
  Ă E.Ä
def ĕ
    (E : Ù G) (D : Ã G) : ῂ :=
  Ă (Subgroup.map_mono (f := D.Þ.1) E.Ä)
def Œ
    (E : Ù G) (D : Ã G) : ῂ :=
  Ă
    (show E.Á.1 ⊓ D.Þ.1.ker ≤
      E.Ê.1 ⊓ D.Þ.1.ker from
        inf_le_inf E.Ä le_rfl)
lemma ϙ
    (E : Ù G) (D : Ã G) :
    E.Ὗ =
      Cardinal.lift.{u} (E.ĕ D) *
        E.Œ D := by
  simpa [Ὗ, ĕ,
    Œ] using
    (ΰh
      D.Þ.1 E.Ä)
lemma Ŧ
    (E : Ù G) (D : Ã G) :
    E.ĕ D * D.ϐ E.Ê =
      D.ϐ E.Á := by
  change
    đ
        (E.Á.1.map D.Þ.1)
        (E.Ê.1.map D.Þ.1) *
      đ (D.Ὥ E.Ê) (⊤ : Ú Ŋ) =
        đ (D.Ὥ E.Á) (⊤ : Ú Ŋ)
  rw [D.ῇ,
    D.ῇ]
  simpa only [Ă] using
    (ί
      (Subgroup.map_mono (f := D.Þ.1) E.Ä)
      (show E.Ê.1.map D.Þ.1 ≤
        (⊤ : Ú Ŋ) from le_top))
structure Ύc (G : Type*) [ē G] [Í G] where
  top : Â G
  Ὤ : Â G
  Ê : Â G
  ŧ : top.1 ≤ Ὤ.1
  Ş : Ὤ.1 ≤ Ê.1
namespace Ύc
variable (T : Ύc G)
def ℽ : Ù G where
  Á := T.top
  Ê := T.Ὤ
  Ä := T.ŧ
def ℾ : Ù G where
  Á := T.Ὤ
  Ê := T.Ê
  Ä := T.Ş
def Ό : Ù G where
  Á := T.top
  Ê := T.Ê
  Ä := T.ŧ.trans T.Ş
lemma Ῡs :
    T.ℽ.Ὗ * T.ℾ.Ὗ =
      T.Ό.Ὗ := ί T.ŧ T.Ş
end Ύc
def Ą (E : Ù G) (D : Ã G) : Prop :=
  E.Ê.1 ⊓ D.Þ.1.ker ≤ E.Á.1
def Û (E : Ù G) (D : Ã G) : Prop :=
  E.Ê.1.map D.Þ.1 ≤
    E.Á.1.map D.Þ.1
lemma ů (E : Ù G) (D : Ã G) :
    E.Ą D ↔
      E.Ê.1 ⊓ D.Þ.1.ker ≤ E.Á.1 :=
  Iff.rfl
lemma ő (E : Ù G) (D : Ã G) :
    E.Û D ↔
      E.Ê.1.map D.Þ.1 ≤
        E.Á.1.map D.Þ.1 :=
  Iff.rfl
end Ù
structure ň (K : Â G) where
  Á : Â G
  Ä : Á.1 ≤ K.1
  İ : ῥ K Á
namespace ň
variable {K : Â G}
def toÙ (L : ň K) :
    Ã.Ù G where
  Á := L.Á
  Ê := K
  Ä := L.Ä
def É (L : ň K) : Type u :=
  ῤ K L.Á
def Û (L : ň K) (D : Ã G) : Prop :=
  L.toÙ.Û D
instance ῥz (L : ň K) :
    ῥ K L.Á :=
  L.İ
instance ῦe (L : ň K) :
    ē L.É := by
  change ē
    (ῤ K L.Á)
  infer_instance
def Î (L : ň K) :
    L.É ≃*
      (ῤ K L.Á) :=
  MulEquiv.refl _
lemma ő (L : ň K)
    (D : Ã G) :
    L.Û D ↔
      K.1.map D.Þ.1 ≤
        L.Á.1.map D.Þ.1 :=
  L.toÙ.ő D
end ň
structure ß (G : Type*) [ē G] [Í G]
    extends Ù G where
  ă :
    ῦ toÙ.Ê toÙ.Á
namespace ß
variable (E : ß G)
def Φ : Ú E.Ê.1 :=
  ΰ E.Ê E.Á
def Ϥ : Type u :=
  E.Ê.1 ⧸ E.Φ
def ĳ (Á Ê : Â G)
    (Ä : Á.1 ≤ Ê.1)
    [a : ῦ Ê Á] :
    ß G where
  Á := Á
  Ê := Ê
  Ä := Ä
  ă := a
def Ą (D : Ã G) : Prop :=
  E.toÙ.Ą D
def Û (D : Ã G) : Prop :=
  E.toÙ.Û D
@[simp] lemma Ύs (D : Ã G) :
    E.Ą D ↔ E.toÙ.Ą D :=
  Iff.rfl
@[simp] lemma Ύj (D : Ã G) :
    E.Û D ↔ E.toÙ.Û D :=
  Iff.rfl
lemma ů (D : Ã G) :
    E.Ą D ↔
      E.Ê.1 ⊓ D.Þ.1.ker ≤ E.Á.1 :=
  E.toÙ.ů D
lemma ő (D : Ã G) :
    E.Û D ↔
      E.Ê.1.map D.Þ.1 ≤
        E.Á.1.map D.Þ.1 :=
  E.toÙ.ő D
instance Ύu :
    Ë E.Ϥ := by
  simpa [Ϥ, Φ] using E.ă
instance Ύd :
    ῦ E.Ê E.Á :=
  E.ă
lemma Ῠa :
    E.toÙ.Ὗ < Ῠ := ῧ _
lemma ὸ (D : Ã G) :
    Cardinal.lift.{u}
          (E.toÙ.ĕ D) <
        Ῠ ∧
      E.toÙ.Œ D <
        Ῠ := by
  have g :
      E.toÙ.ĕ D ≠ 0 := by
    rw [Ù.ĕ,
      Ă, đ]
    exact Cardinal.mk_ne_zero _
  have A :
      Cardinal.lift.{u}
          (E.toÙ.ĕ D) ≠ 0 := by
    intro B
    exact g (Cardinal.lift_eq_zero.mp B)
  have j :
      E.toÙ.Œ D ≠ 0 := by
    rw [Ù.Œ,
      Ă, đ]
    exact Cardinal.mk_ne_zero _
  apply (Cardinal.mul_lt_aleph0_iff_of_ne_zero
    A j).mp
  rw [← E.toÙ.ϙ D]
  exact E.Ῠa
lemma ὃ
    (D : Ã G) :
    E.toÙ.ĕ D <
      Ῠ :=
  Cardinal.lift_lt_aleph0.mp (E.ὸ D).1
lemma ᾮ
    (D : Ã G) :
    E.toÙ.Œ D <
      Ῠ :=
  (E.ὸ D).2
instance Ύk (D : Ã G) :
    Ë
      (↥(E.Ê.1.map D.Þ.1) ⧸
        (E.Á.1.map D.Þ.1).subgroupOf
          (E.Ê.1.map D.Þ.1)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [Ù.ĕ,
    Ă, đ] using
      E.ὃ D
instance Ὺy (D : Ã G) :
    Ë
      (↥(E.Ê.1 ⊓ D.Þ.1.ker) ⧸
        (E.Á.1 ⊓ D.Þ.1.ker).subgroupOf
          (E.Ê.1 ⊓ D.Þ.1.ker)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [Ù.Œ,
    Ă, đ] using
      E.ᾮ D
def Þ : ℕ+ :=
  by
    let : Nonempty E.Ϥ :=
      ⟨Α 1⟩
    exact ⟨ģ E.Ϥ, Nat.card_pos⟩
def È (D : Ã G) : ℕ+ :=
  ⟨ģ
      (↥(E.Ê.1.map D.Þ.1) ⧸
        (E.Á.1.map D.Þ.1).subgroupOf
          (E.Ê.1.map D.Þ.1)),
    Nat.card_pos⟩
def Έ (D : Ã G) : ℕ+ :=
  ⟨ģ
      (↥(E.Ê.1 ⊓ D.Þ.1.ker) ⧸
        (E.Á.1 ⊓ D.Þ.1.ker).subgroupOf
          (E.Ê.1 ⊓ D.Þ.1.ker)),
    Nat.card_pos⟩
@[simp] lemma ℿ :
    (E.Þ : ℕ) = ģ E.Ϥ :=
  rfl
@[simp] lemma ℑ (D : Ã G) :
    (E.È D : ℕ) =
      ģ
        (↥(E.Ê.1.map D.Þ.1) ⧸
          (E.Á.1.map D.Þ.1).subgroupOf
            (E.Ê.1.map D.Þ.1)) :=
  rfl
@[simp] lemma Ῠx (D : Ã G) :
    (E.Έ D : ℕ) =
      ģ
        (↥(E.Ê.1 ⊓ D.Þ.1.ker) ⧸
          (E.Á.1 ⊓ D.Þ.1.ker).subgroupOf
            (E.Ê.1 ⊓ D.Þ.1.ker)) :=
  rfl
@[simp] lemma ᾥ :
    E.Á.1.relIndex E.Ê.1 = (E.Þ : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.ℿ]
  rfl
@[simp] lemma Ţ :
    (ΰ E.Ê E.Á).index = (E.Þ : ℕ) := by
  rw [Subgroup.index, E.ℿ]
  rfl
@[simp] lemma Ϭ (D : Ã G) :
    (E.Á.1.map D.Þ.1).relIndex
        (E.Ê.1.map D.Þ.1) =
      (E.È D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.ℑ]
@[simp] lemma ὐ (D : Ã G) :
    (E.Á.1 ⊓ D.Þ.1.ker).relIndex
        (E.Ê.1 ⊓ D.Þ.1.ker) =
      (E.Έ D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.Ῠx]
lemma ᾖ (D : Ã G) :
    (E.Þ : ℕ) =
      (E.È D : ℕ) * (E.Έ D : ℕ) := by
  rw [← E.ᾥ, ← E.Ϭ D,
    ← E.ὐ D]
  exact Ἔ
    D.Þ.1 E.Ä
lemma ΰg (D : Ã G)
    (j : E.Ą D) :
    (E.Έ D : ℕ) = 1 := by
  rw [← E.ὐ D,
    Subgroup.relIndex_eq_one]
  intro x f
  exact ⟨j f, f.2⟩
lemma ŵ (D : Ã G)
    (f : E.Û D) :
    (E.È D : ℕ) = 1 := by
  rw [← E.Ϭ D,
    Subgroup.relIndex_eq_one]
  exact f
lemma ι (D : Ã G) :
    E.Û D ↔ (E.È D : ℕ) = 1 := by
  constructor
  · exact E.ŵ D
  · intro h
    rw [ő]
    rw [← E.Ϭ D,
      Subgroup.relIndex_eq_one] at h
    exact h
lemma Ἦ (D : Ã G)
    (h : (E.È D : ℕ) = 1) : E.Û D :=
  (E.ι D).2 h
lemma Į (D : Ã G)
    (c : E.Ą D) :
    (E.È D : ℕ) = (E.Þ : ℕ) := by
  rw [E.ᾖ D,
    E.ΰg D c, mul_one]
@[simp] lemma Ἇ (D : Ã G) :
    E.toÙ.ĕ D =
      ((E.È D : ℕ) : ῂ) := (Nat.cast_card).symm
end ß
structure Ϙ (G : Type*) [ē G] [Í G]
    extends Ù.Ύc G where
  ἅ : Ë toΎc.ℽ.Ϥ
  ϰ : Ë toΎc.ℾ.Ϥ
namespace Ϙ
variable (T : Ϙ G)
instance Ύr :
    ῦ T.Ὤ T.top :=
  T.ἅ
instance Ύp :
    ῦ T.Ê T.Ὤ :=
  T.ϰ
end Ϙ
namespace Ó
variable {D : Ã G}
def Ῡn (D : Ã G)
    (Á : Â G) (Ê : Ó D)
    (Ä : Á.1 ≤ Ê.Á.1)
    [Ë
      (↥(Ê.Á.1.map D.Þ.1) ⧸
        (Á.1.map D.Þ.1).subgroupOf
          (Ê.Á.1.map D.Þ.1))] :
    Ó D where
  Á := Á
  Ῐ := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    rw [← D.ἥ]
    let E : Ù G := {
      Á := Á
      Ê := Ê.Á
      Ä := Ä
    }
    rw [← E.Ŧ D]
    apply Cardinal.mul_lt_aleph0_iff.mpr
    exact Or.inr (Or.inr ⟨by
      exact ῧ _, by
      rw [D.ἥ]
      exact ῧ _⟩)
end Ó
structure Đ (D : Ã G) where
  Á : Ó D
  Ê : Ó D
  Ä : Á.Á.1 ≤ Ê.Á.1
  ă :
    ῦ Ê.Á Á.Á
namespace Đ
variable {D : Ã G}
def Ö (E : Đ D) :
    ß G where
  Á := E.Á.Á
  Ê := E.Ê.Á
  Ä := E.Ä
  ă := E.ă
instance (E : Đ D) :
    ῦ E.Ê.Á E.Á.Á :=
  E.ă
def È (E : Đ D) : ℕ+ :=
  E.Ö.È D
end Đ
end Ã
structure Ü (G : Type u) [ē G] [Í G] where
  Á : Â G
  ě : ῦ (å G) Á
namespace Ü
def Ö (K : Ü G) :
    Ã.ß G where
  Á := K.Á
  Ê := å G
  Ä := ø K.Á
  ă := K.ě
instance (K : Ü G) :
    ῦ (å G) K.Á :=
  K.ě
abbrev ç
    (K : Ü G) (D : Ã G) :
    Ã.Ó D where
  Á := K.Á
  Ῐ := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    change
      đ (D.Ὥ K.Á)
        (⊤ : Ú Ŋ) < Ῠ
    rw [D.ῇ]
    have htop :
        (å G).1.map D.Þ.1 = ⊤ := by
      rw [Ῡa]
      exact Subgroup.map_top_of_surjective _ D.Ὺc
    rw [← htop]
    simpa only [Ü.Ö,
      Ã.Ù.ĕ, Ă] using
      K.Ö.ὃ D
def È (K : Ü G)
    (D : Ã G) : ℕ+ :=
  (K.ç D).È
end Ü
structure æ (G : Type u)
    [ē G] [Í G] where
  Á : Ü G
  Ê : Ü G
  Ä : Á.Á.1 ≤ Ê.Á.1
  ă :
    ῦ Ê.Á Á.Á
namespace æ
abbrev ĳ (Á : Â G)
    (Ê : Ü G)
    (Ä : Á.1 ≤ Ê.Á.1)
    [ă : ῦ Ê.Á Á] :
    æ G where
  Á := {
    Á := Á
    ě := by
      apply Cardinal.lt_aleph0_iff_finite.mp
      let T : Ã.Ù.Ύc G := {
        top := Á
        Ὤ := Ê.Á
        Ê := å G
        ŧ := Ä
        Ş := ø Ê.Á }
      change T.Ό.Ὗ < Ῠ
      rw [← T.Ῡs]
      apply Cardinal.mul_lt_aleph0
      · change Cardinal.mk
          (ῤ Ê.Á Á) < Ῠ
        exact ῧ _
      · change Cardinal.mk
          (ῤ (å G) Ê.Á) < Ῠ
        exact ῧ _ }
  Ê := Ê
  Ä := Ä
  ă := ă
abbrev Ö (E : æ G) :
    Ã.ß G where
  Á := E.Á.Á
  Ê := E.Ê.Á
  Ä := E.Ä
  ă := E.ă
abbrev Ą (E : æ G) (D : Ã G) : Prop :=
  E.Ö.Ą D
def Û (E : æ G)
    (D : Ã G) : Prop :=
  E.Ö.Û D
def Þ (E : æ G) : ℕ+ :=
  E.Ö.Þ
def È (E : æ G)
    (D : Ã G) : ℕ+ :=
  E.Ö.È D
lemma Į
    (E : æ G) (D : Ã G)
    (b : E.Ą D) :
    (E.È D : ℕ) = (E.Þ : ℕ) :=
  E.Ö.Į D b
instance (E : æ G) :
    ῦ E.Ê.Á E.Á.Á :=
  E.ă
def Ἢ
    (E : æ G) (D : Ã G) :
    Ã.Đ D where
  Á := E.Á.ç D
  Ê := E.Ê.ç D
  Ä := E.Ä
  ă := E.ă
end æ
end
section
variable {G : Type*} [ē G] [Í G]
namespace Ã
def ℒ (D : Ã G) (K : Â G) : ϊ ú :=
  Subgroup.toAddSubgroup' (D.Ὥ K)
@[simp]
lemma ⅅ (D : Ã G)
    (K : Ó D) :
    (D.ℒ K.Á).index = (K.È : ℕ) := by
  change (D.Ὥ K.Á).index = (K.È : ℕ)
  rw [← ᾴ]
  exact K.ℑ.symm
lemma ᾬ (D : Ã G)
    (K : Ó D) :
    D.ℒ K.Á =
      (Ĳ (K.È : ℕ)).1.range := by
  apply ᾲ
  · exact K.È.2
  · exact D.ⅅ K
def Ķ (D : Ã G)
    (K : Ó D) (k : K.Á.1) :
    (Ĳ (K.È : ℕ)).1.range := by
  refine ⟨(D.Þ k.1).toAdd, ?_⟩
  rw [← D.ᾬ K]
  exact ⟨k, rfl⟩
def ô (D : Ã G) (K : Ó D) :
    K.Á.1 →ₜ* Ŋ where
  toFun k := Ý
    (Ϣ (K.È : ℕ) K.È.2
      (D.Ķ K k))
  map_one' := by
    apply ĵ
    change Ϣ (K.È : ℕ) K.È.2
      (D.Ķ K 1) = 0
    rw [show D.Ķ K 1 = 0 by
      apply è
      exact ď ό (map_one D.Þ)]
    exact map_zero (Ϣ (K.È : ℕ) K.È.2)
  map_mul' x y := by
    apply ĵ
    rw [show D.Ķ K (x * y) =
        D.Ķ K x +
          D.Ķ K y by
      apply è
      exact ď ό
        (map_mul D.Þ x.1 y.1)]
    exact map_add (Ϣ (K.È : ℕ) K.È.2) _ _
  continuous_toFun := by
    apply (map_continuous
      (Ϣ (K.È : ℕ) K.È.2)).comp
    exact Continuous.subtype_mk
      (D.ἲ K.Á).continuous_toFun
      (fun k ↦ (D.Ķ K k).2)
lemma Ń (D : Ã G)
    (K : Ó D) (k : K.Á.1) :
    (K.È : ℕ) • (D.ô K k).toAdd =
      (D.Þ k.1).toAdd := Ῑ (K.È : ℕ) K.È.2
    (D.Ķ K k)
lemma Ŝ (D : Ã G)
    (K : Ó D) :
    Δ (D.ô K) := by
  intro z
  have q : (K.È : ℕ) • z.toAdd ∈
      D.ℒ K.Á := by
    rw [D.ᾬ K]
    exact ⟨z.toAdd, rfl⟩
  have s := q
  obtain ⟨k, B⟩ := s
  refine ⟨k, ?_⟩
  apply ĵ
  apply ō K.È.2
  change (K.È : ℕ) • (D.ô K k).toAdd =
    (K.È : ℕ) • z.toAdd
  rw [D.Ń K k]
  exact ď ό B
lemma Ἒ (D : Ã G)
    (K : Ó D) :
    (D.ô K).1.ker = D.Ė K.Á := by
  ext k
  constructor
  · intro j
    change D.Þ k.1 = 1
    apply ĵ
    rw [← D.Ń K k]
    change (K.È : ℕ) • (D.ô K k).toAdd = 0
    rw [show D.ô K k = 1 from j]
    simp
  · intro j
    apply ĵ
    apply ō K.È.2
    change (K.È : ℕ) • (D.ô K k).toAdd =
      (K.È : ℕ) • (1 : Ŋ).toAdd
    rw [D.Ń K k]
    rw [show D.Þ k.1 = 1 from j]
    simp
lemma Đ.ϋ
    (D : Ã G) (E : Đ D) :
    (E.È : ℕ) * (E.Ê.È : ℕ) =
      (E.Á.È : ℕ) := by
  have h :=
    Ù.Ŧ
      E.Ö.toÙ D
  rw [E.Ö.Ἇ D] at h
  change ((E.È : ℕ) : ῂ) *
      D.ϐ E.Ê.Á =
    D.ϐ E.Á.Á at h
  rw [E.Ê.Ἑ,
    E.Á.Ἑ] at h
  exact_mod_cast h
lemma ᾊ (D : Ã G)
    (E : Đ D)
    (l : E.Á.Á.1) :
    (D.ô E.Ê (ĥ E.Ä l)).toAdd =
      (E.È : ℕ) •
        (D.ô E.Á l).toAdd := by
  apply ō E.Ê.È.2
  change (E.Ê.È : ℕ) •
      (D.ô E.Ê (ĥ E.Ä l)).toAdd =
    (E.Ê.È : ℕ) •
      ((E.È : ℕ) •
        (D.ô E.Á l).toAdd)
  rw [D.Ń E.Ê]
  change (D.Þ l.1).toAdd = _
  rw [smul_smul, Nat.mul_comm (E.Ê.È : ℕ),
    E.ϋ D,
    D.Ń E.Á]
end Ã
end
section
variable {G : Type u} [ē G] [Í G]
lemma ή
    (H : ϊ ú) (A : H.index ≠ 0) (z : ú) :
    ∃ n : ℕ, 0 < n ∧ z - n • (1 : ú) ∈ H := by
  let m := H.index
  have k := Nat.pos_of_ne_zero A
  let r := Ć m k z
  let n : ℕ := r.val + m
  refine ⟨n, Nat.add_pos_right r.val k, ?_⟩
  rw [Ἁ H A,
    ό m k]
  change Ć m k (z - n • (1 : ú)) = 0
  rw [map_sub, map_nsmul]
  have j : Ć m k (1 : ú) = 1 :=
    rfl
  rw [j]
  rw [nsmul_eq_mul, mul_one]
  have : NeZero m := ⟨Nat.ne_of_gt k⟩
  have hn : (n : ϟ m) = r := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [hn, sub_self]
namespace Ã
def Ô (D : Ã G) (K L : Â G)
    (_ : L ≤ K) : Ú K.1 :=
  ΰ K L ⊓ D.Ė K
instance Ὺn (D : Ã G)
    (K L : Â G) (d : L ≤ K)
    [ῥ K L] :
    (D.Ô K L d).Normal := by
  rw [Ô]
  infer_instance
lemma ᾌ
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (f : L ≤ K.Á) :
    D.Ô K.Á L f ≤
      (D.ô K).1.ker := by
  intro x g
  rw [D.Ἒ K]
  exact g.2
def ą (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L] :
    (K.Á.1 ⧸ D.Ô K.Á L b) →* Ŋ :=
  QuotientGroup.lift (D.Ô K.Á L b)
    (D.ô K).1
    (D.ᾌ K L b)
@[simp]
lemma ἓ (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (k : K.Á.1) :
    D.ą K L b (Α k) =
      D.ô K k :=
  rfl
def Ŕ (D : Ã G) (K L : Â G)
    (b : L ≤ K)
    [ῥ K L] :
    (K.1 ⧸ D.Ô K L b) →*
      (ῤ K L) :=
  ῴ (D.Ô K L b)
    (ΰ K L) (MonoidHom.id K.1) inf_le_left
@[simp]
lemma Ῠh (D : Ã G)
    (K L : Â G) (b : L ≤ K)
    [ῥ K L]
    (k : K.1) :
    D.Ŕ K L b (Α k) =
      Α k :=
  rfl
def á (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [hLnormal : ῥ K.Á L] : Type u :=
  {σ : K.Á.1 ⧸ D.Ô K.Á L b //
    ∃ n : ℕ, 0 < n ∧
      D.ą K L b σ =
        (Ý (1 : ú)) ^ n}
def ī (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L] :
    D.á K L b →
      (ῤ K.Á L) :=
  fun σ ↦ D.Ŕ K.Á L b σ.1
def ῢ (D : Ã G)
    (K : Ó D) (L : Â G)
    (_ : L ≤ K.Á) : ϊ ú :=
  Subgroup.toAddSubgroup'
    ((ΰ K.Á L).map
      (D.ô K).1)
lemma ῌ
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (A : L ≤ K.Á)
    [ῦ K.Á L] :
    (D.ῢ K L A).index ≠ 0 := by
  let E := ΰ K.Á L
  let C := (D.ô K).1
  let H := E.map C
  have N := Subgroup.le_comap_map C E
  have F :=
    Subgroup.index_dvd_of_le N
  have q :=
    Subgroup.index_comap_of_surjective H (D.Ŝ K)
  have k := q ▸ F
  have J := E.index_ne_zero_of_finite
  have I : H.index ≠ 0 := by
    intro B
    rw [B] at k
    exact J (zero_dvd_iff.mp k)
  exact I
lemma Ἰ (D : Ã G)
    (K : Ó D) (L : Â G)
    (z : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L] :
    Δ (D.ī K L z) := by
  intro σ
  refine Quotient.inductionOn' σ ?_
  intro s
  let H := D.ῢ K L z
  have T :=
    D.ῌ K L z
  obtain ⟨n, hn, I⟩ :=
    ή H T
      (D.ô K s).toAdd
  have B : n • (1 : ú) - (D.ô K s).toAdd ∈ H := by
    simpa [sub_eq_add_neg, add_comm] using H.neg_mem I
  change Ý
      (n • (1 : ú) - (D.ô K s).toAdd) ∈
    (ΰ K.Á L).map
      (D.ô K).1 at B
  obtain ⟨l, R, J⟩ := B
  let t : K.Á.1 := s * l
  let q : K.Á.1 ⧸ D.Ô K.Á L z :=
    Α t
  have P : D.ą K L z q =
      (Ý (1 : ú)) ^ n := by
    apply ĵ
    change (D.ô K (s * l)).toAdd =
      n • (1 : ú)
    rw [map_mul]
    change (D.ô K s).toAdd +
        (D.ô K l).toAdd = n • (1 : ú)
    have hdl' := ď ό J
    change (D.ô K l).toAdd =
      n • (1 : ú) - (D.ô K s).toAdd at hdl'
    rw [hdl']
    abel
  let U : D.á K L z := ⟨q, n, hn, P⟩
  refine ⟨U, ?_⟩
  change Α (s * l) = Α s
  apply QuotientGroup.eq.mpr
  change (s * l)⁻¹ * s ∈ ΰ K.Á L
  simpa [mul_inv_rev, mul_assoc] using
    (ΰ K.Á L).inv_mem R
end Ã
end
end Ð
namespace QuotientGroup
lemma ῤp
    {G : Type*} [ē G] [Í G] [Æ G]
    [ð G] [Ğ G] [ā G]
    (N : Ú G) [N.Normal] (η : IsClosed (N : Set G)) :
    ā (G ⧸ N) := by
  let q := ñ N
  have α : Pairwise (fun a b : G ⧸ N ↦
      ∃ U : Set (G ⧸ N), IsClopen U ∧ a ∈ U ∧ b ∈ Uᶜ) := by
    intro a b ζ
    obtain ⟨x, rfl⟩ := Ž N a
    obtain ⟨y, rfl⟩ := Ž N b
    let g := x⁻¹ * y
    have Y : g ∉ N := by
      intro Y
      apply ζ
      apply inv_mul_eq_one.mp
      exact (ş g).2 Y
    let W : Set G := {u | g * u⁻¹ ∉ N}
    have L : IsOpen W := by
      change IsOpen ((fun u : G ↦ g * u⁻¹) ⁻¹' ((N : Set G)ᶜ))
      exact η.isOpen_compl.preimage (continuous_const.mul continuous_inv)
    have X : (1 : G) ∈ W := by
      simpa only [W, Set.mem_ofPred_eq, inv_one, mul_one] using Y
    obtain ⟨V, ε⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (G := G) L X
    let K := N ⊔ (V : Ú G)
    have H :=
      Subgroup.isOpen_of_openSubgroup K
        (show (V : Ú G) ≤ K from le_sup_right)
    have δ : N ≤ K := le_sup_left
    have R : g ∉ K := by
      intro R
      rcases (Subgroup.mem_sup_of_normal_right
          (s := N) (t := (V : Ú G))).1 R with
        ⟨n, hnN, v, hvV, hnv⟩
      have β : v ∈ W := ε hvV
      have γ : g * v⁻¹ = n := by
        calc
          g * v⁻¹ = (n * v) * v⁻¹ := by rw [hnv]
          _ = n := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      apply β
      simpa only [γ] using hnN
    let j : Ú (G ⧸ N) := K.map q
    have B : IsOpen (j : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe (K : Set G) H
    have A : q g ∉ j := by
      intro A
      have D : g ∈ j.comap q := A
      have Z : q.ker ≤ K := by
        simpa only [q, QuotientGroup.ker_mk'] using δ
      have J : j.comap q = K := by
        simpa only [j] using Subgroup.comap_map_eq_self Z
      rw [J] at D
      exact R D
    let U : Set (G ⧸ N) := {z | (q x)⁻¹ * z ∈ j}
    have E : IsClopen U := by
      have F : Continuous (fun z : G ⧸ N ↦ (q x)⁻¹ * z) :=
        (continuous_const :
          Continuous (fun _ : G ⧸ N ↦ (q x)⁻¹)).mul continuous_id
      exact
        ⟨(Subgroup.isClosed_of_isOpen j B).preimage F,
          B.preimage F⟩
    refine ⟨U, E, ?_, ?_⟩
    · change (q x)⁻¹ * q x ∈ j
      rw [inv_mul_cancel]
      exact j.one_mem
    · change (q x)⁻¹ * q y ∉ j
      change q (x⁻¹ * y) ∉ j at A
      simpa using A
  let :=
    totallySeparatedSpace_iff_exists_isClopen.2 α
  infer_instance
end QuotientGroup
namespace Ð
open î
section
variable {G : Type u} [ē G] [Í G]
def ⅆ
    {A : Type*} [ē A] [Í A]
    (N : Ú A) [N.Normal] : A →ₜ* A ⧸ N where
  toMonoidHom := ñ N
  continuous_toFun := continuous_quotient_mk'
def ⅇ
    {A : Type*} {B : Type*} [ē A] [Í A]
    [ē B] [Í B]
    (N : Ú A) [N.Normal] (f : A →ₜ* B)
    (q : N ≤ f.1.ker) : A ⧸ N →ₜ* B := by
  let φ : A ⧸ N →* B := QuotientGroup.lift N f.1 q
  have j : Continuous (fun x : A ↦ φ (ñ N x)) := by
    simpa [φ, QuotientGroup.lift_mk'] using f.continuous_toFun
  exact
    { toMonoidHom := φ
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (G := A) (N := N)).continuous_iff.2 j }
def ῧv
    {A : Type*} [ē A] [Í A]
    (H : Ú A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val
lemma ῥp
    {A : Type*} [ē A] [Í A] [Æ A]
    [ð A] [Ğ A] [ā A]
    {x : A} (B : x ≠ 1) :
    ∃ U : OpenNormalSubgroup A, x ∉ (U : Ú A) := by
  let W : Set A := ({x} : Set A)ᶜ
  have j : IsOpen W := isClosed_singleton.isOpen_compl
  have k : (1 : A) ∈ W := by
    simpa [W] using B.symm
  obtain ⟨U, w⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := A) j k
  refine ⟨U, ?_⟩
  intro z
  have q := w z
  change x ∉ ({x} : Set A) at q
  exact q (by simp)
def Ὼ (n : ℕ) : Ŋ →ₜ* Ŋ where
  toFun z := Ý (Ĳ n z.toAdd)
  map_one' := by
    apply ĵ
    simp [Ĳ]
  map_mul' x y := ĵ (nsmul_add x.toAdd y.toAdd n)
  continuous_toFun := map_continuous (Ĳ n)
@[simp]
lemma Ύv (n : ℕ) :
    Ὼ n
        (Ý (1 : ú)) =
      (Ý (1 : ú)) ^ n := by
  apply ĵ
  rfl
def ⅈ (n : ℕ) (hn : 0 < n) :
    Ŋ →ₜ* Ļ (ϟ n) where
  toFun z := Ý (Ć n hn z.toAdd)
  map_one' := ĵ (map_zero (Ć n hn))
  map_mul' x y := ĵ (map_add (Ć n hn) x.toAdd y.toAdd)
  continuous_toFun := map_continuous (Ć n hn)
lemma ᾡ
    {A : Type*} [Ź A] [Í A]
    [Æ A] [ð A] [Ğ A]
    [ā A]
    (f : A →ₜ* Ŋ) (x : A)
    (ζ : Ę ({x} : Set A))
    (Ä : f x = Ý (1 : ú)) :
    Function.Injective f := by
  intro a b μ
  suffices h : a⁻¹ * b = 1 by
    exact inv_mul_eq_one.mp h
  let y := a⁻¹ * b
  have Á : f y = 1 := by
    dsimp [y]
    rw [map_mul, map_inv, μ, inv_mul_cancel]
  by_contra hy
  obtain ⟨U, ω⟩ := ῥp hy
  let :=
    Subgroup.quotient_finite_of_isOpen (U : Ú A)
      U.toOpenSubgroup.isOpen'
  let :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen'
  let m := ģ (A ⧸ (U : Ú A))
  have ν : 0 < m := by
    dsimp [m]
    exact Nat.card_pos
  let : NeZero m := ⟨ν.ne'⟩
  let q :=
    ⅆ (U : Ú A)
  have ς :
      q x = ñ (U : Ú A) x := rfl
  have ψ : Ę ({q x} : Set
      (A ⧸ (U : Ú A))) := by
    have h := ὒ (U : Ú A) ζ
    simpa only [Set.image_singleton, ς] using h
  have κ : (q x) ^ m = 1 := pow_card_eq_one'
  let H : Â A :=
    ć ({x ^ m} : Set A)
  have E : H.1 ≤ (U : Ú A) := by
    apply ῆ
    · rw [ῶ]
      intro z D
      rw [Set.mem_singleton_iff] at D
      subst z
      apply (ş (x ^ m)).mp
      change q (x ^ m) = 1
      rw [map_pow]
      simpa only [ς] using κ
    · exact Subgroup.isClosed_of_isOpen (U : Ú A) U.isOpen'
  let := H.isClosed'
  let B := A ⧸ H.1
  let Y := ⅆ H.1
  have ο :
      Y x = ñ H.1 x := rfl
  have γ : Ę ({Y x} : Set B) := by
    have h := ὒ H.1 ζ
    simpa only [Set.image_singleton, ο] using h
  have β : (Y x) ^ m = 1 := by
    rw [← map_pow]
    apply (ş (N := H.1) (x ^ m)).2
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simp))
  have K : IsOfFinOrder (Y x) := by
    rw [← orderOf_pos_iff]
    have ρ : orderOf (Y x) ∣ m :=
      orderOf_dvd_of_pow_eq_one β
    exact Nat.pos_of_dvd_of_pos ρ ν
  have R :=
    (finite_zpowers.mpr K).isClosed
  have J :
      (Subgroup.zpowers (Y x)).topologicalClosure =
        Subgroup.zpowers (Y x) := by
    apply SetLike.ext'
    rw [Subgroup.topologicalClosure_coe, R.closure_eq]
  have P : Subgroup.zpowers (Y x) = ⊤ := by
    rw [Ę, Λ, ← ῳ,
      J] at γ
    exact γ
  let :=
    (finite_zpowers.mpr K).to_subtype
  let : Ë B :=
    Finite.of_injective
      (fun b : B ↦
        (⟨b, by rw [P]; trivial⟩ : Subgroup.zpowers (Y x)))
      (by
        intro a b μ
        exact ď Ÿ μ)
  have θ : ģ B = orderOf (Y x) :=
    (orderOf_eq_card_of_zpowers_eq_top P).symm
  have δ : ģ B ≤ m := by
    rw [θ]
    exact orderOf_le_of_pow_eq_one ν β
  let r :=
    (ⅈ m ν).comp f
  have ξ : r x = Ý (1 : ϟ m) := by
    apply ĵ
    change Ć m ν (f x).toAdd = 1
    rw [Ä]
    simp
  have ι : H.1 ≤ r.toMonoidHom.ker := by
    apply ῆ
    · rw [ῶ]
      intro z D
      rw [Set.mem_singleton_iff] at D
      subst z
      change r (x ^ m) = 1
      rw [map_pow, ξ]
      apply ĵ
      simp
    · change IsClosed {z : A | r z = 1}
      let : Ğ (Ļ (ϟ m)) := by
        infer_instance
      exact isClosed_eq r.continuous_toFun continuous_const
  let α : B →ₜ* Ļ (ϟ m) :=
    ⅇ H.1 r ι
  have V : Function.Surjective α := by
    intro z
    obtain ⟨k, Ê⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨(Y x) ^ k, ?_⟩
    apply ĵ
    rw [map_zpow]
    change ((r x) ^ k).toAdd = z.toAdd
    rw [ξ]
    simpa using Ê
  have W : ģ (Ļ (ϟ m)) = m := by
    exact (ῲ ό).trans (Nat.card_zmod m)
  have X : m ≤ ģ B := by
    rw [← W]
    exact Nat.card_le_card_of_surjective α V
  have η : ģ B =
      ģ (Ļ (ϟ m)) := by
    rw [W]
    exact le_antisymm δ X
  have ε : Function.Injective α :=
    (Ύ α).mpr
      ⟨V, η⟩ |>.1
  have χ : r y = 1 := by
    change ⅈ m ν (f y) = 1
    rw [Á, map_one]
  have υ : Y y = 1 := by
    apply ε
    change r y = r 1
    rw [χ, map_one]
  change (ñ H.1) y = 1 at υ
  have φ : y ∈ H.1 :=
    (ş (N := H.1) y).mp υ
  exact ω (E φ)
namespace Ã
def ò (D : Ã G) (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) : ℕ :=
  Exists.choose σ.2
lemma ń (D : Ã G) (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) :
    0 < D.ò K L b σ :=
  (Exists.choose_spec σ.2).1
lemma ı (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) :
    D.ą K L b σ.1 =
      (Ý (1 : ú)) ^
          D.ò K L b σ :=
  (Exists.choose_spec σ.2).2
def ğ (D : Ã G)
    (K : Ó D) (L : Â G)
    (g : L ≤ K.Á)
    [ῥ K.Á L] :
    (K.Á.1 ⧸ D.Ô K.Á L g) →ₜ* Ŋ :=
  { toMonoidHom := D.ą K L g
    continuous_toFun :=
      (ⅇ (D.Ô K.Á L g)
        (D.ô K)
        (by
          intro x j
          rw [D.Ἒ K]
          exact j.2)).continuous_toFun }
@[simp]
lemma ἴ (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (x : K.Á.1 ⧸ D.Ô K.Á L b) :
    D.ğ K L b x =
      D.ą K L b x :=
  rfl
lemma š (D : Ã G)
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L] :
    Δ
      (D.ğ K L d) := by
  intro z
  obtain ⟨k, q⟩ := D.Ŝ K z
  refine ⟨Α k, ?_⟩
  simpa using q
def ϭ (D : Ã G)
    (K : Ó D) (L : Â G)
    (g : L ≤ K.Á)
    [ῥ K.Á L] :
    (D.ğ K L g).1.ker →*
      (ῤ K.Á L) :=
  (D.Ŕ K.Á L g).comp
    (D.ğ K L g).1.ker.subtype
lemma ᾶ (D : Ã G)
    (K : Ó D) (L : Â G)
    (z : L ≤ K.Á)
    [ῥ K.Á L] :
    Ε
      (D.ϭ K L z) := by
  intro a b M
  let c := (a.1 : K.Á.1 ⧸ D.Ô K.Á L z)⁻¹ * b.1
  have f : D.Ŕ K.Á L z c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.ϭ K L z a)⁻¹ *
        D.ϭ K L z b = 1
    rw [M, inv_mul_cancel]
  have A :
      D.ğ K L z c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.ğ K L z a.1)⁻¹ *
        D.ğ K L z b.1 = 1
    have Q : D.ğ K L z a.1 = 1 := a.2
    have S : D.ğ K L z b.1 = 1 := b.2
    rw [Q, S, inv_one, one_mul]
  obtain ⟨k, C⟩ := Ž
    (D.Ô K.Á L z) c
  have P : k ∈ ΰ K.Á L := by
    apply (ş k).mp
    rw [← C] at f
    simpa using f
  have J : k ∈ D.Ė K.Á := by
    rw [← D.Ἒ K]
    rw [← C] at A
    simpa using A
  have H : k ∈ D.Ô K.Á L z :=
    ⟨P, J⟩
  have B : c = 1 := by
    rw [← C]
    exact (ş k).mpr H
  exact è (inv_mul_eq_one.mp B)
lemma ἳ (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á) :
    IsClosed (D.Ô K.Á L j : Set K.Á.1) := by
  have k : IsClosed (ΰ K.Á L : Set K.Á.1) := by
    change IsClosed ((fun x : K.Á.1 ↦ (x : G)) ⁻¹' (L : Set G))
    exact L.isClosed'.preimage continuous_subtype_val
  have w : IsClosed (D.Ė K.Á : Set K.Á.1) := by
    let : Ğ Ŋ := by
      change Ğ ú
      infer_instance
    change IsClosed {x : K.Á.1 | D.Þ x.1 = 1}
    exact isClosed_eq
      (D.ἲ K.Á).continuous_toFun continuous_const
  exact k.inter w
def Ĝ (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) :
    Â
      (K.Á.1 ⧸ D.Ô K.Á L b) :=
  ć
    (Η (fun _ : Unit ↦ σ.1))
def ų (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) :
    D.Ĝ K L b σ :=
  ϕ (fun _ : Unit ↦ σ.1) ()
instance Ῡt
    (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    Æ (D.Ĝ K L d σ) := by
  change Æ
    ↑((D.Ĝ K L d σ).1)
  infer_instance
abbrev ῧr
    (D : Ã G) [Æ G] [Ğ G]
    (K : Ó D) (L : Â G)
    (hLK : L ≤ K.Á)
    [hLnormal : ῥ K.Á L]
    (σ : D.á K L hLK) :
    Ź (D.Ĝ K L hLK σ) := by
  let :=
    D.ἳ K L hLK
  let Q := K.Á.1 ⧸ D.Ô K.Á L hLK
  let s : Ú Q :=
    Λ (Η (fun _ : Unit ↦ σ.1))
  let c : Ź ↑s.topologicalClosure :=
    Subgroup.commGroupTopologicalClosure s (by
      intro a b
      have hrange : Η (fun _ : Unit ↦ σ.1) = ({σ.1} : Set Q) := by
        ext y
        simp
      have ha : (a : Q) ∈ Β σ.1 := by
        simpa [s, hrange, ῳ] using a.2
      have hb : (b : Q) ∈ Β σ.1 := by
        simpa [s, hrange, ῳ] using b.2
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hb
      apply è
      change (a : Q) * (b : Q) = (b : Q) * (a : Q)
      rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add])
  letI : IsMulCommutative (D.Ĝ K L hLK σ) :=
    isMulCommutative_iff.mpr c.mul_comm
  exact open scoped IsMulCommutative in ἃ
lemma ἷ
    (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    Ę
      ({D.ų K L d σ} : Set
        (D.Ĝ K L d σ)) := by
  let φ : Unit →
      (K.Á.1 ⧸ D.Ô K.Á L d) :=
    fun _ ↦ σ.1
  have k := ύ φ
  have j : Η (ϕ φ) =
      ({ϕ φ ()} : Set
        (ć (Η φ))) := by
    ext x
    simp
    constructor
    · rintro ⟨u, rfl⟩
      cases u
      rfl
    · intro q
      exact ⟨(), q.symm⟩
  rw [j] at k
  exact k
def ķ (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L b) :
    D.Ĝ K L b σ →ₜ* Ŋ :=
  (D.ğ K L b).comp
    (ῧv
      (D.Ĝ K L b σ).1)
@[simp]
lemma ᾂ (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    D.ķ K L d σ
        (D.ų K L d σ) =
      (Ý (1 : ú)) ^
          D.ò K L d σ := by
  change D.ą K L d
      (D.ų K L d σ).1 =
    (Ý (1 : ú)) ^
      D.ò K L d σ
  have j :
      (D.ų K L d σ).1 = σ.1 := rfl
  rw [j]
  exact D.ı K L d σ
lemma ὑ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (k : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L k) :
    (D.ķ K L k σ).1.range =
      AddSubgroup.toSubgroup
        ((Ĳ (D.ò K L k σ)).1.range) := by
  let : ð K.Á.1 := by
    change ð K.Á
    infer_instance
  let Γ := D.Ĝ K L k σ
  let x := D.ų K L k σ
  let f :=
    D.ķ K L k σ
  let n := D.ò K L k σ
  let R :=
    AddSubgroup.toSubgroup ((Ĳ n).1.range)
  have P : Ę ({x} : Set Γ) := by
    simpa [Γ, x] using
      D.ἷ K L k σ
  have T : f x =
      (Ý (1 : ú)) ^ n := D.ᾂ K L k σ
  have B : IsClosed (R : Set Ŋ) := ℹ n
  have q :
      (ć ({f x} : Set Ŋ) : Ú Ŋ) ≤ R := by
    apply ῆ
    · rw [ῶ]
      intro y V
      rw [Set.mem_singleton_iff] at V
      subst y
      rw [T]
      exact ⟨(1 : ú), rfl⟩
    · exact B
  apply le_antisymm
  · rintro y ⟨a, rfl⟩
    have X : a ∈
        (ć ({x} : Set Γ) : Ú Γ) := by
      rw [show (ć ({x} : Set Γ) : Ú Γ) = ⊤ by
        simpa [Ę, ć] using P]
      trivial
    exact q
      (ϩ f x X)
  · intro y V
    change y.toAdd ∈ (Ĳ n).1.range at V
    obtain ⟨z, Z⟩ := V
    have O : z ∈
        (ć
          ({Ý (1 : ú)} : Set Ŋ) :
          Ú Ŋ) := by
      rw [show (ć
          ({Ý (1 : ú)} : Set Ŋ) :
          Ú Ŋ) = ⊤ by
        simpa [Ę, ć] using
          ῦl]
      trivial
    have U := ϩ
      (Ὼ n)
      (Ý (1 : ú)) O
    have j :
        (ć
          ({(Ý (1 : ú)) ^ n} : Set Ŋ) :
          Ú Ŋ) ≤ f.1.range := by
      apply ῆ
      · rw [ῶ]
        intro w Y
        rw [Set.mem_singleton_iff] at Y
        subst w
        exact ⟨x, T⟩
      · have E : IsCompact (Η f) :=
          isCompact_range f.continuous_toFun
        have J : Η f = (f.1.range : Set Ŋ) := by
          ext w
          constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, rfl⟩
        let : Ğ Ŋ := by
          change Ğ ú
          infer_instance
        exact (J ▸ E).isClosed
    have Q : Ὼ n z ∈ f.1.range := by
      apply j
      simpa using U
    have W : Ὼ n z = y := ĵ Z
    exact W ▸ Q
def ņ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j)
    (a : D.Ĝ K L j σ) :
    (Ĳ (D.ò K L j σ)).1.range := by
  refine ⟨(D.ķ K L j σ a).toAdd, ?_⟩
  have k : D.ķ K L j σ a ∈
      (D.ķ K L j σ).1.range :=
    ⟨a, rfl⟩
  rw [D.ὑ K L j σ] at k
  exact k
def ŷ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (g : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L g) :
    D.Ĝ K L g σ →ₜ* Ŋ where
  toFun a := Ý
    (Ϣ (D.ò K L g σ)
      (D.ń K L g σ)
      (D.ņ K L g σ a))
  map_one' := by
    apply ĵ
    rw [show D.ņ K L g σ 1 = 0 by
      apply è
      exact ď ό
        (map_one (D.ķ K L g σ))]
    exact map_zero (Ϣ
      (D.ò K L g σ)
      (D.ń K L g σ))
  map_mul' a b := by
    apply ĵ
    rw [show D.ņ K L g σ (a * b) =
        D.ņ K L g σ a +
          D.ņ K L g σ b by
      apply è
      exact ď ό
        (map_mul (D.ķ K L g σ) a b)]
    exact map_add (Ϣ
      (D.ò K L g σ)
      (D.ń K L g σ)) _ _
  continuous_toFun := by
    apply (map_continuous (Ϣ
      (D.ò K L g σ)
      (D.ń K L g σ))).comp
    exact Continuous.subtype_mk
      (D.ķ K L g σ).continuous_toFun
      (fun a ↦
        (D.ņ K L g σ a).2)
lemma ἁ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (f : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L f)
    (a : D.Ĝ K L f σ) :
    D.ò K L f σ •
        (D.ŷ K L f σ a).toAdd =
      (D.ķ K L f σ a).toAdd := Ῑ
    (D.ò K L f σ)
    (D.ń K L f σ)
    (D.ņ K L f σ a)
@[simp]
lemma ῤq (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j) :
    D.ŷ K L j σ
        (D.ų K L j σ) =
      Ý (1 : ú) := by
  apply ĵ
  apply ō
    (D.ń K L j σ)
  change D.ò K L j σ •
      (D.ŷ K L j σ
        (D.ų K L j σ)).toAdd =
    D.ò K L j σ •
      (Ý (1 : ú)).toAdd
  rw [D.ἁ]
  change (D.ķ K L j σ
      (D.ų K L j σ)).toAdd =
    D.ò K L j σ • (1 : ú)
  rw [D.ᾂ]
  rfl
lemma ῐ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    ā (D.Ĝ K L d σ) := by
  let : ð K.Á.1 := by
    change ð K.Á
    infer_instance
  let :=
    QuotientGroup.ῤp
      (D.Ô K.Á L d)
      (D.ἳ K L d)
  infer_instance
lemma ῦb (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (B : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (σ : D.á K L B) :
    Ë
      ((K.Á.1 ⧸ D.Ô K.Á L B) ⧸
        (D.Ĝ K L B σ).1) := by
  let Q := K.Á.1 ⧸ D.Ô K.Á L B
  let Γ : Ú Q :=
    (D.Ĝ K L B σ).1
  let C :=
    D.ğ K L B
  have O : Γ.map C.1 =
      (D.ķ K L B σ).1.range := by
    ext z
    constructor
    · rintro ⟨q, X, rfl⟩
      exact ⟨⟨q, X⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have E : (Subgroup.map C.1 (⊤ : Ú Q)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, rfl⟩ :=
      D.š K L B z
    exact ⟨q, trivial, rfl⟩
  have P : (Γ.map C.1).relIndex
      ((⊤ : Ú Q).map C.1) ≠ 0 := by
    rw [O, E, ᾴ,
      D.ὑ K L B σ,
      AddSubgroup.index_toSubgroup,
      ᾰ _
        (D.ń K L B σ)]
    exact (D.ń K L B σ).ne'
  let j := D.ϭ K L B
  let :=
    Finite.of_injective j
      (D.ᾶ K L B)
  let T := (⊤ : Ú Q) ⊓ C.1.ker
  let R : T → C.1.ker :=
    fun t ↦ ⟨t.1, t.2.2⟩
  let : Ë T := Finite.of_injective R (by
    intro a b W
    exact è (ď (fun x : C.toMonoidHom.ker ↦ x.1) W))
  have J : (Γ ⊓ C.toMonoidHom.ker).relIndex
      ((⊤ : Ú Q) ⊓ C.toMonoidHom.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    exact Ϟ
  have V : Γ.relIndex (⊤ : Ú Q) ≠ 0 := by
    rw [Ἔ
      C.1 le_top]
    exact Nat.mul_ne_zero P J
  apply (Subgroup.index_ne_zero_iff_finite).mp
  simpa [Γ, Q, ᾴ] using V
lemma ᾏ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ó D) (L : Â G)
    (k : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L k) :
    Ε
      (D.ŷ K L k σ) := by
  let Γ := D.Ĝ K L k σ
  let : ð K.Á.1 := by
    change ð K.Á
    infer_instance
  let : IsClosed
      (D.Ô K.Á L k : Set K.Á.1) :=
    D.ἳ K L k
  let : ā Γ :=
    D.ῐ K L k σ
  let : Ź Γ :=
    D.ῧr K L k σ
  apply ᾡ
    (D.ŷ K L k σ)
    (D.ų K L k σ)
  · exact D.ἷ K L k σ
  · exact D.ῤq K L k σ
end Ã
end
end Ð
namespace Ċ
open î
section Pullback
variable {P C : Type*} [ē P] [ē C]
  (H : Ú P) [H.Normal]
variable {ι : Type*} {Cι : ι → Type*} [∀ i, ē (Cι i)]
end Pullback
section ῧw
variable {G : Type*} [ē G] [Í G]
lemma ⅉ
    {G : Type*} [ē G] [Í G]
    (K L : Â G) (_ : L ≤ K) :
    IsClosed (ΰ (G := G) K L : Set K.1) := L.isClosed'.preimage continuous_subtype_val
variable [Æ G]
end ῧw
section
variable {G : Type} [ē G] [Í G]
@[simp]
lemma ä
    {G : Type*} [ē G] [Í G]
    (K L : Â G) (_ : L ≤ K)
    (k : K.1) :
    k ∈ ΰ (G := G) K L ↔ (k : G) ∈ L :=
  Iff.rfl
end
section
variable {G : Type} [ē G] [Í G]
def Å (A : Rep ℤ G) (H : Â G) :
    ϊ A.V := by
  exact
    { carrier := {a | ∀ h : H.1, A.ρ h.1 a = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b j k h
        rw [map_add, j h, k h]
      neg_mem' := by
        intro a j h
        rw [map_neg, j h] }
end
end Ċ
open Ċ î
namespace Ð
section
variable {G : Type} [ē G] [Í G]
def Ñ
    (A : Rep ℤ G) (K L : Â G)
    (j : L ≤ K)
    (a : Å A L)
    (q : ῤ K L) : A.V :=
  Quotient.liftOn' q (fun k : K.1 ↦ A.ρ k.1 a.1) (by
    intro x y B
    have z :=
      QuotientGroup.leftRel_apply.mp B
    let l : L.1 := ⟨(x⁻¹ * y).1, z⟩
    have C : y = x * ⟨l.1, j l.2⟩ := by
      apply è
      simp [l]
    rw [C]
    change A.ρ x.1 a.1 = A.ρ (x.1 * l.1) a.1
    rw [map_mul]
    change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ l.1 a.1)
    rw [a.2 l])
@[simp]
lemma Ħ
    (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K)
    (a : Å A L) (k : K.1) :
    Ñ A K L b a (QuotientGroup.mk k) = A.ρ k.1 a.1 :=
  rfl
def ℙ {G : Type*} [ē G]
    (H : Ú G) (g : G) : (G ⧸ H) ≃ (G ⧸ H) where
  toFun q := g • q
  invFun q := g⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp
@[simp] lemma Ῡe {G : Type*} [ē G]
    (H : Ú G) (g x : G) :
    ℙ H g (Α x) = Α (g * x) :=
  rfl
def ŀ
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L]
    (a : Å A L) : A.V := by
  let := ö (ῤ K L)
  exact ∑ q, Ñ A K L g a q
lemma Ῠo
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    (a b : Å A L)
    (q : ῤ K L) :
    Ñ A K L g (a + b) q =
      Ñ A K L g a q +
        Ñ A K L g b q := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [Ħ]
  exact map_add (A.ρ k.1) a.1 b.1
@[simp]
lemma Ύe
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    (q : ῤ K L) :
    Ñ A K L g 0 q = 0 := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [Ħ]
  exact map_zero (A.ρ k.1)
lemma Ῠf
    (A : Rep ℤ G) (K L : Â G)
    (j : L ≤ K)
    [ῦ K L]
    (a : Å A L) (k : K.1) :
    A.ρ k.1 (ŀ A K L j a) =
      ŀ A K L j a := by
  let := ö (ῤ K L)
  have z : ∀ q : ῤ K L,
      A.ρ k.1 (Ñ A K L j a q) =
        Ñ A K L j a
          (ℙ (ΰ K L) k q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp only [Ħ, Ῡe]
    change A.ρ k.1 (A.ρ x.1 a.1) = A.ρ (k.1 * x.1) a.1
    rw [map_mul]
    rfl
  rw [ŀ]
  simp_rw [map_sum, z]
  exact (ℙ (ΰ K L) k).sum_comp
    (Ñ A K L j a)
def Ì
    (A : Rep ℤ G) (K L : Â G)
    (j : L ≤ K)
    [ῦ K L] :
    Å A L →+ Å A K where
  toFun a := ⟨ŀ A K L j a,
    Ῠf A K L j a⟩
  map_zero' := by
    apply è
    let := ö (ῤ K L)
    simp [ŀ]
  map_add' a b := by
    apply è
    let := ö (ῤ K L)
    simp only [AddSubgroup.coe_add, ŀ]
    rw [← Finset.sum_add_distrib]
    apply Τ rfl
    intro q _
    exact Ῠo A K L j a b q
@[simp]
lemma Ϛ
    (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K)
    [ῦ K L]
    (a : Å A L) :
    ((Ì A K L b a : Å A K) : A.V) =
      ŀ A K L b a :=
  rfl
end
section
variable {G : Type} [ē G] [Í G]
def ἧ (A : Rep ℤ G) (K : Â G)
    [ῦ (å G) K] :
    Å A K →+
      Å A (å G) :=
  Ì A (å G) K (ø K)
def Ῡr (Z : ϊ ú) (n : ℕ) : Z →+ Z where
  toFun z := ⟨n • z.1, Z.nsmul_mem z.2 n⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
def Ἱ (Z : ϊ ú) (n : ℕ) : ϊ Z :=
  (Ῡr Z n).range
def Ώ (Z : ϊ ú) (n : ℕ) : ϊ ú :=
  Z.map
    { toFun := fun z : ú ↦ n • z
      map_zero' := nsmul_zero n
      map_add' := fun x y ↦ nsmul_add x y n }
def Ῡm (Z : ϊ ú) (n : ℕ) (hn : 0 < n) :
    Z →+ ϟ n :=
  (Ć n hn).1.comp Z.subtype
def ἶ (Z : ϊ ú)
    (n : ℕ) (hn : 0 < n) : (Z ⧸ Ἱ Z n) →+ ϟ n :=
  QuotientAddGroup.lift (Ἱ Z n) (Ῡm Z n hn) (by
    rintro _ ⟨z, rfl⟩
    change Ć n hn (n • (z : ú)) = 0
    rw [map_nsmul]
    simp [nsmul_eq_mul])
structure Ò (D : Ã G) (A : Rep ℤ G) where
  toAddMonoidHom : Å A (å G) →+ ú
  ⅎ : ∀ m : ℤ,
    (ť ú) m ∈
      toAddMonoidHom.range
  Ὧ : ∀ (n : ℕ) (hn : 0 < n),
    Ϝ
      (ἶ toAddMonoidHom.range n hn)
  Ὺt : ∀ K : Ü G,
    (toAddMonoidHom.comp (ἧ A K.Á)).range =
      Ώ toAddMonoidHom.range (K.È D : ℕ)
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
def ù (v : Ò D A) : ϊ ú :=
  v.1.range
def Ῡc (v : Ò D A)
    (n : ℕ) (hn : 0 < n) :
    (v.ù ⧸ Ἱ v.ù n) →+ ϟ n :=
  ἶ v.ù n hn
def ἤ (v : Ò D A)
    (n : ℕ) (hn : 0 < n) :
    (v.ù ⧸ Ἱ v.ù n) ≃+ ϟ n :=
  AddEquiv.ofBijective (v.Ῡc n hn)
    (v.Ὧ n hn)
def Ἃ (v : Ò D A) (n : ℕ) (hn : 0 < n) :
    v.ù →+ ϟ n :=
  (v.ἤ n hn).toAddMonoidHom.comp
    (ᾃ (Ἱ v.ù n))
lemma ῥs (v : Ò D A)
    (n : ℕ) (hn : 0 < n) :
    Δ (v.Ἃ n hn) := by
  intro z
  obtain ⟨q, rfl⟩ := (v.ἤ n hn).surjective z
  refine Quotient.inductionOn' q ?_
  intro a
  exact ⟨a, rfl⟩
def Ū (v : Ò D A) (K : Ü G) :
    Å A K.Á →+ ú :=
  v.1.comp (ἧ A K.Á)
lemma Ὶ (v : Ò D A) (K : Ü G) :
    (v.Ū K).range =
      Ώ v.ù (K.È D : ℕ) :=
  v.Ὺt K
def Ż (v : Ò D A)
    (K : Ü G) :
    Å A K.Á →+
      (Ĳ (K.È D : ℕ)).1.range where
  toFun a := ⟨v.Ū K a, by
    have j : v.Ū K a ∈ (v.Ū K).range := ⟨a, rfl⟩
    rw [v.Ὶ K] at j
    obtain ⟨z, _hz, k⟩ := j
    exact ⟨z, k⟩⟩
  map_zero' := by ext; simp [Ū]
  map_add' x y := by
    apply è
    exact map_add (v.Ū K) x y
def Ὲ (v : Ò D A) (K : Ü G) :
    Å A K.Á →+ ú :=
  (Ϣ (K.È D : ℕ)
    (K.È D).2).1.comp
      (v.Ż K)
lemma ϛ (v : Ò D A)
    (K : Ü G)
    (a : Å A K.Á) :
    (K.È D : ℕ) • v.Ὲ K a = v.Ū K a := Ῑ (K.È D : ℕ)
    (K.È D).2
    (v.Ż K a)
lemma Ῠc (v : Ò D A)
    (K : Ü G)
    (a : Å A K.Á) :
    v.Ὲ K a ∈ v.ù := by
  have k : v.Ū K a ∈ (v.Ū K).range := ⟨a, rfl⟩
  rw [v.Ὶ K] at k
  obtain ⟨z, j, q⟩ := k
  have d : v.Ż K a =
      ⟨Ĳ (K.È D : ℕ) z, ⟨z, rfl⟩⟩ := by
    apply è
    exact q.symm
  change Ϣ (K.È D : ℕ)
      (K.È D).2
        (v.Ż K a) ∈ v.ù
  rw [d]
  exact (ℼ (K.È D : ℕ)
    (K.È D).2 z).symm ▸ j
def é (v : Ò D A) (K : Ü G) :
    Å A K.Á →+ v.ù :=
  (v.Ὲ K).codRestrict v.ù (fun a ↦ v.Ῠc K a)
lemma Ŵ (v : Ò D A)
    (K : Ü G) :
    Δ (v.é K) := by
  intro z
  have d : (K.È D : ℕ) • z.1 ∈
      Ώ v.ù (K.È D : ℕ) :=
    ⟨z.1, z.2, rfl⟩
  rw [← v.Ὶ K] at d
  obtain ⟨a, q⟩ := d
  refine ⟨a, ?_⟩
  apply è
  change Ϣ (K.È D : ℕ)
      (K.È D).2
        (v.Ż K a) = z.1
  have k : v.Ż K a =
      ⟨Ĳ (K.È D : ℕ) z.1, ⟨z.1, rfl⟩⟩ := by
    apply è
    exact q
  rw [k]
  exact ℼ (K.È D : ℕ)
    (K.È D).2 z.1
end Ò
end
section
variable {G : Type} [ē G] [Í G]
def ř
    (A : Rep ℤ G) (K L : Â G)
    (z : L ≤ K)
    (q : ῥ K L)
    (k : K.1) (a : Å A L) :
    Å A L := by
  refine ⟨A.ρ k.1 a.1, ?_⟩
  intro l
  let B := ĥ z l
  have C : k⁻¹ * B * k ∈ ΰ K L :=
    by simpa using q.conj_mem B l.2 k⁻¹
  let l' : L.1 := ⟨(k⁻¹ * B * k).1, C⟩
  have x : (l' : G) = (k⁻¹ * B * k : K.1) :=
    rfl
  calc
    A.ρ l.1 (A.ρ k.1 a.1) = A.ρ (l.1 * k.1) a.1 := by rw [map_mul]; rfl
    _ = A.ρ (k.1 * l'.1) a.1 := by rw [x]; simp [B, mul_assoc]
    _ = A.ρ k.1 (A.ρ l'.1 a.1) := by rw [map_mul]; rfl
    _ = A.ρ k.1 a.1 := by rw [a.2 l']
@[simp]
lemma ῧt
    (A : Rep ℤ G) (K L : Â G)
    (c : L ≤ K)
    (b : ῥ K L)
    (k : K.1) (a : Å A L) :
    ((ř A K L c b k a : Å A L) : A.V) =
      A.ρ k.1 a.1 :=
  rfl
lemma ῥb
    (A : Rep ℤ G) (K L : Â G)
    (j : L ≤ K)
    (z : ῥ K L)
    [ῦ K L]
    (k : K.1) (a : Å A L) :
    Ì A K L j (ř A K L j z k a) =
      Ì A K L j a := by
  apply è
  let := ö (ῤ K L)
  let e : (ῤ K L) ≃
      (ῤ K L) :=
    Equiv.mulRight (Α k)
  have B : ∀ q : ῤ K L,
      Ñ A K L j (ř A K L j z k a) q =
        Ñ A K L j a (e q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp only [Ħ, ῧt]
    have C : e (Α x) = Α (x * k) := rfl
    rw [C, Ħ]
    change A.ρ x.1 (A.ρ k.1 a.1) = A.ρ (x.1 * k.1) a.1
    rw [map_mul]
    rfl
  simp only [Ϛ, ŀ]
  simp_rw [B]
  exact e.sum_comp (Ñ A K L j a)
lemma ŭ
    {G : Type*} [ē G] [Í G]
    (K L M : Â G)
    (d : M.1 ≤ L.1)
    (c : L ≤ K)
    [ῦ K L]
    [ῦ L M] :
    ῦ K M :=
  Ν
    ((ῤ K L) ×
      (ῤ L M))
    (Subgroup.ἒ d c).symm
namespace Ã.Ϙ
variable (T : Ã.Ϙ G)
def Ό : Ã.ß G where
  toÙ := T.toΎc.Ό
  ă := ŭ
    T.Ê T.Ὤ T.top T.ŧ T.Ş
instance Ύo :
    ῦ T.Ê T.top :=
  T.Ό.ă
end Ã.Ϙ
lemma ῤb
    (A : Rep ℤ G) (K L M : Â G)
    (z : M.1 ≤ L.1)
    (j : L ≤ K)
    (a : Å A M)
    (q : ῤ K L)
    (r : ῤ L M) :
    Ñ A K M (z.trans j) a
        ((Subgroup.ἒ z j).symm (q, r)) =
      A.ρ (ύ q).1 (Ñ A L M z a r) := by
  refine Quotient.inductionOn' r ?_
  intro x
  have B : (Subgroup.ἒ z j).symm
      (q, Α x) =
      Α (ύ q * ĥ j x) := rfl
  rw [B, Ħ, Ħ]
  change A.ρ ((ύ q).1 * x.1) a.1 =
    A.ρ (ύ q).1 (A.ρ x.1 a.1)
  rw [map_mul]
  rfl
lemma ῧa
    (A : Rep ℤ G) (K L M : Â G)
    (j : M.1 ≤ L.1)
    (B : L ≤ K)
    [ῦ K L]
    [ῦ L M]
    (a : Å A M) :
    letI : ῦ K M :=
      ŭ K L M j B
    Ì A K L B (Ì A L M j a) =
      Ì A K M (j.trans B) a := by
  apply è
  let := ö (ῤ K L)
  let := ö (ῤ L M)
  let D :=
    Fintype.ofEquiv
      ((ῤ K L) ×
        (ῤ L M))
      (Subgroup.ἒ j B).symm
  have C : ö
      (ῤ K M) = D :=
    Subsingleton.elim _ _
  have H : ∀ q : ῤ K L,
      Ñ A K L B (Ì A L M j a) q =
        A.ρ (ύ q).1 (ŀ A L M j a) := by
    intro q
    calc
      Ñ A K L B (Ì A L M j a) q =
          Ñ A K L B (Ì A L M j a)
            (Α (ύ q)) := ď
                (Ñ A K L B (Ì A L M j a))
                (ά q).symm
      _ = A.ρ (ύ q).1
          ((Ì A L M j a : Å A L) : A.V) :=
        Ħ A K L B (Ì A L M j a)
          (ύ q)
      _ = A.ρ (ύ q).1 (ŀ A L M j a) := by
        rw [Ϛ]
  simp only [Ϛ, ŀ]
  rw [C, Τ rfl (fun q _ ↦ H q)]
  simp only [ŀ]
  simp_rw [map_sum]
  rw [← Fintype.sum_prod_type (f := fun p :
    (ῤ K L) ×
      (ῤ L M) ↦
        A.ρ (ύ p.1).1
          (Ñ A L M j a p.2))]
  calc
    ∑ p : (ῤ K L) ×
        (ῤ L M),
        A.ρ (ύ p.1).1 (Ñ A L M j a p.2) =
      ∑ p, Ñ A K M (j.trans B) a
        ((Subgroup.ἒ j B).symm p) := by
          apply Fintype.sum_congr
          intro p
          exact (ῤb A K L M j B a p.1 p.2).symm
    _ = ∑ q, Ñ A K M (j.trans B) a q :=
      (Subgroup.ἒ j B).symm.sum_comp
        (Ñ A K M (j.trans B) a)
namespace Ã.Ϙ
variable (T : Ã.Ϙ G)
lemma Ἐ (A : Rep ℤ G)
    (a : Å A T.top) :
    Ì A T.Ê T.Ὤ T.Ş
        (Ì A T.Ὤ T.top T.ŧ a) =
      Ì A T.Ê T.top
        (T.ŧ.trans T.Ş) a := ῧa A T.Ê T.Ὤ T.top
    T.ŧ T.Ş a
end Ã.Ϙ
end
section
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
namespace Ò
lemma ŏ (v : Ò D A)
    (E : æ G)
    (a : Å A E.Á.Á) :
    let f := E.Ἢ D
    (f.È : ℕ) •
        ((v.é E.Á a : v.ù) : ú) =
      ((v.é E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä a) : v.ù) : ú) := by
  let f := E.Ἢ D
  apply ō (E.Ê.È D).2
  change (f.Ê.È : ℕ) •
      ((f.È : ℕ) • v.Ὲ E.Á a) =
    (f.Ê.È : ℕ) •
      v.Ὲ E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä a)
  rw [smul_smul, Nat.mul_comm (f.Ê.È : ℕ),
    f.ϋ D]
  change (E.Á.È D : ℕ) • v.Ὲ E.Á a =
    (E.Ê.È D : ℕ) •
      v.Ὲ E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä a)
  rw [v.ϛ E.Á,
    v.ϛ E.Ê]
  change v.1 (ἧ A E.Á.Á a) =
    v.1
      (ἧ A E.Ê.Á
        (Ì A E.Ê.Á E.Á.Á E.Ä a))
  let T : Ã.Ϙ G := {
    top := E.Á.Á
    Ὤ := E.Ê.Á
    Ê := å G
    ŧ := E.Ä
    Ş := ø E.Ê.Á
    ἅ := E.ă
    ϰ := E.Ê.ě }
  exact ď v.1
    (by simpa [T, ἧ] using (T.Ἐ A a).symm)
end Ò
end
section
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
def Ï (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K) :
    Å A K →+ Å A L where
  toFun a := ⟨a.1, fun l ↦ a.2 ⟨l.1, b l.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp]
lemma ῥc (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K)
    (a : Å A K) :
    ((Ï A K L b a : Å A L) : A.V) = a.1 :=
  rfl
lemma ϯ
    (A : Rep ℤ G) (E : Ã.ß G)
    (a : Å A E.Ê) :
    Ì A E.Ê E.Á E.Ä
        (Ï A E.Ê E.Á E.Ä a) =
      (E.Þ : ℕ) • a := by
  apply è
  let := ö
    (ῤ E.Ê E.Á)
  have j : ∀ q : ῤ E.Ê E.Á,
      Ñ A E.Ê E.Á E.Ä
        (Ï A E.Ê E.Á E.Ä a) q = a.1 := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro k
    rw [Ħ, ῥc]
    exact a.2 k
  simp only [Ϛ, ŀ]
  simp_rw [j]
  rw [Finset.sum_const, Finset.card_univ]
  change Fintype.card
      (ῤ E.Ê E.Á) • a.1 =
    (E.Þ : ℕ) • a.1
  rw [← E.Ţ,
    Subgroup.index, Nat.card_eq_fintype_card]
@[simp]
lemma Ὺd
    (A : Rep ℤ G) (K : Â G)
    [ῦ K K]
    (a : Å A K) :
    Ì A K K le_rfl a = a := by
  apply è
  let := ö
    (ῤ K K)
  have z : ∀ q : ῤ K K,
      Ñ A K K le_rfl a q = a.1 := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro k
    rw [Ħ]
    exact a.2 k
  simp only [Ϛ, ŀ]
  simp_rw [z]
  rw [Finset.sum_const, Finset.card_univ]
  have B : ΰ K K = ⊤ := Subgroup.subgroupOf_self _
  have j :
      Fintype.card (ῤ K K) = 1 := by
    rw [← Nat.card_eq_fintype_card,
      ← Ρ (ΰ K K),
      B, Subgroup.index_top]
  rw [j, one_nsmul]
namespace Ò
def Ξ (v : Ò D A) : v.ù :=
  ⟨1, by
    obtain ⟨a, j⟩ := v.ⅎ 1
    exact ⟨a, by simpa using j⟩⟩
@[simp]
lemma Ύg (v : Ò D A) :
    (v.Ξ : ú) = 1 :=
  rfl
def ĸ (v : Ò D A) (K : Ü G)
    (π : Å A K.Á) : Prop :=
  v.é K π = v.Ξ
def ł (v : Ò D A) (K : Ü G) :
    ϊ (Å A K.Á) :=
  (v.é K).ker
@[simp]
lemma ź (v : Ò D A)
    (K : Ü G)
    (u : Å A K.Á) :
    u ∈ v.ł K ↔ v.é K u = 0 :=
  Iff.rfl
lemma Ĺ
    (v : Ò D A)
    (E : æ G)
    (j : E.Ą D)
    (a : Å A E.Ê.Á) :
    v.é E.Á
        (Ï A E.Ê.Á E.Á.Á E.Ä a) =
      v.é E.Ê a := by
  let k := E.Ö
  have d :=
    E.Į D j
  apply è
  apply ō (E.È D).2
  calc
    (E.È D : ℕ) •
        ((v.é E.Á
          (Ï A E.Ê.Á E.Á.Á E.Ä a) :
          v.ù) : ú) =
      ((v.é E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä
          (Ï A E.Ê.Á E.Á.Á E.Ä a)) :
          v.ù) : ú) :=
        v.ŏ E
          (Ï A E.Ê.Á E.Á.Á E.Ä a)
    _ = ((v.é E.Ê ((E.Þ : ℕ) • a) :
          v.ù) : ú) := by
        rw [show Ì A E.Ê.Á E.Á.Á E.Ä
            (Ï A E.Ê.Á E.Á.Á E.Ä a) =
              (E.Þ : ℕ) • a by
          simpa [k, æ.Ö,
              æ.Þ] using
                ϯ A k a]
    _ = (E.Þ : ℕ) •
        ((v.é E.Ê a : v.ù) : ú) := ď Ÿ
            (map_nsmul (v.é E.Ê) (E.Þ : ℕ) a)
    _ = (E.È D : ℕ) •
        ((v.é E.Ê a : v.ù) : ú) := by
          rw [d]
lemma ῧf (v : Ò D A)
    (E : æ G)
    (d : E.Ą D)
    (π : Å A E.Ê.Á)
    (g : v.ĸ E.Ê π) :
    v.ĸ E.Á
      (Ï A E.Ê.Á E.Á.Á E.Ä π) := by
  rw [ĸ,
    v.Ĺ E d π]
  exact g
lemma ῦw (v : Ò D A)
    (E : æ G)
    (k : E.Û D)
    (π : Å A E.Á.Á) :
    v.ĸ E.Á π →
      v.ĸ E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä π) := by
  intro d
  have f := v.ŏ E π
  have j : (E.È D : ℕ) = 1 :=
    E.Ö.ŵ D k
  change (E.È D : ℕ) •
      ((v.é E.Á π : v.ù) : ú) =
    ((v.é E.Ê
      (Ì A E.Ê.Á E.Á.Á E.Ä π) :
        v.ù) : ú) at f
  rw [j, one_nsmul] at f
  rw [ĸ] at d ⊢
  apply è
  exact f.symm.trans (ď Ÿ d)
end Ò
end
section
section Generic
variable {G : Type u} [ē G] [Í G]
structure ÿ (K : Ü G) where
  Á : Â G
  Ä : Á.1 ≤ K.Á.1
  İ : ῥ K.Á Á
  ě : ῦ K.Á Á
  ἑ : ῤ K.Á Á
  ἡ : ∀ x, x ∈ Β ἑ
namespace ÿ
variable {K : Ü G}
abbrev Ö (E : ÿ K) :
    Ã.ß G where
  Á := E.Á
  Ê := K.Á
  Ä := E.Ä
  ă := E.ě
def Ą (E : ÿ K) (D : Ã G) : Prop :=
  E.Ö.Ą D
def Û (E : ÿ K)
    (D : Ã G) : Prop :=
  E.Ö.Û D
abbrev ż
    (E : ÿ K) : æ G := by
  let :=
    E.ě
  exact æ.ĳ E.Á K E.Ä
instance (E : ÿ K) :
    ῥ K.Á E.Á :=
  E.İ
instance (E : ÿ K) :
    ῦ K.Á E.Á :=
  E.ě
instance (E : ÿ K) :
    ὲ (ῤ K.Á E.Á) :=
  ö _
end ÿ
end Generic
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
structure Ě
    (D : Ã G) (K : Ü G)
    extends ÿ K where
  Ὺr : toÿ.Ą D
namespace Ě
variable {K : Ü G}
abbrev ż
    (E : Ě D K) :
    æ G :=
  E.toÿ.ż
lemma ὅ
    (E : Ě D K) :
    E.ż.Ą D := E.Ὺr
instance (E : Ě D K) :
    ῥ K.Á E.Á :=
  E.İ
instance (E : Ě D K) :
    ῦ K.Á E.Á :=
  E.ě
instance (E : Ě D K) :
    ὲ (ῤ K.Á E.Á) :=
  ö _
end Ě
namespace ÿ
variable {K : Ü G}
def ĩ (E : ÿ K)
    (A : Rep ℤ G) :
    Rep ℤ (ῤ K.Á E.Á) :=
  ë A K.Á E.Á E.Ä E.İ
end ÿ
lemma ῥi
    {Q : Type} [ē Q] [ὲ Q]
    (M : Rep ℤ Q) (g : Q) (D : ∀ x, x ∈ Β g)
    (B : ᾄ (ė M 0)) :
    ∀ x : M.V, M.ρ g x = x → ∃ y : M.V, M.norm.hom y = x := by
  let := Ġ g D
  let := ļ (α := Q)
  let S := č M g
  have j := Limits.IsZero.of_iso B
      (TateCohomology.ᾐ M g D).symm
  have F := (S.exact_iff_isZero_homology).2 j
  intro x G
  have A := sub_eq_zero.mpr G
  rcases (S.moduleCat_exact_iff.mp F x A) with ⟨y, hy⟩
  exact ⟨y, hy⟩
namespace Ò
lemma ὶ
    (v : Ò D A) (E : æ G)
    (f : ῥ E.Ê.Á E.Á.Á)
    (k : E.Ê.Á.1)
    (a : Å A E.Á.Á) :
    v.é E.Á
        (ř A E.Ê.Á E.Á.Á E.Ä
          f k a) =
      v.é E.Á a := by
  apply è
  apply ō (E.Á.È D).2
  calc
    (E.Á.È D : ℕ) •
        ((v.é E.Á
          (ř A E.Ê.Á E.Á.Á E.Ä
            f k a) : v.ù) : ú) =
      v.Ū E.Á
        (ř A E.Ê.Á E.Á.Á E.Ä
          f k a) :=
        v.ϛ E.Á _
    _ = v.Ū E.Á a := by
      change v.1
          (ἧ A E.Á.Á
            (ř A E.Ê.Á E.Á.Á E.Ä
              f k a)) =
        v.1 (ἧ A E.Á.Á a)
      congr 1
      let T : Ã.Ϙ G := {
        top := E.Á.Á
        Ὤ := E.Ê.Á
        Ê := å G
        ŧ := E.Ä
        Ş := ø E.Ê.Á
        ἅ := E.ă
        ϰ := E.Ê.ě }
      calc
        Ì A (å G) E.Á.Á
            (E.Ä.trans (ø E.Ê.Á))
            (ř A E.Ê.Á E.Á.Á E.Ä
              f k a) =
          Ì A (å G) E.Ê.Á
            (ø E.Ê.Á)
            (Ì A E.Ê.Á E.Á.Á E.Ä
              (ř A E.Ê.Á E.Á.Á E.Ä
                f k a)) :=
          (T.Ἐ A _).symm
        _ = Ì A (å G) E.Ê.Á
            (ø E.Ê.Á)
            (Ì A E.Ê.Á E.Á.Á E.Ä a) := by
          rw [ῥb A E.Ê.Á E.Á.Á
            E.Ä f k a]
        _ = Ì A (å G) E.Á.Á
            (E.Ä.trans (ø E.Ê.Á)) a :=
          T.Ἐ A a
    _ = (E.Á.È D : ℕ) •
        ((v.é E.Á a : v.ù) : ú) :=
      (v.ϛ E.Á a).symm
def Ῡl
    (v : Ò D A) (E : æ G)
    (i : ῥ E.Ê.Á E.Á.Á)
    (k : E.Ê.Á.1) :
    v.ł E.Á →ₗ[ℤ] v.ł E.Á where
  toFun u := ⟨ř A E.Ê.Á E.Á.Á E.Ä
      i k u.1, by
    rw [ź,
      v.ὶ E i k u.1]
    exact u.2⟩
  map_add' u w := by
    apply è
    apply è
    exact map_add (A.ρ k.1) _ _
  map_smul' n u := by
    apply è
    apply è
    exact map_zsmul (A.ρ k.1) n u.1.1
def ᾒ
    (v : Ò D A) (E : æ G)
    (j : ῥ E.Ê.Á E.Á.Á) :
    Rep ℤ E.Ê.Á.1 :=
  Rep.of
    { toFun := fun k ↦ v.Ῡl E j k
      map_one' := by
        ext u
        change A.ρ (1 : G) u.1.1 = u.1.1
        simp
      map_mul' := by
        intro q z
        ext u
        change A.ρ (q.1 * z.1) u.1.1 =
          A.ρ q.1 (A.ρ z.1 u.1.1)
        rw [map_mul]
        rfl }
lemma ᾣ
    (v : Ò D A) (E : æ G)
    (d : ῥ E.Ê.Á E.Á.Á) :
    Representation.IsTrivial
      ((v.ᾒ E d).ρ.comp
        (ΰ E.Ê.Á E.Á.Á).subtype) := by
  constructor
  intro s
  ext u
  apply è
  apply è
  exact u.1.2
    ⟨s.1.1, (ä E.Ê.Á E.Á.Á E.Ä s.1).1 s.2⟩
def Ĵ
    (v : Ò D A) (E : æ G)
    (g : ῥ E.Ê.Á E.Á.Á) :
    Rep ℤ (ῤ E.Ê.Á E.Á.Á) := by
  let := g
  let :=
    v.ᾣ E g
  exact (v.ᾒ E g).ofQuotient
    (ΰ E.Ê.Á E.Á.Á)
end Ò
namespace Ě
variable {K : Ü G}
def Ĵ
    (E : Ě D K) (v : Ò D A) :
    Rep ℤ (ῤ K.Á E.Á) :=
  v.Ĵ E.ż E.İ
end Ě
namespace Ò
def Ῡk
    (v : Ò D A) (E : æ G)
    (g : E.Ą D) :
    v.ł E.Ê →+ v.ł E.Á where
  toFun u := ⟨Ï A E.Ê.Á E.Á.Á E.Ä u.1, by
    rw [ź]
    exact (v.Ĺ E g u.1).trans
      u.2⟩
  map_zero' := by
    apply è
    rfl
  map_add' _ _ := by
    apply è
    rfl
lemma Ὂ
    (v : Ò D A) (E : æ G)
    (g : ῥ E.Ê.Á E.Á.Á)
    (q : ῤ E.Ê.Á E.Á.Á)
    (u : v.ł E.Á) :
    (((v.Ĵ E g).ρ q u).1 :
        Å A E.Á.Á).1 =
      Ñ A E.Ê.Á E.Á.Á E.Ä u.1 q := by
  refine Quotient.inductionOn' q ?_
  intro k
  rw [Ħ]
  rfl
lemma Ὕ
    (v : Ò D A) (E : æ G)
    (j : ῥ E.Ê.Á E.Á.Á)
    (u : v.ł E.Á) :
    let := ö
      (ῤ E.Ê.Á E.Á.Á)
    ((((v.Ĵ E j).norm.hom u).1 :
        Å A E.Á.Á) : A.V) =
      ((Ì A E.Ê.Á E.Á.Á E.Ä u.1 :
        Å A E.Ê.Á) : A.V) := by
  let := ö
    (ῤ E.Ê.Á E.Á.Á)
  rw [Ϛ]
  change
    (((Representation.norm (v.Ĵ E j).ρ) u).1 :
      Å A E.Á.Á).1 =
      ŀ A E.Ê.Á E.Á.Á E.Ä u.1
  rw [Representation.norm, ŀ]
  let d :=
    (Å A E.Á.Á).subtype.comp
      (v.ł E.Á).subtype
  refine (ď d (LinearMap.sum_apply Finset.univ
    (fun q : ῤ E.Ê.Á E.Á.Á ↦
      (v.Ĵ E j).ρ q) u)).trans ?_
  refine (map_sum d _ _).trans ?_
  apply Τ rfl
  intro q _
  exact v.Ὂ E j q u
lemma ᾈ
    (v : Ò D A) (E : æ G)
    (j : ῥ E.Ê.Á E.Á.Á)
    (q : E.Ą D)
    (g : ῤ E.Ê.Á E.Á.Á)
    (H : ∀ x, x ∈ Β g) :
    letI := ö
      (ῤ E.Ê.Á E.Á.Á)
    ᾄ
        (ė (v.Ĵ E j) 0) →
      ∀ u : v.ł E.Ê, ∃ ε : v.ł E.Á,
        Ì A E.Ê.Á E.Á.Á E.Ä ε.1 = u.1 := by
  let := ö
    (ῤ E.Ê.Á E.Á.Á)
  intro C u
  let U := v.Ĵ E j
  let F := v.Ῡk E q u
  have B : U.ρ g F = F := by
    refine Quotient.inductionOn' g ?_
    intro k
    apply è
    apply è
    exact u.1.2 k
  obtain ⟨ε, w⟩ := ῥi
    U g H C F B
  refine ⟨ε, ?_⟩
  apply è
  exact ((v.Ὕ E j ε).symm).trans (ď
    (fun z : v.ł E.Á ↦
    ((z.1 : Å A E.Á.Á) : A.V)) w)
def Ĩ
    (D : Ã G) (v : Ò D A) : Prop :=
  ∀ (K : Ü G)
    (E : Ě D K),
    ᾄ (ė (E.Ĵ v) 0) ∧
      ᾄ (ė (E.Ĵ v) (-1))
end Ò
end
section
variable {G : Type} [ē G] [Í G]
structure ῦt (A : Rep ℤ G)
    (K : Ü G) (E : ÿ K) : Prop where
  ℛ : Ë (ė (E.ĩ A) 0)
  Ῡp :
    Ë (ė (E.ĩ A) (-1))
  ῼ :
    ģ (ė (E.ĩ A) 0) =
      (E.Ö.Þ : ℕ)
  ᾦ :
    ģ (ė (E.ĩ A) (-1)) = 1
def Ď (A : Rep ℤ G) : Prop :=
  ∀ (K : Ü G) (E : ÿ K),
    ῦt A K E
namespace Ď
variable {A : Rep ℤ G}
lemma ῼ
    (b : Ď A)
    (K : Ü G) (E : ÿ K) :
    ģ (ė (E.ĩ A) 0) =
      (E.Ö.Þ : ℕ) :=
  (b K E).ῼ
lemma ᾦ
    (b : Ď A)
    (K : Ü G) (E : ÿ K) :
    ģ (ė (E.ĩ A) (-1)) = 1 :=
  (b K E).ᾦ
lemma ῦp
    (k : Ď A)
    (K : Ü G) (E : ÿ K) :
    ᾄ (ė (E.ĩ A) (-1)) := by
  let H := ė (E.ĩ A) (-1)
  let := (k K E).Ῡp
  have j : ģ H = 1 := by
    simpa [H] using k.ᾦ K E
  let := (Nat.card_eq_one_iff_unique.mp j).1
  exact ModuleCat.isZero_of_subsingleton H
end Ď
end
section
variable {G : Type*} [ē G] [Í G]
namespace Ã
def Ī (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (i : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L i) : Ú K.Á.1 :=
  (D.Ĝ K L i σ).1.comap
    (ñ (D.Ô K.Á L i))
@[simp]
lemma Ῡq (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (c : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L c) (k : K.Á.1) :
    k ∈ D.Ī K L c σ ↔
      Α k ∈
        (D.Ĝ K L c σ).1 :=
  Iff.rfl
lemma ῤo (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (f : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L f) :
    IsClosed
      (D.Ī K L f σ : Set K.Á.1) := (D.Ĝ K L f σ).isClosed'.preimage
    continuous_quotient_mk'
def Ø (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [hLnormal : ῥ K.Á L]
    (σ : D.á K L j) : Â G where
  toSubgroup :=
    (D.Ī K L j σ).map
      K.Á.1.subtype
  isClosed' := K.Á.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (D.ῤo K L j σ)
@[simp]
lemma ῧg (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (c : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L c) (g : G) :
    g ∈ D.Ø K L c σ ↔
      ∃ k : K.Á.1,
        k ∈ D.Ī K L c σ ∧ k.1 = g := by
  rfl
lemma ó (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    (D.Ø K L d σ).1 ≤ K.Á.1 := by
  rintro g ⟨k, _, rfl⟩
  exact k.2
lemma ῤn (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    ΰ K.Á (D.Ø K L d σ) =
      D.Ī K L d σ := by
  ext k
  change
    (k.1 ∈ D.Ø K L d σ) ↔
      k ∈ D.Ī K L d σ
  rw [D.ῧg K L d σ]
  constructor
  · rintro ⟨t, z, j⟩
    have : t = k := è j
    simpa [this] using z
  · intro q
    exact ⟨k, q, rfl⟩
lemma ũ
    (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    D.Ô K.Á L d ≤
      D.Ī K L d σ := by
  intro k f
  change QuotientGroup.mk k ∈
    (D.Ĝ K L d σ).1
  rw [(ş k).2 f]
  exact Subgroup.one_mem _
lemma ὦ (D : Ã G)
    [Æ G]
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L d) :
    (D.ὰ L).1 ≤
      (D.Ø K L d σ).1 := by
  intro g j
  let k : K.Á.1 := ⟨g, d j.1⟩
  have s := j.1
  have q := j.2
  exact ⟨k,
    D.ũ
      K L d σ ⟨s, q⟩,
    rfl⟩
lemma û (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (k : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (σ : D.á K L k) :
    ῦ K.Á (D.Ø K L k σ) := by
  let N := D.Ô K.Á L k
  let Q := K.Á.1 ⧸ N
  let Γ : Ú Q :=
    (D.Ĝ K L k σ).1
  let S :=
    D.Ī K L k σ
  let : Ë (Q ⧸ Γ) := by
    simpa [Q, Γ, N] using
      D.ῦb K L k σ
  have q : Γ.index ≠ 0 := Γ.index_ne_zero_of_finite
  have A : S.index ≠ 0 := by
    rw [show S = Γ.comap (ñ N) by rfl]
    rw [Subgroup.index_comap_of_surjective Γ
      (Ž N)]
    exact q
  apply ὡ
  change
    (ΰ K.Á (D.Ø K L k σ)).index ≠ 0
  rw [D.ῤn K L k σ]
  exact A
def Ὀ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (σ : D.á K L b) :
    ß G where
  Á := D.Ø K L b σ
  Ê := K.Á
  Ä := D.ó K L b σ
  ă := D.û K L b σ
lemma Ὠ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ó D) (L : Â G)
    (f : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L f) :
    D.Ī K L f σ ⊓
        D.Ė K.Á =
      D.Ô K.Á L f := by
  apply le_antisymm
  · intro k j
    let a : D.Ĝ K L f σ :=
      ⟨Α k, j.1⟩
    have z : D.ŷ K L f σ a = 1 := by
      apply ĵ
      apply ō
        (D.ń K L f σ)
      change D.ò K L f σ •
          (D.ŷ K L f σ a).toAdd =
        D.ò K L f σ • (1 : Ŋ).toAdd
      rw [D.ἁ]
      change (D.ô K k).toAdd =
        D.ò K L f σ • (1 : Ŋ).toAdd
      have q : D.ô K k = 1 := by
        change k ∈ (D.ô K).1.ker
        rw [D.Ἒ K]
        exact j.2
      rw [q]
      simp
    have B : a = 1 := by
      apply D.ᾏ K L f σ
      simpa using z
    apply (ş k).mp
    exact ď Ÿ B
  · intro k j
    exact
      ⟨D.ũ
          K L f σ j,
        j.2⟩
lemma ῥw (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j) :
    D.ὰ (D.Ø K L j σ) =
      D.ὰ L := by
  ext g
  constructor
  · intro z
    obtain ⟨k, A, C⟩ := z.1
    have q := z.2
    have B := (ď D.Þ C).trans q
    have F : k ∈ D.Ô K.Á L j := by
      rw [← D.Ὠ
        K L j σ]
      exact ⟨A, B⟩
    exact ⟨C ▸ F.1, z.2⟩
  · intro z
    let k : K.Á.1 := ⟨g, j z.1⟩
    have q := z.2
    have H := z.1
    have B := q
    have A : k ∈ D.Ī K L j σ :=
      D.ũ
        K L j σ ⟨H, B⟩
    exact ⟨⟨k, A, rfl⟩, z.2⟩
lemma Ὡ
    (D : Ã G) [Æ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j) :
    (D.Ī K L j σ).map
        (D.ô K).1 =
      (D.ķ K L j σ).1.range := by
  ext z
  constructor
  · rintro ⟨k, q, rfl⟩
    exact ⟨⟨Α k, q⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨k, q⟩ := Ž
      (D.Ô K.Á L j) a.1
    have w : k ∈ D.Ī K L j σ := by
      change (ñ (D.Ô K.Á L j)) k ∈
        (D.Ĝ K L j σ).1
      exact q.symm ▸ a.2
    refine ⟨k, w, ?_⟩
    exact ((D.ἓ K L j k).symm).trans (ď (D.ą K L j) q)
lemma Ἓ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (B : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L B) :
    ((D.Ø K L B σ).1.map
        D.Þ.1).relIndex
      (K.Á.1.map D.Þ.1) =
      D.ò K L B σ := by
  let S :=
    D.Ī K L B σ
  let T :=
    (D.ô K).1
  let J :=
    (Ὼ (K.È : ℕ)).1
  have R : (D.ἲ K.Á).1 = J.comp T := by
    apply MonoidHom.ext
    intro k
    exact ĵ ((D.Ń K k).symm)
  have C :
      (D.Ø K L B σ).1.map
          D.Þ.1 =
        S.map (D.ἲ K.Á).toMonoidHom := by
    ext z
    constructor
    · rintro ⟨g, U, rfl⟩
      obtain ⟨k, P, V⟩ := U
      refine ⟨k, P, ?_⟩
      exact ď D.Þ V
    · rintro ⟨k, P, rfl⟩
      exact ⟨k.1, ⟨k, P, rfl⟩, rfl⟩
  have E :
      K.Á.1.map D.Þ.1 =
        (⊤ : Ú K.Á.1).map
          (D.ἲ K.Á).toMonoidHom := by
    ext z
    constructor
    · rintro ⟨g, U, rfl⟩
      exact ⟨⟨g, U⟩, trivial, rfl⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.1, k.2, rfl⟩
  have O : Ε J := by
    intro x y W
    apply ĵ
    apply ō K.È.2
    exact ď ό W
  have Q : (⊤ : Ú K.Á.1).map T = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨k, P⟩ := D.Ŝ K z
    exact ⟨k, trivial, P⟩
  rw [C, E, R, ← Subgroup.map_map, ← Subgroup.map_map, Subgroup.relIndex_map_map_of_injective _ _ O]
  rw [show S.map T =
      (D.ķ K L B σ).1.range by
        simpa [S, T] using
          D.Ὡ
            K L B σ]
  rw [Q, ᾴ,
    D.ὑ K L B σ,
    AddSubgroup.index_toSubgroup,
    ᾰ _
      (D.ń K L B σ)]
lemma ϧ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (c : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (σ : D.á K L c) :
    ((D.Ὀ K L c σ).È D : ℕ) =
      D.ò K L c σ := by
  let E := D.Ὀ K L c σ
  rw [← E.Ϭ D]
  simpa [E, Ὀ] using
    D.Ἓ K L c σ
lemma ἇ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j) :
    Ë
      (↥(K.Á.1.map D.Þ.1) ⧸
        ((D.Ø K L j σ).1.map
            D.Þ.1).subgroupOf
          (K.Á.1.map D.Þ.1)) := by
  apply (Subgroup.index_ne_zero_iff_finite).mp
  change ((D.Ø K L j σ).1.map
      D.Þ.1).relIndex
        (K.Á.1.map D.Þ.1) ≠ 0
  rw [D.Ἓ K L j σ]
  exact (D.ń K L j σ).ne'
def Ἠ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (g : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L g) :
    Ó D := by
  let := D.ἇ K L g σ
  exact Ó.Ῡn D
    (D.Ø K L g σ) K
    (D.ó K L g σ)
lemma Ἶ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    (σ : D.á K L j) :
    ((D.Ἠ K L j σ).È : ℕ) =
      D.ò K L j σ * (K.È : ℕ) := by
  let A := D.Ἠ K L j σ
  let E : Ù G := {
    Á := D.Ø K L j σ
    Ê := K.Á
    Ä := D.ó K L j σ
  }
  let := D.ἇ K L j σ
  have z :
      E.ĕ D =
        (D.ò K L j σ : ῂ) := by
    rw [Ù.ĕ]
    change Cardinal.mk
        (↥(K.Á.1.map D.Þ.1) ⧸
          ((D.Ø K L j σ).1.map
              D.Þ.1).subgroupOf
            (K.Á.1.map D.Þ.1)) = _
    rw [← Nat.cast_card]
    exact_mod_cast D.Ἓ K L j σ
  have q :=
    E.Ŧ D
  change E.ĕ D *
      D.ϐ K.Á =
    D.ϐ A.Á at q
  rw [z, K.Ἑ,
    A.Ἑ] at q
  exact_mod_cast q.symm
end Ã
end
section ῧz
variable {G : Type u} [ē G] [Í G]
structure Ā (E K : Â G) where
  Á : Â G
  Κ : E.1 ≤ Á.1
  Ä : Á.1 ≤ K.1
  ě : ῦ K Á
namespace Ã
def į (D : Ã G) (L : Â G) :
    Â G :=
  D.ὰ L
lemma Ὅ
    (D : Ã G) (L : Â G) :
    D.į L = D.ὰ L := by
  rfl
@[simp]
lemma ᾜ
    (D : Ã G) (L : Â G) (g : G) :
    g ∈ D.į L ↔ g ∈ L ∧ D.Þ g = 1 := by
  rw [D.Ὅ]
  exact D.Ῡf L g
lemma ῤd (D : Ã G) (L : Â G) :
    (D.į L).1 ≤ L.1 := by
  rw [D.Ὅ]
  exact inf_le_left
lemma Ō (D : Ã G)
    {L K : Â G} (c : L ≤ K) :
    (D.į L).1 ≤ K.1 :=
  (D.ῤd L).trans c
lemma ΰd (D : Ã G)
    (K L : Â G) (g : L ≤ K) :
    ΰ K (D.į L) =
      D.Ô K L g := by
  ext k
  constructor
  · intro q
    have j :=
      (ä K (D.į L)
        (D.Ō g) k).1 q
    have f := (D.ᾜ L k.1).1 j
    exact ⟨(ä K L g k).2 f.1,
      (D.œ K k).2 f.2⟩
  · intro q
    apply (ä K (D.į L)
      (D.Ō g) k).2
    apply (D.ᾜ L k.1).2
    exact ⟨(ä K L g k).1 q.1,
      (D.œ K k).1 q.2⟩
lemma Š (D : Ã G)
    (K L : Â G) (g : L ≤ K)
    [ῥ K L] :
    ῥ K (D.į L) := by
  rw [ῥ, D.ΰd K L g]
  infer_instance
end Ã
end ῧz
namespace Ò
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
def Ĥ (v : Ò D A) (K : Ü G) :
    Å A K.Á :=
  Ὺ (v.Ŵ K v.Ξ)
@[simp]
lemma ῦn (v : Ò D A)
    (K : Ü G) :
    v.é K (v.Ĥ K) = v.Ξ :=
  Ῡ (v.Ŵ K v.Ξ)
lemma Ŷ (v : Ò D A)
    (K : Ü G) :
    v.ĸ K (v.Ĥ K) :=
  v.ῦn K
end Ò
section Ῡg
variable {G : Type u} [ē G] [Í G]
namespace Ã
def Ϸ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (σ : D.á K L b) :
    Ā (D.į L) K.Á where
  Á := D.Ø K L b σ
  Κ := D.ὦ K L b σ
  Ä := D.ó K L b σ
  ě := D.û K L b σ
lemma Ĭ (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ü G) (L : Â G)
    (d : L ≤ K.Á)
    [hLnormal : ῥ K.Á L]
    [j : ῦ K.Á L]
    (σ : D.á (K.ç D) L d
      (hLnormal := by
        simpa using hLnormal)) :
    ῦ (å G) (D.Ø (K.ç D) L d
          (hLnormal := by
            simpa using hLnormal) σ) := by
  let k := K.ç D
  let q : ῥ k.Á L := by
    simpa using hLnormal
  let v : ῦ k.Á L := by
    simpa using j
  let :=
    D.û k L d σ
  exact ŭ (å G) K.Á
    (D.Ø k L d σ)
    (D.ó k L d σ) (ø K.Á)
end Ã
end Ῡg
section ῧq
variable {G : Type u} [ē G] [Í G]
namespace Ā
def ᾳ [Æ G]
    {E K : Â G} (M : Ā E K) :
    Â G where
  toSubgroup :=
    (ΰ K M.Á).normalCore.map
      K.1.subtype
  isClosed' := K.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      ((ΰ K M.Á).normalCore_isClosed
        (ⅉ K M.Á M.Ä))
lemma ῥa [Æ G]
    {E K : Â G} (M : Ā E K) :
    (M.ᾳ).1 ≤ K.1 := by
  rintro g ⟨k, _, rfl⟩
  exact k.2
lemma Ῠb [Æ G]
    {E K : Â G} (M : Ā E K) :
    (M.ᾳ).1 ≤ M.Á.1 := by
  rintro g ⟨k, hk, rfl⟩
  exact (ä K M.Á M.Ä k).1
    ((ΰ K M.Á).normalCore_le hk)
lemma ὼ [Æ G]
    {E K : Â G} (M : Ā E K) :
    ΰ K M.ᾳ =
      (ΰ K M.Á).normalCore := by
  ext k
  constructor
  · intro w
    obtain ⟨A, z, j⟩ := w
    have d : A = k := è j
    simpa [d] using z
  · intro w
    exact ⟨k, w, rfl⟩
def ἕ [Æ G]
    {E K : Â G} (M : Ā E K)
    [ῥ K E] :
    Ā E K where
  Á := M.ᾳ
  Κ := by
    intro e D
    let z : K.1 := ⟨e, M.Ä (M.Κ D)⟩
    have B :=
      (ä K E (M.Κ.trans M.Ä) z).2 D
    have A : ΰ K E ≤
        ΰ K M.Á := by
      intro x J
      apply (ä K M.Á M.Ä x).2
      exact M.Κ
        ((ä K E (M.Κ.trans M.Ä) x).1 J)
    have j :=
      (Subgroup.normal_le_normalCore.mpr A) B
    exact ⟨z, j, rfl⟩
  Ä := M.ῥa
  ě := by
    let H := ΰ K M.Á
    let : H.FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient K.1 _ H M.ě
    let : H.normalCore.FiniteIndex := ἃ
    rw [ῦ, ῤ, M.ὼ]
    infer_instance
lemma ῤh [Æ G]
    {E K : Â G} (M : Ā E K)
    [ῥ K E] :
    (M.ἕ).Á.1 ≤ M.Á.1 :=
  M.Ῠb
instance Ῠg [Æ G]
    {E K : Â G} (M : Ā E K)
    [ῥ K E] :
    ῥ K (M.ἕ).Á := by
  change ῥ K M.ᾳ
  rw [ῥ, M.ὼ]
  infer_instance
def ℌ
    {E K : Â G} (M : Ā E K)
    (S : Â G) : Â G :=
  M.Á ⊓ S
lemma ᾓ
    {E K : Â G} (M : Ā E K)
    (S : Â G) :
    (M.ℌ S).1 ≤ S.1 :=
  inf_le_right
lemma ῦi
    {E K : Â G} (M : Ā E K)
    (S : Â G) (_ : S.1 ≤ K.1)
    [k : ῦ K S] :
    ῦ K (M.ℌ S) := by
  have B : M.Á.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ K.1 _
      (ΰ K M.Á) M.ě
  have q : S.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ K.1 _
      (ΰ K S) k
  apply ὡ
  change (ΰ K (M.ℌ S)).index ≠ 0
  have C : ΰ K (M.ℌ S) =
      (M.Á.1 ⊓ S.1).subgroupOf K.1 := by
    ext x
    rw [À, À, Subgroup.mem_inf]
    rfl
  rw [C]
  simpa only [Subgroup.relIndex] using
    Subgroup.relIndex_inf_ne_zero B q
lemma ᾯ
    {P M K : Â G}
    (_ : P.1 ≤ K.1)
    (E : M.1 ≤ K.1)
    (B : P.1 ≤ M.1)
    [j : ῦ K P] :
    ῦ M P := by
  have q : P.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ K.1 _
      (ΰ K P) j
  have k : P.1.relIndex M.1 ≠ 0 := by
    intro C
    have A := Subgroup.relIndex_mul_relIndex
      P.1 M.1 K.1 B E
    rw [C, zero_mul] at A
    exact q A.symm
  apply ὡ
  change (ΰ M P).index ≠ 0
  simpa [Subgroup.relIndex] using k
end Ā
namespace Ã
lemma ᾫ (D : Ã G)
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [H : ῥ K.Á L]
    [ῦ K.Á L]
    (A :
      (Ã.Ù.mk L K.Á j).Ą D)
    (φ : K.Á.1)
    (d : D.ô K φ =
      Ý (1 : ú)) :
    ∀ x : ῤ K.Á L,
      x ∈ Β (Α φ) := by
  intro x
  obtain ⟨q, T⟩ := D.Ἰ K L j x
  obtain ⟨n, _hn, B⟩ := q.2
  let t := ύ q.1
  have J :=
    ά q.1
  have W : D.ô K t =
      (Ý (1 : ú)) ^ n := by
    exact (ď (D.ą K L j) J).trans B
  let z := t⁻¹ * φ ^ n
  have P : z ∈ D.Ė K.Á := by
    rw [← D.Ἒ K]
    calc
      D.ô K z =
          (D.ô K t)⁻¹ *
            (D.ô K φ) ^ n := by
        simp [z, map_mul, map_inv, map_pow]
      _ = ((Ý (1 : ú)) ^ n)⁻¹ *
            (Ý (1 : ú)) ^ n := by
        rw [W, d]
      _ = 1 := by simp
  have R : z.1 ∈ L.1 :=
    ((Ã.Ù.mk L K.Á j).ů D).1
      A ⟨z.2, P⟩
  have V :=
    (ä K.Á L j z).2 R
  have F :
      (Α t : ῤ K.Á L) = (Α φ) ^ n := by
    apply QuotientGroup.eq.mpr
    simpa [z] using V
  have O :
      (Α t : ῤ K.Á L) = x := by
    exact (ď (D.Ŕ K.Á L j) J).trans T
  have C := O.symm.trans F
  rw [C]
  exact Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), by simp⟩
lemma ΰk
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (q : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (j :
      (Ã.Ù.mk L K.Á q).Ą D) :
    ∃ g : ῤ K.Á L,
      ∀ x, x ∈ Β g := by
  obtain ⟨φ, d⟩ := D.Ŝ K
    (Ý (1 : ú))
  refine ⟨Α φ, ?_⟩
  exact D.ᾫ
    K L q j φ d
end Ã
end ῧq
section
variable {G : Type*} [ē G] [Í G]
namespace Ā
def Χ {E K : Â G}
    (M N : Ā E K) :
    Ā E K where
  Á := M.Á ⊓ N.Á
  Κ := fun x g ↦ ⟨M.Κ g, N.Κ g⟩
  Ä := (inf_le_left :
    (M.Á ⊓ N.Á).1 ≤ M.Á.1).trans M.Ä
  ě := by
    let := N.ě
    exact M.ῦi N.Á N.Ä
lemma Ῡv {E K : Â G}
    (M N : Ā E K) :
    (M.Χ N).Á.1 ≤ M.Á.1 :=
  inf_le_left
lemma Ῡo {E K : Â G}
    (M N : Ā E K) :
    (M.Χ N).Á.1 ≤ N.Á.1 :=
  inf_le_right
end Ā
end
section Ύl
variable {G : Type} [ē G] [Í G]
def Ň (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K)
    [ῦ K L] :
    ϊ (Å A K) :=
  (Ì A K L b).range
def ã (A : Rep ℤ G) (K L : Â G)
    (a : L ≤ K)
    [ῦ K L] :=
  Å A K ⧸ Ň A K L a
instance Ὺl
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L] :
    AddCommGroup (ã A K L g) := by
  unfold ã
  infer_instance
def ᾎ
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L] :
    ã A K L g ≃+
      Å A K ⧸ Ň A K L g := by
  unfold ã
  exact AddEquiv.refl _
def ὤ
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L] :
    Å A K →+ ã A K L g := by
  unfold ã
  exact ᾃ (Ň A K L g)
def ĉ
    (A : Rep ℤ G) (K L : Â G)
    (b : L ≤ K)
    [ῦ K L]
    (a : Å A K) :
    ã A K L b :=
  ὤ A K L b a
@[simp]
lemma ῦh
    (A : Rep ℤ G) (K L : Â G)
    (d : L ≤ K)
    [ῦ K L]
    (n : ℕ) (a : Å A K) :
    ĉ A K L d (n • a) =
      n • ĉ A K L d a := map_nsmul (ὤ A K L d) n a
@[simp]
lemma ś
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L]
    (a : Å A K) :
    ĉ A K L g a = 0 ↔
      a ∈ Ň A K L g := by
  unfold ĉ ὤ ã
  exact Ψ _
lemma ϵ
    (A : Rep ℤ G) (K L : Â G)
    (w : L ≤ K)
    [ῦ K L] :
    Δ (ĉ A K L w) := by
  intro q
  change Å A K ⧸
    Ň A K L w at q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
    (Ň A K L w) q
  exact ⟨a, rfl⟩
def ὖ
    {B : Type*} [AddCommGroup B]
    (A : Rep ℤ G) (K L : Â G)
    (g : L ≤ K)
    [ῦ K L]
    (f : Å A K →+ B)
    (hf : Ň A K L g ≤ f.ker) :
    ã A K L g →+ B := by
  unfold ã
  exact QuotientAddGroup.lift (Ň A K L g) f hf
@[simp]
lemma Ῡh
    {B : Type*} [AddCommGroup B]
    (A : Rep ℤ G) (K L : Â G)
    (c : L ≤ K)
    [ῦ K L]
    (f : Å A K →+ B)
    (hf : Ň A K L c ≤ f.ker)
    (a : Å A K) :
    ὖ A K L c f hf
        (ĉ A K L c a) = f a := by
  rfl
end Ύl
section Ῠl
variable {G : Type u} [ē G] [Í G]
namespace Ã
def ϖ (D : Ã G)
    (K L : Â G) (b : L ≤ K)
    [a : ῦ K L] :
    Ā (D.į L) K where
  Á := L
  Κ := D.ῤd L
  Ä := b
  ě := a
end Ã
end Ῠl
section ῒ
variable {G : Type u} [ē G] [Í G]
structure Ç (K : Â G) where
  Á : Â G
  Ä : Á.1 ≤ K.1
  İ : ῥ K Á
  ě : ῦ K Á
namespace Ç
variable {K : Â G}
def ϗ (L : Ç K) :
    Ã.ň K where
  Á := L.Á
  Ä := L.Ä
  İ := L.İ
def Ö (L : Ç K) :
    Ã.ß G where
  Á := L.Á
  Ê := K
  Ä := L.Ä
  ă := L.ě
def É (L : Ç K) : Type u :=
  ῤ K L.Á
def Û (L : Ç K)
    (D : Ã G) : Prop :=
  L.Ö.Û D
instance ῥz (L : Ç K) :
    ῥ K L.Á :=
  L.İ
instance ῦe (L : Ç K) :
    ē L.É := by
  change ē
    (ῤ K L.Á)
  infer_instance
instance Ὺh (L : Ç K) :
    Ë L.É :=
  L.ě
def Î (L : Ç K) :
    L.É ≃*
      (ῤ K L.Á) :=
  MulEquiv.refl _
def ġ (L : Ç K) :
    K.1 →* L.É :=
  ñ (ΰ K L.Á)
@[simp]
lemma ἆ (L : Ç K)
    (k : K.1) :
    L.Î (L.ġ k) =
      (Α k :
        ῤ K L.Á) :=
  rfl
@[simp]
lemma ὀ (L : Ç K)
    (k : K.1) :
    L.ġ k = 1 ↔
      k ∈ ΰ K L.Á := by
  constructor
  · intro h
    apply (ş k).1
    calc
      (Α k :
          ῤ K L.Á) =
          L.Î (L.ġ k) :=
        (L.ἆ k).symm
      _ = L.Î 1 := ď L.Î h
      _ = 1 := L.Î.map_one
  · intro d
    apply L.Î.injective
    rw [L.ἆ, L.Î.map_one]
    exact (ş k).2 d
lemma ᾙ (L : Ç K) :
    Δ L.ġ := by
  intro q
  obtain ⟨k, d⟩ := Ž
    (ΰ K L.Á) (L.Î q)
  refine ⟨k, L.Î.injective ?_⟩
  rw [L.ἆ]
  exact d
def Ϫ (L : Ç K) :
    L.É ≃* L.ϗ.É :=
  L.Î.trans
    L.ϗ.Î.symm
@[simp]
lemma Ά
    (L : Ç K) (D : Ã G) :
    L.ϗ.Û D ↔ L.Û D :=
  Iff.rfl
lemma Ϗ
    (L : Ç K) (D : Ã G)
    (b : L.Û D) :
    L.ϗ.Û D :=
  (L.Ά D).2 b
lemma ἂ
    {P L K : Â G}
    (_ : P.1 ≤ L.1)
    (_ : L ≤ K)
    [j : ῦ L P]
    [k : ῦ K L] :
    ῦ K P := by
  have B : P.1.relIndex L.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ L.1 _
      (ΰ L P) j
  have C : L.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ K.1 _
      (ΰ K L) k
  apply ὡ
  change (ΰ K P).index ≠ 0
  simpa [Subgroup.relIndex] using
    Subgroup.relIndex_ne_zero_trans B C
lemma Ὦ
    {P M K : Â G}
    (_ : P.1 ≤ K.1)
    (E : M.1 ≤ K.1)
    (q : P.1 ≤ M.1)
    [j : ῦ K P] :
    ῦ M P := by
  have C : P.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Ϟ K.1 _
      (ΰ K P) j
  have D : P.1.relIndex M.1 ≠ 0 := by
    intro A
    have k := Subgroup.relIndex_mul_relIndex
      P.1 M.1 K.1 q E
    rw [A, zero_mul] at k
    exact C k.symm
  apply ὡ
  change (ΰ M P).index ≠ 0
  simpa [Subgroup.relIndex] using D
def refl (K : Â G) : Ç K where
  Á := K
  Ä := le_rfl
  İ := by
    have g : ΰ K K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact x.2
    rw [ῥ, g]
    infer_instance
  ě := by
    have g : ΰ K K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact x.2
    rw [ῦ, ῤ, g]
    infer_instance
end Ç
end ῒ
section Representation
variable {G : Type} [ē G] [Í G]
namespace Ç
variable {K : Â G}
end Ç
end Representation
section
variable {G : Type} [ē G] [Í G]
namespace Ü
end Ü
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
end Ò
end
section
variable {G : Type u} [ē G] [Í G]
namespace Ã
def ϒ (D : Ã G)
    (K : Ó D) (L : Â G)
    (k : L ≤ K.Á)
    [ῥ K.Á L] :
    D.á K L k := by
  let g := D.š K L k
    (Ý (1 : ú))
  refine ⟨Ὺ g, 1, Nat.one_pos, ?_⟩
  rw [pow_one, ← D.ἴ]
  exact Ῡ g
@[simp]
lemma ὺ (D : Ã G)
    (K : Ó D) (L : Â G)
    (d : L ≤ K.Á)
    [ῥ K.Á L] :
    D.ò K L d
        (D.ϒ K L d) = 1 := by
  apply Ϯ
  calc
    (Ý (1 : ú)) ^
        D.ò K L d
          (D.ϒ K L d) =
      D.ą K L d
        (D.ϒ K L d).1 :=
      (D.ı K L d
        (D.ϒ K L d)).symm
    _ = Ý (1 : ú) := by
      rw [← D.ἴ]
      exact Ῡ
        (D.š K L d
          (Ý (1 : ú)))
    _ = (Ý (1 : ú)) ^ (1 : ℕ) := by simp
end Ã
end
section ἄ
variable {G : Type u} [ē G] [Í G]
namespace Ã
def ĝ
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L] :
    D.á K L j := by
  let φ : K.Á.1 := Ὺ
    (D.Ŝ K
      (Ý (1 : ú)))
  have c : D.ô K φ =
      Ý (1 : ú) :=
    Ῡ
      (D.Ŝ K
        (Ý (1 : ú)))
  refine ⟨Α φ, 1, Nat.zero_lt_one, ?_⟩
  rw [D.ἓ K L j φ, c, pow_one]
@[simp]
lemma ΰw
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (d : L ≤ K.Á)
    [f : ῥ K.Á L] :
    D.ò K L d
      (D.ĝ K L d) = 1 := by
  apply Ϯ
  calc
    (Ý (1 : ú)) ^
        D.ò K L d
          (D.ĝ K L d) =
      D.ą K L d
        (D.ĝ K L d).1 :=
      (D.ı K L d
        (D.ĝ K L d)).symm
    _ = Ý (1 : ú) := Ῡ
        (D.Ŝ K
          (Ý (1 : ú)))
    _ = (Ý (1 : ú)) ^ 1 := (pow_one _).symm
def ἄ
    (D : Ã G) (K : Ó D)
    (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L] :
    ῤ K.Á L :=
  D.ī K L b
    (D.ĝ K L b)
end Ã
end ἄ
section Ὺa
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
namespace Ò
lemma ῥf
    (v : Ò D A) (n : ℕ) (hn : 0 < n)
    (z : v.ù) :
    v.Ἃ n hn z = 0 ↔ ∃ w : v.ù, z = n • w := by
  constructor
  · intro k
    have d :
        (ᾃ (Ἱ v.ù n)) z = 0 := by
      apply (v.ἤ n hn).injective
      change v.Ἃ n hn z = v.Ἃ n hn 0
      rw [k, map_zero]
    obtain ⟨w, B⟩ :=
      (Ψ z).1 d
    exact ⟨w, B.symm⟩
  · rintro ⟨w, rfl⟩
    have d :
        (ᾃ (Ἱ v.ù n)) (n • w) = 0 := by
      apply (Ψ _).2
      exact ⟨w, rfl⟩
    change (v.ἤ n hn)
        ((ᾃ (Ἱ v.ù n)) (n • w)) = 0
    rw [d, map_zero]
def ὗ
    (v : Ò D A) (K : Ü G)
    (L : Â G)
    (a : L ≤ K.Á)
    [ῦ K.Á L] :
    Å A K.Á →+
      ϟ ((æ.ĳ L K a).Þ : ℕ) :=
  (v.Ἃ
      ((æ.ĳ L K a).Þ : ℕ)
      (æ.ĳ L K a).Þ.2).comp
    (v.é K)
lemma ᾀ
    (v : Ò D A)
    (K : Ü G) (L : Â G)
    (u : L ≤ K.Á)
    [ῦ K.Á L]
    (q :
      (Ã.Ù.mk L K.Á u).Ą D) :
    Ň A K.Á L u ≤
      (v.ὗ K L u).ker := by
  rintro _ ⟨a, rfl⟩
  let E := æ.ĳ L K u
  let n := (E.Þ : ℕ)
  have B : E.Ą D := q
  have j := v.ŏ E a
  change (E.È D : ℕ) • _ = _ at j
  rw [E.Į D B] at j
  have z : v.é K (Ì A K.Á L u a) =
      n • v.é E.Á a := by
    apply è
    exact j.symm
  change v.Ἃ n E.Þ.2
      (v.é K (Ì A K.Á L u a)) = 0
  rw [z]
  exact (v.ῥf n E.Þ.2 _).2
    ⟨v.é E.Á a, rfl⟩
def ϑ
    (v : Ò D A)
    (K : Ü G) (L : Â G)
    (c : L ≤ K.Á)
    [ῦ K.Á L]
    (b :
      (Ã.Ù.mk L K.Á c).Ą D) :
    ã A K.Á L c →+
      ϟ ((æ.ĳ L K c).Þ : ℕ) :=
  ὖ A K.Á L c
    (v.ὗ K L c)
    (v.ᾀ K L c b)
@[simp]
lemma ᾉ
    (v : Ò D A)
    (K : Ü G) (L : Â G)
    (c : L ≤ K.Á)
    [ῦ K.Á L]
    (b :
      (Ã.Ù.mk L K.Á c).Ą D)
    (a : Å A K.Á) :
    v.ϑ K L c b
        (ĉ A K.Á L c a) =
      v.ὗ K L c a :=
  rfl
lemma Ᾱ
    (v : Ò D A)
    (K : Ü G) (L : Â G)
    (B : L ≤ K.Á)
    [ῦ K.Á L]
    (q :
      (Ã.Ù.mk L K.Á B).Ą D) :
    Δ
      (v.ϑ K L B q) := by
  intro z
  let E := æ.ĳ L K B
  let n := (E.Þ : ℕ)
  obtain ⟨c, H⟩ :=
    v.ῥs n E.Þ.2 z
  obtain ⟨a, C⟩ := v.Ŵ K c
  refine ⟨ĉ A K.Á L B a, ?_⟩
  rw [v.ᾉ]
  change v.Ἃ n E.Þ.2
      (v.é K a) = z
  rw [C]
  exact H
lemma ῖ
    (v : Ò D A) (W : Ĩ D v)
    (K : Ü G) (L : Â G)
    (H : L ≤ K.Á)
    [O : ῥ K.Á L]
    [P : ῦ K.Á L]
    (B :
      (Ã.Ù.mk L K.Á H).Ą D) :
    Ε
      (v.ϑ K L H B) := by
  let E := æ.ĳ L K H
  let n := (E.Þ : ℕ)
  have δ : E.Ą D := B
  have S : ∀ q : ã A K.Á L H,
      v.ϑ K L H B q = 0 → q = 0 := by
    intro q
    obtain ⟨a,rfl⟩ := ϵ A K.Á L H q
    intro α
    change v.ὗ K L H a = 0 at α
    change v.Ἃ n E.Þ.2
        (v.é K a) = 0 at α
    obtain ⟨z, γ⟩ :=
      (v.ῥf n E.Þ.2
        (v.é K a)).1 α
    obtain ⟨b, η⟩ := v.Ŵ E.Á z
    let J :=
      Ì A K.Á L H b
    have M := v.ŏ E b
    change (E.È D : ℕ) • _ = _ at M
    rw [E.Į D δ] at M
    have V : v.é K J = n • z := by
      apply è
      calc
        ((v.é K J : v.ù) : ú) =
            n • ((v.é E.Á b : v.ù) : ú) := M.symm
        _ = n • ((z : v.ù) : ú) := by rw [η]
        _ = (((n • z : v.ù)) : ú) := rfl
    let u : v.ł K :=
      ⟨a - J, by
        rw [v.ź, map_sub, γ, V, sub_self]⟩
    let Y := K.ç D
    let : ῥ Y.Á L := O
    let : ῦ Y.Á L := P
    obtain ⟨g, ζ⟩ :=
      D.ΰk
        Y L H B
    let : ὲ
        (ῤ K.Á L) :=
      ö _
    let Q : Ě D K :=
      { Á := L
        Ä := H
        İ := O
        ě := P
        ἑ := g
        ἡ := ζ
        Ὺr := B }
    have X :=
      W K Q
    obtain ⟨ε, j⟩ :=
      v.ᾈ
        Q.ż Q.İ
          Q.ὅ
          g ζ X.1 u
    change v.ł E.Á at ε
    change Ì A K.Á L H ε.1 = u.1 at j
    apply (ś A K.Á L H a).2
    refine ⟨b + ε.1, ?_⟩
    rw [map_add, j]
    exact add_sub_cancel _ _
  intro x y β
  apply sub_eq_zero.mp
  apply S
  rw [map_sub, β, sub_self]
def Ὑ
    (v : Ò D A) (p : Ĩ D v)
    (K : Ü G) (L : Â G)
    (g : L ≤ K.Á)
    [s : ῥ K.Á L]
    [ῦ K.Á L]
    (b :
      (Ã.Ù.mk L K.Á g).Ą D) :
    ã A K.Á L g ≃+
      ϟ ((æ.ĳ L K g).Þ : ℕ) :=
  AddEquiv.ofBijective
    (v.ϑ K L g b)
    ⟨v.ῖ p K L g
        b,
      v.Ᾱ K L g b⟩
lemma Ῠy
    (v : Ò D A)
    (K : Ü G) (L : Â G)
    (j : L ≤ K.Á)
    [ῦ K.Á L]
    (F :
      (Ã.Ù.mk L K.Á j).Ą D)
    (π : Å A K.Á) (Y : v.ĸ K π) :
    addOrderOf
      (ĉ A K.Á L j π) =
      ((æ.ĳ L K j).Þ : ℕ) := by
  let E := æ.ĳ L K j
  let n := (E.Þ : ℕ)
  have T : E.Ą D := F
  let g :=
    ĉ A K.Á L j π
  have hn := E.Þ.2
  have V : n • g = 0 := by
    rw [← ῦh]
    apply (ś A K.Á L j _).2
    refine ⟨Ï A K.Á L j π, ?_⟩
    have I :=
      ϯ A E.Ö π
    change Ì A K.Á L j
        (Ï A K.Á L j π) = n • π at I
    exact I
  have R : ∀ m : ℕ, m • g = 0 → n ∣ m := by
    intro m X
    have hm' :
        ĉ A K.Á L j (m • π) = 0 := by
      simpa [g] using X
    have J := (ś A K.Á L j _).1 hm'
    obtain ⟨b, W⟩ := J
    have B := v.ŏ E b
    change (E.È D : ℕ) • _ = _ at B
    rw [E.Į D T] at B
    have Q :
        n • ((v.é E.Á b : v.ù) : ú) =
          m • (1 : ú) := by
      calc
        n • ((v.é E.Á b : v.ù) : ú) =
            ((v.é K (Ì A K.Á L j b) :
              v.ù) : ú) := B
        _ = ((v.é K (m • π) : v.ù) : ú) := by
          rw [W]
        _ = m • ((v.é K π : v.ù) : ú) := ď Ÿ (map_nsmul (v.é K) m π)
        _ = m • (1 : ú) := by rw [Y, v.Ύg]
    have S := ď (fun z : ú ↦ Ć n hn z) Q
    have H : Ć n hn (1 : ú) = 1 := rfl
    have hred' :
        n • Ć n hn
            ((v.é E.Á b : v.ù) : ú) =
          m • (1 : ϟ n) := by
      simpa only [map_nsmul, H] using S
    have P : (m : ϟ n) = 0 := by
      have hmzero' : m • (1 : ϟ n) = 0 := by
        rw [← hred']
        simp [nsmul_eq_mul]
      simpa using hmzero'
    exact (ZMod.natCast_eq_zero_iff m n).1 P
  apply Nat.dvd_antisymm
  · exact (addOrderOf_dvd_iff_nsmul_eq_zero).2 V
  · exact R (addOrderOf g) (addOrderOf_nsmul_eq_zero g)
lemma ῧc
    (v : Ò D A) (C : Ĩ D v)
    (K : Ü G) (L : Â G)
    (B : L ≤ K.Á)
    [H : ῥ K.Á L]
    [ῦ K.Á L]
    (j :
      (Ã.Ù.mk L K.Á B).Ą D)
    (π : Å A K.Á) (F : v.ĸ K π) :
    AddSubgroup.zmultiples
      (ĉ A K.Á L B π) = ⊤ := by
  let e := v.Ὑ C K L B j
  let E := æ.ĳ L K B
  let : NeZero (E.Þ : ℕ) :=
    ⟨E.Þ.2.ne'⟩
  let : Ë (ã A K.Á L B) :=
    Ν (ϟ (E.Þ : ℕ)) (by
      simpa [E] using e.symm.toEquiv)
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples,
    v.Ῠy K L B j π F]
  exact ((ῲ e.toEquiv).trans (Nat.card_zmod _)).symm
end Ò
end Ὺa
section Ῡd
variable {G : Type u} [ē G] [Í G]
namespace Ã
def ὔ (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (q : ῤ K.Á L) :
    D.á K L b :=
  Ὺ (D.Ἰ K L b q)
@[simp]
lemma Ὁ (D : Ã G)
    (K : Ó D) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (q : ῤ K.Á L) :
    D.ī K L b
      (D.ὔ K L b q) = q :=
  Ῡ (D.Ἰ K L b q)
lemma ἣ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [s : ῥ K.Á L]
    (q :
      (Ã.Ù.mk L K.Á j).Ą D) :
    (Ã.Ù.mk
      (D.Ø K L j
        (D.ĝ K L j)) K.Á
      (D.ó K L j
        (D.ĝ K L j))).Ą D := by
  let σ := D.ĝ K L j
  let S := D.Ø K L j σ
  let z :=
    D.ó K L j σ
  rw [(Ã.Ù.mk S K.Á z).ů D]
  intro g B
  have A :=
    ((Ã.Ù.mk L K.Á j).ů D).1
      q B
  exact D.ὦ K L j σ
    ⟨A, B.2⟩
lemma ῤe
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D) (L : Â G)
    (j : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (z :
      (Ã.Ù.mk L K.Á j).Ą D) :
    let σ := D.ĝ K L j
    let S := D.Ø K L j σ
    let A := D.ó K L j σ
    let :=
      D.û K L j σ
    ((Ã.ß.ĳ S K.Á A).Þ : ℕ) = 1 := by
  let σ := D.ĝ K L j
  let S := D.Ø K L j σ
  let A :=
    D.ó K L j σ
  let :=
    D.û K L j σ
  let E :=
    Ã.ß.ĳ S K.Á A
  have q :=
    D.ἣ
      K L j z
  calc
    (E.Þ : ℕ) = (E.È D : ℕ) := by
      symm
      exact E.Į D (by
        simpa [E, Ã.ß.ĳ] using q)
    _ = D.ò K L j σ :=
      D.ϧ K L j σ
    _ = 1 := D.ΰw K L j
end Ã
end Ῡd
section ῡ
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
namespace Ò
lemma ῦr
    (v : Ò D A)
    [Æ G] [ð G] [Ğ G]
    (K : Ü G) (L : Â G)
    (j : L ≤ K.Á)
    [F : ῥ K.Á L]
    [ῦ K.Á L]
    (z :
      (Ã.Ù.mk L K.Á j).Ą D) :
    let H := K.ç D
    let B : ῥ H.Á L := by
      simpa using F
    let σ := D.ĝ H L j
    let S := D.Ø H L j σ
    let q := D.ó H L j σ
    let :=
      D.û H L j σ
    Ì A K.Á S q
        (Ï A K.Á S q (v.Ĥ K)) =
      v.Ĥ K := by
  let H := K.ç D
  let B : ῥ H.Á L := by
    simpa using F
  let σ := D.ĝ H L j
  let :=
    D.û H L j σ
  let S := D.Ø H L j σ
  let q :=
    D.ó H L j σ
  let E :=
    Ã.ß.ĳ S K.Á q
  calc
    Ì A K.Á S q
        (Ï A K.Á S q (v.Ĥ K)) =
        (E.Þ : ℕ) • v.Ĥ K := by
      have J :=
        ϯ A E (v.Ĥ K)
      change Ì A K.Á S q
          (Ï A K.Á S q (v.Ĥ K)) =
        (E.Þ : ℕ) • v.Ĥ K at J
      exact J
    _ = 1 • v.Ĥ K := by
      rw [show (E.Þ : ℕ) = 1 by
        have C :=
          D.ῤe
            H L j z
        change (E.Þ : ℕ) = 1 at C
        exact C]
    _ = v.Ĥ K := one_nsmul _
lemma Ί
    (v : Ò D A)
    [Æ G] [ð G] [Ğ G]
    (K : Ü G) (L : Â G)
    (j : L ≤ K.Á)
    [C : ῥ K.Á L]
    [ῦ K.Á L]
    (w :
      (Ã.Ù.mk L K.Á j).Ą D) :
    let H := K.ç D
    let B : ῥ H.Á L := by
      simpa using C
    let σ := D.ĝ H L j
    let S := D.Ø H L j σ
    let M := D.ó H L j σ
    let :=
      D.û H L j σ
    let :=
      D.Ĭ K L j σ
    let F : Ü G := ⟨S, ἃ⟩
    v.ĸ F
      (Ï A K.Á S M (v.Ĥ K)) := by
  let H := K.ç D
  let B : ῥ H.Á L := by
    simpa using C
  let σ := D.ĝ H L j
  let S := D.Ø H L j σ
  let M :=
    D.ó H L j σ
  let J :=
    D.û H L j σ
  let z :=
    D.Ĭ K L j σ
  let F : Ü G := ⟨S, z⟩
  let P : æ G :=
    { Á := F
      Ê := K
      Ä := M
      ă := J }
  have O : P.Ą D := by
    have q :=
      D.ἣ H L j w
    change P.Ą D at q
    exact q
  exact v.ῧf P O
    (v.Ĥ K) (v.Ŷ K)
lemma ᾢ
    (v : Ò D A) (I : Ĩ D v)
    [Æ G] [ð G] [Ğ G]
    (K : Ü G) (L : Â G)
    (B : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (C :
      (Ã.Ù.mk L K.Á B).Ą D)
    (f : ὢ
      (ῤ K.Á L) →+
      ã A K.Á L B)
    (hf : f (ἀ (D.ἄ
        (K.ç D) L B)) =
      ĉ A K.Á L B (v.Ĥ K)) :
    Ϝ f := by
  let e := v.Ὑ
    I K L B C
  let E :=
    æ.ĳ L K B
  let : NeZero (E.Þ : ℕ) := ⟨E.Þ.2.ne'⟩
  let : Ë (ã A K.Á L B) :=
    Finite.of_equiv (ϟ (E.Þ : ℕ)) e.symm
  have J : Function.Surjective f := by
    rw [← AddMonoidHom.range_eq_top]
    apply top_unique
    rw [← v.ῧc I K L B
      C (v.Ĥ K) (v.Ŷ K)]
    rw [AddSubgroup.zmultiples_le]
    exact ⟨ἀ (D.ἄ
      (K.ç D) L B), hf⟩
  apply (Ύ f).2
  refine ⟨J, ?_⟩
  calc
    ģ (ὢ
        (ῤ K.Á L)) =
        ģ
          (ῤ K.Á L) :=
      ῲ Additive.toMul
    _ = (ΰ K.Á L).index :=
      (Ρ _).symm
    _ = (E.Þ : ℕ) := E.Ö.Ţ
    _ = ģ (ϟ (E.Þ : ℕ)) :=
      (Nat.card_zmod _).symm
    _ = ģ (ã A K.Á L B) :=
      (ῲ e.toEquiv).symm
def ΰf
    (v : Ò D A) (p : Ĩ D v)
    [Æ G] [ð G] [Ğ G]
    (K : Ü G) (L : Â G)
    (b : L ≤ K.Á)
    [s : ῥ K.Á L]
    [ῦ K.Á L]
    (g :
      (Ã.Ù.mk L K.Á b).Ą D)
    (f : ὢ
      (ῤ K.Á L) →+
      ã A K.Á L b)
    (hf : f (ἀ (D.ἄ
        (K.ç D) L b)) =
      ĉ A K.Á L b (v.Ĥ K)) :
    ὢ (ῤ K.Á L) ≃+
      ã A K.Á L b :=
  AddEquiv.ofBijective f
    (v.ᾢ p
      K L b g f hf)
end Ò
end ῡ
section ῒ
variable {G : Type u} [ē G] [Í G]
def ŝ
    (K A L z : Â G)
    (_ : L ≤ K)
    (_ : z.1 ≤ A.1)
    (s : A.1 ≤ K.1)
    (B : z.1 ≤ L.1)
    [ῥ K L]
    [ῥ A z] :
    (ῤ A z) →*
      (ῤ K L) := by
  apply ῴ
    (ΰ A z)
    (ΰ K L)
    (ĥ s)
  intro C q
  change C.1 ∈ z.1 at q
  exact B q
namespace Ã
def ž
    (D : Ã G) [Æ G]
    (K A L z : Â G)
    (v : L ≤ K)
    (j : z.1 ≤ A.1)
    (q : A.1 ≤ K.1)
    (B : z.1 ≤ L.1)
    [ῥ K L]
    [ῥ A z] :
    (A.1 ⧸ D.Ô A z j) →*
      (K.1 ⧸ D.Ô K L v) := by
  apply ῴ
    (D.Ô A z j)
    (D.Ô K L v)
    (ĥ q)
  rintro k' ⟨hk'L', hk'I⟩
  constructor
  · change k'.1 ∈ z.1 at hk'L'
    exact B hk'L'
  · exact hk'I
def ᾨ
    (D : Ã G) [Æ G]
    (K B L E : Â G)
    (z : L ≤ K)
    (j : E.1 ≤ B.1)
    (q : B.1 ≤ K.1)
    (I : E.1 ≤ L.1)
    [ῥ K L]
    [ῥ B E] :
    (B.1 ⧸ D.Ô B E j) →ₜ*
      (K.1 ⧸ D.Ô K L z) where
  toMonoidHom := D.ž
    K B L E z j q I
  continuous_toFun := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
lemma Ἵ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L v : Â G)
    (p : L.1 ≤ E.Ê.1)
    (j : v.1 ≤ E.Á.1)
    (w : v.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [s : ῥ E.Á.Á v]
    (q : E.Á.1 ⧸
      D.Ô E.Á.Á v j) :
    (D.ą E.Ê L p
      (D.ž
        E.Ê.Á E.Á.Á L v
        p j E.Ä w q)).toAdd =
      (E.È : ℕ) •
        (D.ą E.Á v j q).toAdd := by
  refine Quotient.inductionOn' q ?_
  intro z
  exact D.ᾊ E z
def Ģ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L k : Â G)
    (q : L.1 ≤ E.Ê.1)
    (j : k.1 ≤ E.Á.1)
    (v : k.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á k]
    (σ : D.á E.Á k j) :
    D.á E.Ê L q := by
  let f := (E.È : ℕ)
  let n := D.ò E.Á k j σ
  refine ⟨D.ž
      E.Ê.Á E.Á.Á L k q j E.Ä v σ.1,
    f * n, Nat.mul_pos E.È.2
      (D.ń E.Á k j σ), ?_⟩
  apply ĵ
  rw [D.Ἵ E L k
    q j v σ.1]
  rw [D.ı E.Á k j σ]
  change f • (n • (1 : ú)) = (f * n) • (1 : ú)
  rw [smul_smul]
@[simp]
lemma Ὄ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L j : Â G)
    (f : L.1 ≤ E.Ê.1)
    (c : j.1 ≤ E.Á.1)
    (d : j.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á j]
    (σ : D.á E.Á j c) :
    (D.Ģ
      E L j f c d σ).1 =
      D.ž
        E.Ê.Á E.Á.Á L j f c E.Ä d σ.1 := by
  simp [Ģ]
@[simp]
lemma ᾩ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L q : Â G)
    (j : L.1 ≤ E.Ê.1)
    (d : q.1 ≤ E.Á.1)
    (k : q.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á q]
    (σ : D.á E.Á q d) :
    D.ò E.Ê L j
        (D.Ģ
          E L q j d k σ) =
      (E.È : ℕ) *
        D.ò E.Á q d σ := by
  apply Ϯ
  let f := (E.È : ℕ)
  let n := D.ò E.Á q d σ
  calc
    (Ý (1 : ú)) ^
        D.ò E.Ê L j
          (D.Ģ
            E L q j d k σ) =
      D.ą E.Ê L j
        (D.Ģ
          E L q j d k σ).1 :=
      (D.ı E.Ê L j _).symm
    _ = (Ý (1 : ú)) ^ (f * n) := by
      apply ĵ
      rw [D.Ὄ]
      rw [D.Ἵ E L q
        j d k σ.1]
      rw [D.ı
        E.Á q d σ]
      change f • (n • (1 : ú)) = (f * n) • (1 : ú)
      rw [smul_smul]
    _ = (Ý (1 : ú)) ^
        ((E.È : ℕ) *
          D.ò E.Á q d σ) := by rfl
lemma ᾍ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L s : Â G)
    (p : L.1 ≤ E.Ê.1)
    (j : s.1 ≤ E.Á.1)
    (q : s.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á s]
    (σ : D.á E.Á s j) :
    ŝ
        E.Ê.Á E.Á.Á L s p j E.Ä q
        (D.ī E.Á s j σ) =
      D.ī E.Ê L p
        (D.Ģ
          E L s p j q σ) := by
  change ŝ
      E.Ê.Á E.Á.Á L s p j E.Ä q
      (D.Ŕ E.Á.Á s j σ.1) =
    D.Ŕ E.Ê.Á L p
      (D.Ģ
        E L s p j q σ).1
  rw [D.Ὄ]
  refine Quotient.inductionOn' σ.1 ?_
  intro x
  rfl
lemma Ϲ
    (D : Ã G) [Æ G]
    (E : Ã.Đ D)
    (L w : Â G)
    (j : L.1 ≤ E.Ê.1)
    (d : w.1 ≤ E.Á.1)
    (q : w.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á w]
    (σ : D.á E.Á w d) :
    (D.Ø E.Á w d σ).1 ≤
      (D.Ø E.Ê L j
        (D.Ģ
          E L w j d q σ)).1 := by
  rintro g ⟨k', hk', rfl⟩
  let k := ĥ E.Ä k'
  refine ⟨k, ?_, rfl⟩
  change Α k' ∈
    (D.Ĝ E.Á w d σ).1 at hk'
  have z := ϩ
    (D.ᾨ
      E.Ê.Á E.Á.Á L w j d E.Ä q) σ.1 (by
        simpa [Ã.Ĝ] using hk')
  let f := D.ž
    E.Ê.Á E.Á.Á L w j d E.Ä q
  change f (Α k') ∈
    (ć ({f σ.1} : Set _) : Ú _) at z
  simp [Ã.Ĝ]
  exact z
lemma ὠ
    (D : Ã G) [Æ G] [ð G] [Ğ G]
    (E : Ã.Đ D)
    (L B : Â G)
    (q : L.1 ≤ E.Ê.1)
    (j : B.1 ≤ E.Á.1)
    (J : B.1 ≤ L.1)
    [ῥ E.Ê.Á L]
    [ῥ E.Á.Á B]
    [Ë
      (E.Ê.1 ⧸ ΰ E.Ê.Á L)]
    [Ë
      (E.Á.1 ⧸ ΰ E.Á.Á B)]
    (σ : D.á E.Á B j) :
    (Ã.Ù.mk
      (D.Ø E.Á B j σ)
      (D.Ø E.Ê L q
        (D.Ģ
          E L B q j J σ))
      (D.Ϲ
        E L B q j J σ)).Û D := by
  let τ := D.Ģ
    E L B q j J σ
  let S' := D.Ø E.Á B j σ
  let I := D.Ϲ
    E L B q j J σ
  let R := D.Ἠ E.Ê L q τ
  let FS' := D.Ἠ E.Á B j σ
  have A : (R.È : ℕ) = (FS'.È : ℕ) := by
    calc
      (R.È : ℕ) =
          D.ò E.Ê L q τ *
            (E.Ê.È : ℕ) :=
        D.Ἶ E.Ê L q τ
      _ = ((E.È : ℕ) *
            D.ò E.Á B j σ) *
          (E.Ê.È : ℕ) := by
        rw [D.ᾩ]
      _ = D.ò E.Á B j σ *
          ((E.È : ℕ) * (E.Ê.È : ℕ)) := by
        ac_rfl
      _ = D.ò E.Á B j σ *
          (E.Á.È : ℕ) := by
        rw [E.ϋ D]
      _ = (FS'.È : ℕ) :=
        (D.Ἶ E.Á B j σ).symm
  let hS'K' := D.ó E.Á B j σ
  let O := D.ó E.Ê L q τ
  let :=
    D.û E.Á B j σ
  let :=
    D.û E.Ê L q τ
  let :=
    ŭ E.Ê.Á E.Á.Á S' hS'K' E.Ä
  let C :=
    Ā.ᾯ
      (I.trans O) O I
  let z : Ã.Đ D :=
    { Á := FS'
      Ê := R
      Ä := I
      ă := C }
  have H : (z.È : ℕ) = 1 := by
    change (z.Ê.È : ℕ) =
      (z.Á.È : ℕ) at A
    have Q := z.ϋ D
    rw [← A] at Q
    have T : 0 < (z.Ê.È : ℕ) :=
      z.Ê.È.2
    nlinarith
  exact z.Ö.Ἦ
    D H
end Ã
lemma ᾧ
    (K d f : Â G)
    (c : d.1 ≤ K.1)
    (b : f.1 ≤ d.1)
    [ῦ K d]
    [ῦ d f] :
    ῦ K f :=
  ŭ K d f b c
end ῒ
section Representation
variable {G : Type} [ē G] [Í G]
def Ř
    (A : Rep ℤ G) (K C L z : Â G)
    (u : L ≤ K)
    (j : z.1 ≤ C.1)
    (q : C.1 ≤ K.1)
    (k : z.1 ≤ L.1)
    [B : ῦ K L]
    [v : ῦ C z]
    [x : ῦ K C] :
    ã A C z j →+
      ã A K L u := by
  let D :=
    ᾧ K C z q j
  let w :=
    Ā.ᾯ
      (k.trans u) u k
  let f :=
    (ὤ A K L u).comp (Ì A K C q)
  apply ὖ A C z j f
  rintro _ ⟨a, rfl⟩
  let TLL' : Ã.Ϙ G :=
    { top := z
      Ὤ := L
      Ê := K
      ŧ := k
      Ş := u
      ἅ := w
      ϰ := B }
  let TKK' : Ã.Ϙ G :=
    { top := z
      Ὤ := C
      Ê := K
      ŧ := j
      Ş := q
      ἅ := v
      ϰ := x }
  apply (ś A K L u _).2
  refine ⟨Ì A L z k a, ?_⟩
  calc
    Ì A K L u (Ì A L z k a) =
        Ì A K z (k.trans u) a :=
      TLL'.Ἐ A a
    _ = Ì A K z (j.trans q) a := by
      congr 2
    _ = Ì A K C q (Ì A C z j a) :=
      (TKK'.Ἐ A a).symm
@[simp]
lemma ϱ
    (A : Rep ℤ G) (K g L q : Â G)
    (k : L ≤ K)
    (c : q.1 ≤ g.1)
    (d : g.1 ≤ K.1)
    (u : q.1 ≤ L.1)
    [ῦ K L]
    [ῦ g q]
    [ῦ K g]
    (a : Å A g) :
    Ř A K g L q k c d u
        (ĉ A g q c a) =
      ĉ A K L k (Ì A K g d a) :=
  by
    simp [Ř]
    rfl
lemma ῥn
    (A : Rep ℤ G)
    (K B L M S x : Â G)
    (F : L ≤ K)
    (z : M.1 ≤ B.1)
    (j : B.1 ≤ K.1)
    (J : M.1 ≤ L.1)
    (D : S.1 ≤ K.1)
    (d : x.1 ≤ B.1)
    (q : x.1 ≤ S.1)
    [ῦ K L]
    [ῦ B M]
    [v : ῦ K B]
    [C : ῦ K S]
    [k : ῦ B x]
    [u : ῦ S x]
    (π : Å A x) :
    Ř A K B L M F z j J
        (ĉ A B M z
          (Ì A B x d π)) =
      ĉ A K L F
        (Ì A K S D (Ì A S x q π)) := by
  let H :=
    ᾧ K B x j d
  let TKK' : Ã.Ϙ G :=
    { top := x
      Ὤ := B
      Ê := K
      ŧ := d
      Ş := j
      ἅ := k
      ϰ := v }
  let TSS' : Ã.Ϙ G :=
    { top := x
      Ὤ := S
      Ê := K
      ŧ := q
      Ş := D
      ἅ := u
      ϰ := C }
  rw [ϱ]
  apply ď (ĉ A K L F)
  calc
    Ì A K B j (Ì A B x d π) =
        Ì A K x (d.trans j) π :=
      TKK'.Ἐ A π
    _ = Ì A K x (q.trans D) π := by
      congr 2
    _ = Ì A K S D (Ì A S x q π) :=
      (TSS'.Ἐ A π).symm
end Representation
section
open MulAction
section ῧx
variable {G : Type u} [ē G] [Í G]
lemma Ē
    (K q L : Â G)
    (_ : L.1 ≤ q.1)
    (i : q.1 ≤ K.1)
    [hLnormal : ῥ K L] :
    ῥ q L := by
  have j : ΰ q L =
      (ΰ K L).comap
        (ĥ i) := by
    ext k'
    rw [Subgroup.mem_comap, À,
      À]
    rfl
  rw [ῥ, j]
  exact hLnormal.comap (ĥ i)
end ῧx
end
section
open MulAction
section ῒ
variable {G : Type u} [ē G] [Í G]
def ἢ
    (K i L : Â G)
    (b : L.1 ≤ i.1)
    (c : i.1 ≤ K.1)
    [ῥ K L]
    [ῥ i L] :
    (ῤ i L) →*
      (ῤ K L) :=
  ŝ K i L L (b.trans c) b
    c le_rfl
end ῒ
end
section
variable {G : Type} [ē G] [Í G]
def â
    (A : Rep ℤ G) (K L : Â G)
    (k : L ≤ K)
    (j : ῥ K L) :
    (ë A K L k j).V ≃+
      Å A L where
  toFun x := ⟨x.1, by
    intro l
    exact x.2 ⟨⟨l.1, k l.2⟩, l.2⟩⟩
  invFun a := ⟨a.1, by
    intro s
    let l : L.1 := ⟨s.1.1, s.2⟩
    exact a.2 l⟩
  left_inv x := by
    apply è
    rfl
  right_inv a := by
    apply è
    rfl
  map_add' _ _ := by
    apply è
    rfl
lemma ę
    (A : Rep ℤ G) (K L : Â G)
    (j : L ≤ K)
    (g : ῥ K L)
    (q : ῤ K L)
    (a : (ë A K L j g).V) :
    ((ë A K L j g).ρ q a).1 =
      Ñ A K L j
        (â A K L j g a) q := by
  let := g
  refine Quotient.inductionOn' q ?_
  intro k
  rw [Ħ]
  rfl
lemma Ł
    (A : Rep ℤ G) (K L : Â G)
    (k : L ≤ K)
    (j : ῥ K L)
    [ῦ K L]
    (a : (ë A K L k j).V) :
    letI := j
    letI := ö
      (ῤ K L)
    ((ë A K L k j).norm.hom a).1 =
      ((Ì A K L k
        (â A K L k j a) :
          Å A K) : A.V) := by
  let := j
  let := ö
    (ῤ K L)
  rw [Ϛ]
  simp
  let M := ë A K L k j
  let : Module ℤ M.V := M.hV2
  change ((∑ q, M.ρ q) a).1 =
    ∑ q, Ñ A K L k
      (â A K L k j a) q
  rw [LinearMap.sum_apply]
  let v :
      (ë A K L k j).V →+ A.V :=
    { toFun := fun x ↦ x.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change v (∑ q, M.ρ q a) =
    ∑ q, Ñ A K L k
      (â A K L k j a) q
  rw [map_sum]
  apply Τ rfl
  intro q _
  exact ę A K L k j q a
end
section
variable {G : Type} [ē G] [Í G]
def Ἄ
    (A : Rep ℤ G)
    (K L : Â G) (B : L ≤ K)
    (j : ῥ K L)
    (E : ῦ K L)
    (g : ῤ K L)
    (α : ∀ x, x ∈ Β g) :
    letI := j
    letI := E
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g α
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L B j
    let T := č M g
    Å A K ≃+
      T.moduleCatLeftHomologyData.K := by
  letI := j
  letI := E
  letI := ö
    (ῤ K L)
  letI : Ζ (ῤ K L) :=
    Ġ g α
  letI : Ź (ῤ K L) :=
    ļ
  let M := ë A K L B j
  let T := č M g
  let P : Å A K →
      T.moduleCatLeftHomologyData.K := fun a ↦ by
    let Y := Ï A K L B a
    let W :=
      (â A K L B j).symm Y
    refine ⟨W, sub_eq_zero.mpr ?_⟩
    refine Quotient.inductionOn' g ?_
    intro k
    exact è (a.2 k)
  let J : T.moduleCatLeftHomologyData.K →
      Å A K := fun x ↦ by
    let W := x.1
    let Y :=
      â A K L B j W
    have X := x.2
    have β : M.ρ g W = W := sub_eq_zero.mp X
    have Z : ∀ q, M.ρ q W = W := by
      let := M.hV2
      exact (Representation.mem_invariants_iff_of_forall_mem_zpowers
        M.ρ g α W).2 β
    refine ⟨Y.1, ?_⟩
    intro k
    have γ := Z
      ((ñ (ΰ K L)) k)
    have U := ę
      A K L B j
      ((ñ (ΰ K L)) k) W
    have haction' :
        (M.ρ ((ñ
          (ΰ K L)) k) W).1 =
          A.ρ k.1 Y.1 := by
      exact U.trans (Ħ A K L B Y k)
    exact haction'.symm.trans ((ď Ÿ γ).trans rfl)
  exact
    { toFun := P
      invFun := J
      left_inv := by
        intro a
        apply è
        rfl
      right_inv := by
        intro x
        apply è
        rfl
      map_add' := by
        intro a b
        apply è
        apply è
        rfl }
def Ἲ
    (A : Rep ℤ G)
    (K L : Â G) (k : L ≤ K)
    (j : ῥ K L)
    (q : ῦ K L)
    (g : ῤ K L)
    (v : ∀ x, x ∈ Β g) :
    letI := j
    letI := q
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g v
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L k j
    let T := č M g
    Å A K →+
      T.moduleCatLeftHomologyData.H := by
  letI := j
  letI := q
  letI := ö
    (ῤ K L)
  letI : Ζ (ῤ K L) :=
    Ġ g v
  letI : Ź (ῤ K L) :=
    ļ
  let M := ë A K L k j
  let T := č M g
  let e := Ἄ A K L k j q g v
  exact
    { toFun := fun a ↦ T.moduleCatLeftHomologyData.π (e a)
      map_zero' := by simp
      map_add' := by
        intro a b
        simp }
@[simp]
lemma ᾆ
    (A : Rep ℤ G)
    (K L : Â G) (q : L ≤ K)
    (j : ῥ K L)
    (k : ῦ K L)
    (g : ῤ K L)
    (v : ∀ x, x ∈ Β g)
    (a : Å A K) :
    letI := j
    letI := k
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g v
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L q j
    let T := č M g
    Ἲ A K L q j k g v a =
      T.moduleCatLeftHomologyData.π
        (Ἄ A K L q j k g v a) := by
  rfl
lemma ῥg
    (A : Rep ℤ G)
    (K L : Â G) (k : L ≤ K)
    (j : ῥ K L)
    (q : ῦ K L)
    (g : ῤ K L)
    (v : ∀ x, x ∈ Β g)
    (a : Å A L) :
    letI := j
    letI := q
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g v
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L k j
    let T := č M g
    Ἄ A K L k j q g v
        (Ì A K L k a) =
      T.moduleCatToCycles
        ((â A K L k j).symm a) := by
  let := j
  let := q
  let := ö
    (ῤ K L)
  let : Ζ (ῤ K L) :=
    Ġ g v
  let : Ź (ῤ K L) :=
    ļ
  let M := ë A K L k j
  let T := č M g
  apply è
  apply è
  exact (Ł
    A K L k j
      ((â A K L k j).symm a)).symm
lemma Ῠs
    (A : Rep ℤ G)
    (K L : Â G) (B : L ≤ K)
    (j : ῥ K L)
    (E : ῦ K L)
    (g : ῤ K L)
    (J : ∀ x, x ∈ Β g) :
    letI := j
    letI := E
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g J
    letI : Ź
        (ῤ K L) :=
      ļ
    (Ἲ A K L B j E g J).ker =
      Ň A K L B := by
  let := j
  let := E
  let := ö
    (ῤ K L)
  let : Ζ (ῤ K L) :=
    Ġ g J
  let : Ź (ῤ K L) :=
    ļ
  let M := ë A K L B j
  let T := č M g
  let : Module ℤ T.X₁ := T.X₁.isModule
  let : Module ℤ (Ι T.g.hom) :=
    (Ι T.g.hom).module
  let e := Ἄ A K L B j E g J
  ext a
  constructor
  · intro O
    change Ἲ A K L B j E g J a = 0 at O
    rw [ᾆ] at O
    let P := e a
    have ha' :
        Submodule.mkQ (Θ T.moduleCatToCycles) P = 0 := O
    have F : P ∈ Θ T.moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero _).1 ha'
    obtain ⟨y, V⟩ := F
    change a ∈ (Ì A K L B).range
    let b :=
      â A K L B j y
    refine ⟨b, ?_⟩
    apply è
    exact ((Ł
      A K L B j y).symm).trans (ď Ÿ (ď Ÿ V))
  · intro O
    change a ∈ (Ì A K L B).range at O
    obtain ⟨b, rfl⟩ := O
    change Ἲ A K L B j E g J
      (Ì A K L B b) = 0
    rw [ᾆ]
    let U :=
      e (Ì A K L B b)
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨(â
      A K L B j).symm b, ?_⟩
    exact (ῥg
      A K L B j E g J b).symm
lemma ῦq
    (A : Rep ℤ G)
    (K L : Â G) (E : L ≤ K)
    (k : ῥ K L)
    (B : ῦ K L)
    (g : ῤ K L)
    (J : ∀ x, x ∈ Β g) :
    letI := k
    letI := B
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g J
    letI : Ź
        (ῤ K L) :=
      ļ
    Δ
      (Ἲ A K L E k B g J) := by
  let := k
  let := B
  let := ö
    (ῤ K L)
  let : Ζ (ῤ K L) :=
    Ġ g J
  let : Ź (ῤ K L) :=
    ļ
  let M := ë A K L E k
  let T := č M g
  let e := Ἄ A K L E k B g J
  have F : Δ T.moduleCatLeftHomologyData.π :=
    (ModuleCat.epi_iff_surjective
      T.moduleCatLeftHomologyData.π).1 ἃ
  intro z
  obtain ⟨x, O⟩ := F z
  refine ⟨e.symm x, ?_⟩
  rw [ᾆ, e.apply_symm_apply]
  exact O
def ῤj
    (A : Rep ℤ G)
    (K L : Â G) (F : L ≤ K)
    (k : ῥ K L)
    (B : ῦ K L)
    (g : ῤ K L)
    (J : ∀ x, x ∈ Β g) :
    letI := k
    letI := B
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g J
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L F k
    let T := č M g
    ã A K L F ≃+
      T.moduleCatLeftHomologyData.H := by
  letI := k
  letI := B
  letI := ö
    (ῤ K L)
  letI : Ζ (ῤ K L) :=
    Ġ g J
  letI : Ź (ῤ K L) :=
    ļ
  let f := Ἲ A K L F k B g J
  exact
    (ᾎ A K L F).trans
      ((QuotientAddGroup.quotientAddEquivOfEq
        (Ῠs A K L F k B g J).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f
          (ῦq
            A K L F k B g J)))
def ῧe
    (A : Rep ℤ G)
    (K L : Â G) (k : L ≤ K)
    (j : ῥ K L)
    (B : ῦ K L)
    (g : ῤ K L)
    (F : ∀ x, x ∈ Β g) :
    letI := j
    letI := B
    letI := ö
      (ῤ K L)
    letI : Ζ
        (ῤ K L) :=
      Ġ g F
    letI : Ź
        (ῤ K L) :=
      ļ
    let M := ë A K L k j
    let T := č M g
    T.moduleCatLeftHomologyData.H ≃+ ė M 0 := by
  letI := j
  letI := B
  letI := ö
    (ῤ K L)
  letI : Ζ (ῤ K L) :=
    Ġ g F
  letI : Ź (ῤ K L) :=
    ļ
  let M := ë A K L k j
  let T := č M g
  exact
    (T.moduleCatHomologyIso.symm ≪≫
      (TateCohomology.ᾐ M g F).symm).toLinearEquiv.toAddEquiv
def Ὃ
    (A : Rep ℤ G)
    (K L : Â G) (v : L ≤ K)
    (k : ῥ K L)
    (q : ῦ K L)
    (g : ῤ K L)
    (B : ∀ x, x ∈ Β g) :
    letI := k
    letI := q
    letI := ö
      (ῤ K L)
    let M := ë A K L v k
    ã A K L v ≃+ ė M 0 := by
  letI := k
  letI := q
  letI := ö
    (ῤ K L)
  exact
    (ῤj
      A K L v k q g B).trans
      (ῧe
        A K L v k q g B)
lemma Ἧ
    (A : Rep ℤ G) (C : Ď A)
    (E : Ã.ß G)
    [j : ῦ (å G) E.Ê]
    (d : ῥ E.Ê E.Á)
    (g : ῤ E.Ê E.Á)
    (D : ∀ x, x ∈ Β g) :
    Ë (ã A E.Ê E.Á E.Ä) := by
  let := d
  let := E.ă
  let := ö
    (ῤ E.Ê E.Á)
  let B : Ü G := ⟨E.Ê, j⟩
  let k : ÿ B :=
    { Á := E.Á
      Ä := E.Ä
      İ := d
      ě := E.ă
      ἑ := g
      ἡ := D }
  let :=
    (C B k).ℛ
  exact Ν (ė (k.ĩ A) 0) (by
    simpa [B, k, ÿ.ĩ] using
        (Ὃ
          A E.Ê E.Á E.Ä d E.ă g D).symm.toEquiv)
lemma ű
    (A : Rep ℤ G) (D : Ď A)
    (E : Ã.ß G)
    [B : ῦ (å G) E.Ê]
    (j : ῥ E.Ê E.Á)
    (g : ῤ E.Ê E.Á)
    (F : ∀ x, x ∈ Β g) :
    ģ (ã A E.Ê E.Á E.Ä) =
      (E.Þ : ℕ) := by
  let := j
  let := E.ă
  let := ö
    (ῤ E.Ê E.Á)
  let M := ë A E.Ê E.Á E.Ä j
  let C : Ü G := ⟨E.Ê, B⟩
  let k : ÿ C :=
    { Á := E.Á
      Ä := E.Ä
      İ := j
      ě := E.ă
      ἑ := g
      ἡ := F }
  let :=
    (D C k).ℛ
  let : Ë (ė M 0) := by
    simpa [M, C, k,
      ÿ.ĩ] using
        (ἃ :
          Ë (ė (k.ĩ A) 0))
  let :=
    Ἧ A D E j g F
  calc
    ģ (ã A E.Ê E.Á E.Ä) =
        ģ (ė M 0) :=
      ῲ
        (Ὃ
          A E.Ê E.Á E.Ä j E.ă g F).toEquiv
    _ = (E.Þ : ℕ) :=
      by
        simpa [C, k,
          ÿ.ĩ,
          ÿ.Ö] using
            D.ῼ C k
lemma ῦk
    (E : Ã.ß G) :
    ģ
        (ὢ
          (ῤ E.Ê E.Á)) =
      (E.Þ : ℕ) := by
  calc
    ģ
        (ὢ
          (ῤ E.Ê E.Á)) =
        ģ
          (ῤ E.Ê E.Á) :=
      (ῲ
        (ἀ :
          (ῤ E.Ê E.Á) ≃
            ὢ
              (ῤ E.Ê E.Á))).symm
    _ = (ΰ E.Ê E.Á).index :=
      (Ρ
        (ΰ E.Ê E.Á)).symm
    _ = (E.Þ : ℕ) := E.Ţ
lemma ῦa
    (A : Rep ℤ G) (i : Ď A)
    (E : Ã.ß G)
    [ῦ (å G) E.Ê]
    (d : ῥ E.Ê E.Á)
    (g : ῤ E.Ê E.Á)
    (j : ∀ x, x ∈ Β g) :
    ģ
        (ὢ
          (ῤ E.Ê E.Á)) =
      ģ (ã A E.Ê E.Á E.Ä) := by
  rw [ῦk E,
    ű
      A i E d g j]
lemma Ũ
    (A : Rep ℤ G) (i : Ď A)
    (E : Ã.ß G)
    [ῦ (å G) E.Ê]
    (d : ῥ E.Ê E.Á)
    (g : ῤ E.Ê E.Á)
    (j : ∀ x, x ∈ Β g) :
    Ë (ã A E.Ê E.Á E.Ä) :=
  Ἧ A i E d g j
end
section
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
namespace Ò
lemma Ὺf
    (v : Ò D A) (n : ℕ) (hn : 0 < n)
    (z : v.ù) :
    v.Ἃ n hn (n • z) = 0 := by
  have d :
      (ᾃ (Ἱ v.ù n)) (n • z) = 0 := by
    apply (Ψ _).2
    exact ⟨z, rfl⟩
  change (v.ἤ n hn)
      ((ᾃ (Ἱ v.ù n)) (n • z)) = 0
  rw [d, map_zero]
lemma Ή
    (v : Ò D A) (μ : Ď A)
    (E : æ G)
    (j : ῥ E.Ê.Á E.Á.Á)
    (F : E.Ą D)
    (g : ῤ E.Ê.Á E.Á.Á)
    (ι : ∀ x, x ∈ Β g) :
    let := ö
      (ῤ E.Ê.Á E.Á.Á)
    ᾄ
      (ė (v.Ĵ E j) (-1)) := by
  let K := E.Ê.Á
  let L := E.Á.Á
  let q := E.Ä
  let := j
  let := ö
    (ῤ K L)
  let : Ζ (ῤ K L) :=
    Ġ g ι
  let : Ź (ῤ K L) :=
    ļ
  let U := v.Ĵ E j
  let M := ë A K L q j
  let S := ℋ U g
  let ε : Ü G := E.Ê
  let θ : ÿ ε :=
    { Á := L
      Ä := q
      İ := j
      ě := ἃ
      ἑ := g
      ἡ := ι }
  have γ : ᾄ (ė M (-1)) :=
    by
      simpa [ε, θ,
        ÿ.ĩ] using
          μ.ῦp ε θ
  have Y : S.Exact := by
    rw [S.moduleCat_exact_iff]
    intro u ο
    have α : U.norm.hom u = 0 := by
      simpa [S] using ο
    let η : M.V :=
      (â A K L q j).symm u.1
    have X : M.norm.hom η = 0 := by
      apply è
      calc
        (M.norm.hom η).1 =
            ((Ì A K L q
              (â A K L q j η) :
                Å A K) : A.V) :=
          Ł A K L q j η
        _ = ((Ì A K L q u.1 :
                Å A K) : A.V) := by
          rfl
        _ = ((((U.norm.hom u).1 : Å A L)) : A.V) :=
          (v.Ὕ E j u).symm
        _ = 0 := by rw [α]; rfl
    obtain ⟨a, ν⟩ :=
      î.ϝ
        M g ι γ η X
    let W :=
      â A K L q j a
    obtain ⟨b, ξ⟩ :=
      v.Ŵ E.Ê (v.é E.Á W)
    let δ : Å A L :=
      Ï A K L q b
    let ζ : Å A L := W - δ
    have κ : v.é E.Á ζ = 0 := by
      rw [map_sub,
        v.Ĺ E F b,
        ξ, sub_self]
    let e : U.V := ⟨ζ, (v.ź E.Á ζ).2 κ⟩
    refine ⟨e, ?_⟩
    have H :
        Ñ A K L q ζ g =
          Ñ A K L q W g -
            Ñ A K L q δ g := by
      refine Quotient.inductionOn' g ?_
      intro k
      rw [Ħ, Ħ,
        Ħ]
      exact map_sub (A.ρ k.1) W.1 δ.1
    have J :
        Ñ A K L q δ g = δ.1 := by
      refine Quotient.inductionOn' g ?_
      intro k
      rw [Ħ]
      exact b.2 k
    have R :
        (((U.ρ g e).1 : Å A L) : A.V) =
          Ñ A K L q ζ g := by
      simpa [U] using
        v.Ὂ E j g e
    have P :
        (M.ρ g a).1 = Ñ A K L q W g := by
      simpa [M, W] using
        ę A K L q j g a
    apply è
    apply è
    calc
      ((((U.ρ g e - e).1 : Å A L)) : A.V) =
          Ñ A K L q ζ g - ζ.1 := by
        change (((U.ρ g e).1 : Å A L) : A.V) -
            ((e.1 : Å A L) : A.V) = _
        rw [R]
      _ = Ñ A K L q W g - W.1 := by
        rw [H, J]
        change (_ - δ.1) - (W.1 - δ.1) = _ - W.1
        abel
      _ = (M.ρ g a - a).1 := by
        change _ = (M.ρ g a).1 - a.1
        rw [P]
        rfl
      _ = η.1 := ď Ÿ ν
      _ = u.1.1 := rfl
  have β : ᾄ S.homology :=
    (S.exact_iff_isZero_homology).1 Y
  exact Limits.IsZero.of_iso β
    (TateCohomology.ℱ U g ι)
lemma ῤk
    (v : Ò D A) (hcf : Ď A)
    (E : æ G)
    (B : ῥ E.Ê.Á E.Á.Á)
    (J : E.Ą D)
    (g : ῤ E.Ê.Á E.Á.Á)
    (hg : ∀ x, x ∈ Β g) :
    let := ö
      (ῤ E.Ê.Á E.Á.Á)
    ᾄ
      (ė (v.Ĵ E B) 0) := by
  let K := E.Ê.Á
  let L := E.Á.Á
  let P := E.Ä
  let := B
  let := ö
    (ῤ K L)
  let : Ζ (ῤ K L) :=
    Ġ g hg
  let : Ź (ῤ K L) :=
    ļ
  let n := (E.Þ : ℕ)
  have hn : 0 < n := E.Þ.2
  let M := ë A K L P B
  let instM := M.hV2
  let T := č M g
  let Ῐ :=
    (Ι T.g.hom).module
  let C := Ι T.g.hom
  let W :=
    (v.Ἃ n hn).comp <|
      (v.é E.Á).comp <|
        (â A K L P B).toAddMonoidHom.comp
          C.subtype.toAddMonoidHom
  let ι : C →ₗ[ℤ] ϟ n :=
    { toFun := W
      map_add' := W.map_add
      map_smul' := by
        intro m x
        simp only [RingHom.id_apply]
        convert! W.map_zsmul m x using 1
        exact ď W (int_smul_eq_zsmul ..) }
  have ζ :
      Θ T.moduleCatToCycles ≤ Ι ι := by
    rintro x ⟨y, rfl⟩
    let ν : Å A L :=
      â A K L P B y
    let Y : Å A K :=
      Ì A K L P ν
    have ῡ :
        â A K L P B (M.norm.hom y) =
          Ï A K L P Y := by
      apply è
      exact Ł A K L P B y
    have α := v.ŏ E ν
    change (E.È D : ℕ) •
        ((v.é E.Á ν : v.ù) : ú) =
      ((v.é E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä ν) :
          v.ù) : ú) at α
    rw [E.Į D J] at α
    have Ş :
        v.é E.Á
            (â A K L P B
              (M.norm.hom y)) =
          n • v.é E.Á ν := by
      rw [ῡ,
        v.Ĺ E J Y]
      apply è
      exact α.symm
    change v.Ἃ n hn
        (v.é E.Á
          (â A K L P B
            (M.norm.hom y))) = 0
    rw [Ş]
    exact v.Ὺf n hn (v.é E.Á ν)
  let H := T.moduleCatLeftHomologyData.H
  let X : H →ₗ[ℤ] ϟ n :=
    (Θ T.moduleCatToCycles).liftQ ι ζ
  have β : Δ X := by
    intro z
    obtain ⟨c, hc⟩ := v.ῥs n hn z
    obtain ⟨aK, haK⟩ := v.Ŵ E.Ê c
    let aL : Å A L :=
      Ï A K L P aK
    let aM : M.V :=
      (â A K L P B).symm aL
    have υ : M.ρ g aM = aM := by
      refine Quotient.inductionOn' g ?_
      intro k
      apply è
      change A.ρ k.1 aK.1 = aK.1
      exact aK.2 k
    have ψ : T.g aM = 0 := by
      change M.ρ g aM - aM = 0
      exact sub_eq_zero.mpr υ
    let Ὧ : C := ⟨aM, ψ⟩
    refine ⟨Submodule.mkQ (LinearMap.range T.moduleCatToCycles) Ὧ, ?_⟩
    change v.Ἃ n hn (v.é E.Á aL) = z
    rw [v.Ĺ E J aK,
      haK]
    exact hc
  let η : H ≃ T.homology :=
    { toFun := fun x ↦ T.moduleCatLeftHomologyData.homologyIso.inv x
      invFun := fun x ↦ T.moduleCatLeftHomologyData.homologyIso.hom x
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  let ο : H ≃ ė M 0 :=
    η.trans
      (TateCohomology.ᾐ M g hg).symm.toLinearEquiv.toEquiv
  let ŧ : Ü G := E.Ê
  let ϋ : ÿ ŧ :=
    { Á := E.Á.Á
      Ä := E.Ä
      İ := B
      ě := E.ă
      ἑ := g
      ἡ := hg }
  let ε :
      Ë (ė (ϋ.ĩ A) 0) :=
    (hcf ŧ ϋ).ℛ
  let Ὤ : Ë (ė M 0) := by
    simpa [M, K, L, P, ŧ, ϋ,
      ÿ.ĩ] using ε
  let hHFinite : Ë H :=
    Ν (ė M 0) ο.symm
  have ⅎ : ģ H = n := by
    calc
      ģ H = ģ (ė M 0) :=
        ῲ ο
      _ = n := by
        convert hcf.ῼ ŧ ϋ using 1 <;>
          simp [n, M, K, L, ŧ, ϋ,
            ÿ.ĩ,
            ÿ.Ö,
            æ.Þ,
            æ.Ö]
  have γ : Ε X :=
    ((Ύ X).2
      ⟨β, ⅎ.trans (Nat.card_zmod n).symm⟩).1
  let U := v.Ĵ E B
  let S := č U g
  have Κ : S.Exact := by
    rw [S.moduleCat_exact_iff]
    intro u hu
    have ἅ : U.ρ g u = u := by
      apply sub_eq_zero.mp
      simpa [S, Rep.sub_hom, Rep.applyAsHom_apply] using hu
    let ς : M.V :=
      (â A K L P B).symm u.1
    have φ : M.ρ g ς = ς := by
      have j :
          (((U.ρ g u).1 : Å A L) : A.V) =
            Ñ A K L P u.1 g := by
        simpa [U] using
          v.Ὂ E B g u
      have ω :
          (M.ρ g ς).1 = Ñ A K L P u.1 g := by
        simpa [M, ς] using
          ę A K L P B g ς
      apply è
      calc
        (M.ρ g ς).1 = Ñ A K L P u.1 g := ω
        _ = (((U.ρ g u).1 : Å A L) : A.V) :=
          j.symm
        _ = u.1.1 := by rw [ἅ]
        _ = ς.1 := rfl
    have χ : T.g ς = 0 := by
      change M.ρ g ς - ς = 0
      exact sub_eq_zero.mpr φ
    let κ : C := ⟨ς, χ⟩
    have μ :
        X (Submodule.mkQ (LinearMap.range T.moduleCatToCycles) κ) = 0 := by
      change v.Ἃ n hn (v.é E.Á u.1) = 0
      rw [(v.ź E.Á u.1).1 u.2, map_zero]
    have ϰ :
        Submodule.mkQ (Θ T.moduleCatToCycles) κ = 0 := by
      apply γ
      exact μ.trans (map_zero X).symm
    have θ :
        κ ∈ Θ T.moduleCatToCycles := (Submodule.Quotient.mk_eq_zero _).1 ϰ
    obtain ⟨y, hy⟩ := θ
    have ξ : M.norm.hom y = ς := ď Ÿ hy
    let ν : Å A L :=
      â A K L P B y
    let Y :=
      Ì A K L P ν
    have δ :
        Ï A K L P Y = u.1 := by
      apply è
      exact ((Ł A K L P B y).symm).trans (ď Ÿ ξ)
    have huVal :=
      (v.ź E.Á u.1).1 u.2
    have α := v.ŏ E ν
    change (E.È D : ℕ) •
        ((v.é E.Á ν : v.ù) : ú) =
      ((v.é E.Ê
        (Ì A E.Ê.Á E.Á.Á E.Ä ν) :
          v.ù) : ú) at α
    rw [E.Į D J] at α
    have hyVal : v.é E.Á ν = 0 := by
      apply è
      apply ō hn
      calc
        n • ((v.é E.Á ν : v.ù) : ú) =
            ((v.é E.Ê Y : v.ù) : ú) := α
        _ = ((v.é E.Á
              (Ï A K L P Y) : v.ù) : ú) := by
          rw [v.Ĺ E J Y]
        _ = ((v.é E.Á u.1 : v.ù) : ú) := by
          rw [δ]
        _ = 0 := ď Ÿ huVal
        _ = n • (0 : ú) := (nsmul_zero n).symm
    let yU : U.V :=
      ⟨ν, (v.ź E.Á ν).2 hyVal⟩
    refine ⟨yU, ?_⟩
    apply è
    apply è
    calc
      ((((U.norm.hom yU).1 : Å A L)) : A.V) =
          Y.1 := v.Ὕ E B yU
      _ = (M.norm.hom y).1 :=
        (Ł A K L P B y).symm
      _ = ς.1 := ď Ÿ ξ
      _ = u.1.1 := rfl
  have ῒ :=
    (S.exact_iff_isZero_homology).1 Κ
  exact Limits.IsZero.of_iso ῒ
    (TateCohomology.ᾐ U g hg)
lemma ᾁ
    (v : Ò D A) (d : Ď A) :
    Ĩ D v := by
  intro K E
  constructor
  · simpa [Ě.Ĵ] using
      v.ῤk d
        E.ż E.İ
        E.ὅ E.ἑ E.ἡ
  · simpa [Ě.Ĵ] using
      v.Ή d
        E.ż E.İ
        E.ὅ E.ἑ E.ἡ
end Ò
section
variable {G : Type} [ē G] [Í G]
def í
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (j : L.1 ≤ M.1)
    (_ : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M] :
    (ῤ K L) →*
      (ῤ K M) := by
  apply ῴ
    (ΰ K L)
    (ΰ K M)
    (MonoidHom.id K.1)
  intro k v
  exact j v
lemma ἵ
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (z : L.1 ≤ M.1)
    (g : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M] :
    Δ (í K M L z g) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro k
  exact ⟨Α k, rfl⟩
lemma Ὢ
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (j : L.1 ≤ M.1)
    (g : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M] :
    ŝ K K M L g (j.trans g) le_rfl j =
      í K M L j g := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro k
  rfl
lemma þ
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (d : L.1 ≤ M.1)
    (b : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    ῦ K M :=
  Finite.of_surjective (í K M L d b)
    (ἵ K M L d b)
def ŗ
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (g : L.1 ≤ M.1)
    (i : M.1 ≤ K.1)
    [ῥ K L] :
    let :=
      Ē K M L g i
    (ῤ M L) →*
      (ῤ K L) := by
  let :=
    Ē K M L g i
  exact ἢ K M L g i
lemma ῤt
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (z : L.1 ≤ M.1)
    (j : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M] :
    let :=
      Ē K M L z j
    (í K M L z j).ker =
      (ŗ K M L z j).range := by
  let :=
    Ē K M L z j
  ext q
  refine QuotientGroup.induction_on q ?_
  intro k
  constructor
  · intro C
    change í K M L z j
      (Α k) = 1 at C
    have B :=
      (ş k).1 C
    let m : M.1 := ⟨k.1, B⟩
    refine ⟨Α m, ?_⟩
    exact ď
      (fun t : K.1 ↦
        (Α t :
          ῤ K L))
      (è rfl)
  · rintro ⟨q, D⟩
    rw [← D]
    refine QuotientGroup.induction_on q ?_
    intro m
    exact (ş _).2 m.2
lemma Č
    {G : Type*} [ē G] [Í G]
    (K M L : Â G)
    (A : L.1 ≤ M.1)
    (z : M.1 ≤ K.1)
    [ῦ K L] :
    ῦ M L := by
  let inclusion :
      (ῤ M L) →
        (ῤ K L) :=
    ῷ (ĥ z) (by
      intro x y C
      rw [Ϧ] at C ⊢
      apply (ä K L (A.trans z) _).2
      simpa using (ä M L A _).1 C)
  apply Finite.of_injective inclusion
  intro x y
  refine QuotientGroup.induction_on x ?_
  intro m
  refine QuotientGroup.induction_on y ?_
  intro n h
  apply QuotientGroup.eq.mpr
  apply (ä M L A (m⁻¹ * n)).2
  have h' :
      (Α (ĥ z m) :
          ῤ K L) =
        Α (ĥ z n) := by
    simpa [inclusion] using h
  have D := QuotientGroup.eq.mp h'
  have E := (ä K L (A.trans z)
    ((ĥ z m)⁻¹ * ĥ z n)).1 D
  simpa using E
lemma ῥl
    (A : Rep ℤ G) (K M L : Â G)
    (j : L.1 ≤ M.1)
    (k : M.1 ≤ K.1)
    [d : ῦ K M]
    [g : ῦ M L]
    [ῦ K L] :
    Ň A K L (j.trans k) ≤
      Ň A K M k := by
  let T : Ã.Ϙ G :=
    { top := L
      Ὤ := M
      Ê := K
      ŧ := j
      Ş := k
      ἅ := g
      ϰ := d }
  rintro _ ⟨a, rfl⟩
  refine ⟨Ì A M L j a, ?_⟩
  exact T.Ἐ A a
def Ņ
    (A : Rep ℤ G) (K M L : Â G)
    (g : L.1 ≤ M.1)
    (j : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    let :=
      Č K M L g j
    let :=
      þ K M L g j
    ã A M L g →+
      ã A K L (g.trans j) := by
  let :=
    Č K M L g j
  let :=
    þ K M L g j
  exact Ř A K M L L (g.trans j) g j le_rfl
@[simp]
lemma Ἣ
    (A : Rep ℤ G) (K M L : Â G)
    (g : L.1 ≤ M.1)
    (d : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L]
    (a : Å A M) :
    let :=
      Č K M L g d
    let :=
      þ K M L g d
    Ņ A K M L g d
        (ĉ A M L g a) =
      ĉ A K L (g.trans d)
        (Ì A K M d a) := by
  let :=
    Č K M L g d
  let :=
    þ K M L g d
  exact ϱ A K M L L
    (g.trans d) g d le_rfl a
def ĭ
    (A : Rep ℤ G) (K M L : Â G)
    (j : L.1 ≤ M.1)
    (g : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    let :=
      Č K M L j g
    let :=
      þ K M L j g
    ã A K L (j.trans g) →+
      ã A K M g := by
  let :=
    Č K M L j g
  let :=
    þ K M L j g
  apply ὖ A K L (j.trans g)
    (ὤ A K M g)
  intro a u
  exact (ś A K M g a).2
    (ῥl A K M L j g u)
@[simp]
lemma Ś
    (A : Rep ℤ G) (K M L : Â G)
    (d : L.1 ≤ M.1)
    (c : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L]
    (a : Å A K) :
    let :=
      Č K M L d c
    let :=
      þ K M L d c
    ĭ A K M L d c
        (ĉ A K L (d.trans c) a) =
      ĉ A K M c a := by
  let :=
    Č K M L d c
  let :=
    þ K M L d c
  simp [ĭ]
  rfl
lemma έ
    (A : Rep ℤ G) (K M L : Â G)
    (j : L.1 ≤ M.1)
    (g : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    letI : ῦ M L :=
      Č K M L j g
    letI : ῦ K M :=
      þ K M L j g
    letI : ῦ K K :=
      (Ç.refl K).ě
    Ř A K K M L g (j.trans g) le_rfl j =
      ĭ A K M L j g := by
  let : ῦ M L :=
    Č K M L j g
  let : ῦ K M :=
    þ K M L j g
  let : ῦ K K :=
    (Ç.refl K).ě
  apply AddMonoidHom.ext
  intro q
  obtain ⟨a,rfl⟩ := ϵ A K L (j.trans g) q
  have z := ϱ
    A K K M L g (j.trans g) le_rfl j a
  have u := ď (ĉ A K M g) (Ὺd A K a)
  exact z.trans (u.trans
    (Ś A K M L j g a).symm)
lemma ᾞ
    (A : Rep ℤ G) (K M L : Â G)
    (g : L.1 ≤ M.1)
    (d : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    letI : ῦ M L :=
      Č K M L g d
    letI : ῦ K M :=
      þ K M L g d
    Δ (ĭ A K M L g d) := by
  let : ῦ M L :=
    Č K M L g d
  let : ῦ K M :=
    þ K M L g d
  intro q
  obtain ⟨a,rfl⟩ := ϵ A K M d q
  exact ⟨ĉ A K L (g.trans d) a, by
    rw [Ś]⟩
lemma ᾝ
    (A : Rep ℤ G) (K M L : Â G)
    (k : L.1 ≤ M.1)
    (j : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M]
    [ῦ K L] :
    let :=
      Č K M L k j
    let :=
      þ K M L k j
    Function.Exact (Ņ A K M L k j)
      (ĭ A K M L k j) := by
  let :=
    Č K M L k j
  let :=
    þ K M L k j
  rw [AddMonoidHom.exact_iff]
  ext q
  obtain ⟨a,rfl⟩ := ϵ A K L (k.trans j) q
  constructor
  · intro C
    change ĭ A K M L k j
        (ĉ A K L (k.trans j) a) = 0 at C
    rw [Ś] at C
    have D :=
      (ś A K M j a).1 C
    obtain ⟨b, rfl⟩ := D
    exact ⟨ĉ A M L k b, by
      rw [Ἣ]⟩
  · rintro ⟨q, J⟩
    rw [← J]
    obtain ⟨b,rfl⟩ := ϵ A M L k q
    change ĭ A K M L k j
        (Ņ A K M L k j
          (ĉ A M L k b)) = 0
    rw [Ἣ,
      Ś]
    exact (ś A K M j _).2 ⟨b, rfl⟩
lemma ῑ
    (A : Rep ℤ G) (δ : Ď A)
    (K M L : Â G)
    (C : L.1 ≤ M.1)
    (D : M.1 ≤ K.1)
    [P : ῦ (å G) K]
    [hLnormal :
      ῥ K L]
    [W : ῥ K M]
    [ς : ῦ K L]
    (ρ : ῤ K L)
    (ν : ∀ q, q ∈ Β ρ)
    (ξ :
      letI : ῥ M L :=
        Ē K M L C D
      ῤ M L)
    (hgML :
      letI : ῥ M L :=
        Ē K M L C D
      ∀ q, q ∈ Β ξ)
    (gKM : ῤ K M)
    (hgKM : ∀ q, q ∈ Β gKM) :
    letI : ῦ M L :=
      Č K M L C D
    letI : ῦ K M :=
      þ K M L C D
    Ε (Ņ A K M L C D) := by
  let Q :=
    Ē K M L C D
  let υ : ῦ M L :=
    Č K M L C D
  let ο : ῦ K M :=
    þ K M L C D
  let Z :=
    ŭ (å G) K M D (ø K)
  let V :=
    Ã.ß.ĳ L M C
  let J :=
    Ã.ß.ĳ M K D
  let U :=
    Ã.ß.ĳ L K (C.trans D)
  let α : ῦ (å G) V.Ê := by
    simpa [V, Ã.ß.ĳ] using Z
  let β : ῦ (å G) J.Ê := by
    simpa [J, Ã.ß.ĳ] using P
  let γ : ῦ (å G) U.Ê := by
    simpa [U, Ã.ß.ĳ] using P
  let f := Ņ A K M L C D
  let p := ĭ A K M L C D
  let : Ë (ã A M L C) :=
    Ũ
      A δ V Q ξ hgML
  let : Ë (ã A K L (C.trans D)) :=
    Ũ
      A δ U hLnormal ρ ν
  let : Ë (ã A K M D) :=
    Ũ
      A δ J W gKM hgKM
  have μ : p.ker = f.range :=
    (AddMonoidHom.exact_iff).1
      (ᾝ A K M L C D)
  have T :=
    ᾞ A K M L C D
  have ζ :
      ģ (ã A K L (C.trans D)) =
        ģ f.range *
          ģ (ã A K M D) := by
    calc
      ģ (ã A K L (C.trans D)) =
          ģ p.ker * p.ker.index :=
        (AddSubgroup.card_mul_index p.ker).symm
      _ = ģ f.range * ģ p.range := by
        rw [AddSubgroup.index_ker, μ]
      _ = ģ f.range *
          ģ (ã A K M D) := by
        have ε : p.range = ⊤ :=
          (AddMonoidHom.range_eq_top).2 T
        rw [ε]
        simp
  have κ :
      (V.Þ : ℕ) * (J.Þ : ℕ) = (U.Þ : ℕ) := by
    rw [← V.ᾥ, ← J.ᾥ,
      ← U.ᾥ]
    exact Subgroup.relIndex_mul_relIndex L.1 M.1
      K.1 C D
  have X := J.Þ.2
  have η :
      ģ (ã A M L C) =
        (V.Þ : ℕ) := by
    simpa [V, Ã.ß.ĳ] using
      ű
        A δ V Q ξ hgML
  have θ :
      ģ (ã A K L (C.trans D)) =
        (U.Þ : ℕ) := by
    simpa [U, Ã.ß.ĳ] using
      ű
        A δ U hLnormal ρ ν
  have ι :
      ģ (ã A K M D) =
        (J.Þ : ℕ) := by
    simpa [J, Ã.ß.ĳ] using
      ű
        A δ J W gKM hgKM
  have Y :
      ģ (ã A M L C) =
        ģ f.range := by
    apply Nat.mul_right_cancel X
    calc
      ģ (ã A M L C) *
          (J.Þ : ℕ) =
          (V.Þ : ℕ) * (J.Þ : ℕ) := by
        rw [η]
      _ = (U.Þ : ℕ) := κ
      _ = ģ (ã A K L (C.trans D)) := by
        rw [θ]
      _ = ģ f.range *
          ģ (ã A K M D) := ζ
      _ = ģ f.range * (J.Þ : ℕ) := by
        rw [ι]
  have O : Ϝ f.rangeRestrict :=
    (Ύ f.rangeRestrict).2
      ⟨AddMonoidHom.rangeRestrict_surjective f, Y⟩
  intro x y φ
  apply O.1
  exact è φ
lemma ᾕ
    (n k : ℕ) (hn : 0 < n) (A : k < n) (z : ú)
    (h : n • z =
      ť ú (k : ℤ)) :
    k = 0 := by
  have w : (k : ϟ n) = 0 := by
    have j : ((k : ℤ) : ϟ n) = 0 := by
      calc
        ((k : ℤ) : ϟ n) = Ć n hn
          (ť ú (k : ℤ)) :=
              (Ὺb n hn (k : ℤ)).symm
        _ =
          Ć n hn (n • z) := ď (Ć n hn) h.symm
        _ = n • Ć n hn z := map_nsmul (Ć n hn) n z
        _ = 0 := by simp
    simpa using j
  exact Nat.eq_zero_of_dvd_of_lt
    ((ZMod.natCast_eq_zero_iff k n).1 w) A
lemma Ἤ
    {D : Ã G} {A : Rep ℤ G} (v : Ò D A)
    (E : æ G)
    (H : E.Û D)
    (x : Å A E.Ê.Á) :
    ((v.é E.Á
      (Ï A E.Ê.Á E.Á.Á E.Ä x) :
      v.ù) : ú) =
      (E.Þ : ℕ) •
        ((v.é E.Ê x : v.ù) : ú) := by
  let q := E.Ö
  let C :=
    q.ă
  have j := v.ŏ E
    (Ï A E.Ê.Á E.Á.Á E.Ä x)
  have z : (E.È D : ℕ) = 1 :=
    q.ŵ D H
  change (E.È D : ℕ) •
      ((v.é E.Á
        (Ï A E.Ê.Á E.Á.Á E.Ä x) :
          v.ù) : ú) =
    ((v.é E.Ê
      (Ì A E.Ê.Á E.Á.Á E.Ä
        (Ï A E.Ê.Á E.Á.Á E.Ä x)) :
          v.ù) : ú) at j
  rw [z, one_nsmul] at j
  have B : E.Ä = q.Ä := Subsingleton.elim _ _
  rw [B] at j
  change
    ((v.é E.Á
      (Ï A q.Ê q.Á q.Ä x) :
        v.ù) : ú) =
      ((v.é E.Ê
        (Ì A q.Ê q.Á q.Ä
          (Ï A q.Ê q.Á q.Ä x)) :
            v.ù) : ú) at j
  rw [ϯ A q x] at j
  have k :
      Ï A q.Ê q.Á q.Ä x =
        Ï A E.Ê.Á E.Á.Á E.Ä x := by
    apply è
    rfl
  rw [k] at j
  have htower' :
      ((v.é E.Á
        (Ï A E.Ê.Á E.Á.Á E.Ä x) :
          v.ù) : ú) =
        ((v.é E.Ê ((E.Þ : ℕ) • x) :
          v.ù) : ú) := by
    simpa [q, æ.Þ] using j
  exact htower'.trans (ď Ÿ
    (map_nsmul (v.é E.Ê) (E.Þ : ℕ) x))
lemma ὂ
    {D : Ã G} {A : Rep ℤ G} (v : Ò D A)
    (E : æ G)
    (d : E.Û D)
    (k : ℕ) (f : k < (E.Þ : ℕ))
    (x : Å A E.Ê.Á)
    (g :
      ((v.é E.Á
        (Ï A E.Ê.Á E.Á.Á E.Ä x) :
        v.ù) : ú) =
        ť ú (k : ℤ)) :
    k = 0 := by
  have hn := E.Þ.2
  apply ᾕ
    (E.Þ : ℕ) k hn f
    (((v.é E.Ê x : v.ù) : ú))
  rw [← Ἤ
    v E d]
  exact g
end
end
section
variable {G : Type*} [ē G] [Í G] [Æ G]
namespace Ç
variable {K : Â G}
def ħ (L : Ç K)
    (S : Ú L.É) : Ú K.1 := S.comap L.ġ
omit [Æ G] in
@[simp]
lemma ϡ
    (L : Ç K) (S : Ú L.É)
    (k : K.1) :
    k ∈ L.ħ S ↔ L.ġ k ∈ S :=
  Iff.rfl
omit [Æ G] in
lemma Ϩ
    (L : Ç K) (S : Ú L.É) :
    ΰ K L.Á ≤ L.ħ S := by
  intro x f
  apply (L.ϡ S x).2
  have d :=
    (L.ὀ x).2 f
  rw [d]
  exact S.one_mem
def Ὴ (L : Ç K)
    (q : L.É) : Set K.1 :=
  {x | L.ġ x = q}
def ἰ (L : Ç K)
    (q : L.É) : Set K.1 :=
  (fun x : K.1 ↦
      x * ύ (L.Î q)) ''
    (ΰ K L.Á : Set K.1)
omit [Æ G] in
lemma ῤg (L : Ç K)
    (q : L.É) (x : K.1) :
    x ∈ L.Ὴ q ↔
      L.ġ x = q :=
  Iff.rfl
omit [Æ G] in
lemma ΰo
    (L : Ç K)
    (q : L.É) (x : K.1) :
    x ∈ ἰ L q ↔
      L.ġ x = q := by
  let := L.İ
  constructor
  · rintro ⟨h, A, rfl⟩
    apply L.Î.injective
    rw [L.ἆ, ← ά (L.Î q)]
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa [div_eq_mul_inv, mul_assoc] using A
  · intro B
    have k :
        (ñ (ΰ K L.Á)) x =
          (ñ
            (ΰ K L.Á))
              (ύ (L.Î q)) := by
      calc
        (ñ
            (ΰ K L.Á)) x =
              L.Î (L.ġ x) :=
          (L.ἆ x).symm
        _ = L.Î q :=
          ď L.Î B
        _ = (ñ
            (ΰ K L.Á))
              (ύ (L.Î q)) :=
          (ά (L.Î q)).symm
    have z :=
      QuotientGroup.eq_iff_div_mem.mp k
    refine ⟨x / ύ (L.Î q), z, ?_⟩
    simp [div_eq_mul_inv, mul_assoc]
omit [Æ G] in
lemma ὥ
    (L : Ç K) (q : L.É) :
    L.Ὴ q = ἰ L q := by
  ext x
  exact (ΰo L q x).symm
omit [Æ G] in
lemma ῤm
    (L : Ç K) (S : Ú L.É) :
    (L.ħ S : Set K.1) =
      ⋃ q ∈ (S : Set L.É), L.Ὴ q := by
  ext x
  constructor
  · intro d
    have j := (L.ϡ S x).1 d
    refine Set.mem_iUnion₂.mpr ⟨
      L.ġ x, j, ?_⟩
    exact (ῤg L _ x).2 rfl
  · intro d
    rcases Set.mem_iUnion₂.mp d with ⟨q, hqS, hxq⟩
    apply (L.ϡ S x).2
    rw [(ῤg L q x).1 hxq]
    exact hqS
lemma ΰb
    (L : Ç K) (q : L.É) :
    IsClosed (ἰ L q) := isClosedMap_mul_right
    (ύ (L.Î q)) _
    (ⅉ K L.Á L.Ä)
lemma ῧi (L : Ç K)
    (q : L.É) : IsClosed (L.Ὴ q) := by
  rw [ὥ]
  exact ΰb L q
lemma ῦu (L : Ç K)
    (S : Ú L.É) :
    IsClosed (L.ħ S : Set K.1) := by
  let := L.ě
  rw [ῤm]
  have g : (S : Set L.É).Finite := Set.toFinite _
  exact g.isClosed_biUnion fun q _ ↦ ῧi L q
def ý (L : Ç K)
    (S : Ú L.É) : Â G where
  toSubgroup := (L.ħ S).map K.1.subtype
  isClosed' := K.isClosed'.isClosedMap_subtype_val _
      (ῦu L S)
lemma ï (L : Ç K)
    (S : Ú L.É) :
    (L.ý S).1 ≤ K.1 := by
  rintro _ ⟨m, hm, rfl⟩
  exact m.2
lemma ľ
    (L : Ç K) (S : Ú L.É) :
    ΰ K (L.ý S) =
      L.ħ S := by
  ext x
  simp [ΰ, ý]
  rw [À]
  constructor
  · rintro ⟨y, k, j⟩
    have d := è j
    simpa [d] using k
  · intro q
    exact ⟨x, q, rfl⟩
lemma ì (L : Ç K)
    (S : Ú L.É) :
    L.Á.1 ≤ (L.ý S).1 := by
  intro x q
  let d : K.1 := ⟨x, L.Ä q⟩
  have k :=
    (ä K L.Á L.Ä d).2 q
  have j :=
    L.Ϩ S k
  exact ⟨d, j, rfl⟩
lemma ᾠ
    (L : Ç K) (S : Ú L.É) :
    ΰ (L.ý S) L.Á =
      (ΰ K L.Á).comap
        (ĥ (L.ï S)) := by
  ext x
  rw [À, Subgroup.mem_comap,
    À]
  rfl
lemma ŕ
    (L : Ç K) (S : Ú L.É) :
    ῥ (L.ý S) L.Á := by
  rw [ῥ, ᾠ]
  infer_instance
instance ῧk
    (L : Ç K) (S : Ú L.É) :
    ῥ (L.ý S) L.Á :=
  L.ŕ S
lemma Ľ
    (L : Ç K) (S : Ú L.É) :
    ῦ (L.ý S) L.Á := by
  let := L.ě
  exact Ç.Ὦ
    L.Ä (L.ï S)
      (L.ì S)
lemma ϥ
    (L : Ç K) (S : Ú L.É) :
    ῦ K (L.ý S) := by
  rw [ῦ, ῤ, ľ]
  let : (ΰ K L.Á).FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient K.1 _
      (ΰ K L.Á) L.ě
  let :=
    Subgroup.finiteIndex_of_le (L.Ϩ S)
  exact Subgroup.finite_quotient_of_finiteIndex
omit [Æ G] in
lemma ΰe
    (L : Ç K) (S : Ú L.É)
    (d : S.Normal) : (L.ħ S).Normal := by
  let := d
  exact d.comap L.ġ
lemma ὁ
    (L : Ç K) (S : Ú L.É)
    (d : S.Normal) :
    ῥ K (L.ý S) := by
  rw [ῥ, ľ]
  exact L.ΰe S d
def Ŭ (L : Ç K)
    (S : Ú L.É) :
    Ç (L.ý S) where
  Á := L.Á
  Ä := L.ì S
  İ := L.ŕ S
  ě := L.Ľ S
def ῤv (L : Ç K)
    (S : Ú L.É) (b : S.Normal) :
    Ç K where
  Á := L.ý S
  Ä := L.ï S
  İ := L.ὁ S b
  ě := L.ϥ S
def Ϡ (L : Ç K)
    (S : Ú L.É) :
    (L.ý S).1 →* S :=
  (L.ġ.comp
      (ĥ (L.ï S))).codRestrict S
    (by
      intro m
      apply (L.ϡ S _).1
      rw [← ľ L S]
      exact
        (ä K (L.ý S)
          (L.ï S)
          (ĥ (L.ï S) m)).2
          m.2)
@[simp]
lemma Ἆ (L : Ç K)
    (S : Ú L.É)
    (m : (L.ý S).1) :
    ((L.Ϡ S m : S) : L.É) =
      L.ġ
        (ĥ (L.ï S) m) :=
  rfl
lemma ᾚ (L : Ç K)
    (S : Ú L.É) :
    Δ (L.Ϡ S) := by
  intro s
  rcases L.ᾙ s.1 with ⟨k, hk⟩
  have d : k ∈ L.ħ S := by
    apply (L.ϡ S k).2
    rw [hk]
    exact s.2
  let m : (L.ý S).1 :=
    ⟨k.1, ⟨k, d, rfl⟩⟩
  refine ⟨m, ?_⟩
  apply è
  rw [Ἆ]
  exact hk
lemma ῥh (L : Ç K)
    (S : Ú L.É) :
    MonoidHom.ker (L.Ϡ S) =
      ΰ (L.ý S) L.Á := by
  ext m
  rw [MonoidHom.mem_ker, À]
  constructor
  · intro z
    let f : K.1 :=
      ⟨m.1, L.ï S m.2⟩
    have j :
        ((L.Ϡ S m : S) : L.É) = 1 :=
      ď Ÿ z
    rw [Ἆ] at j
    have A : f ∈ ΰ K L.Á :=
      (L.ὀ f).1 j
    exact (ä K L.Á L.Ä
      f).1 A
  · intro z
    let f : K.1 :=
      ⟨m.1, L.ï S m.2⟩
    have A :=
      (ä K L.Á L.Ä f).2 z
    have j :=
      (L.ὀ f).2 A
    apply è
    rw [Ἆ]
    exact j
def ᾤ (L : Ç K)
    (S : Ú L.É) :
    (L.Ŭ S).É ≃* S := by
  let :=
    L.ŕ S
  exact (L.Ŭ S).Î.trans
    ((Ῥ
        (L.ῥh S).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (L.Ϡ S) (L.ᾚ S)))
@[simp]
lemma Ῠw (L : Ç K)
    (S : Ú L.É)
    (m : (L.ý S).1) :
    L.ᾤ S
        ((L.Ŭ S).ġ m) =
      L.Ϡ S m := by
  let : ῥ (L.ý S) L.Á :=
    L.ŕ S
  change
    ((Ῥ
        (L.ῥh S).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (L.Ϡ S) (L.ᾚ S)))
      (Α m) = L.Ϡ S m
  rfl
@[simp]
lemma ῧo (L : Ç K)
    (S : Ú L.É)
    (m : (L.ý S).1) :
    ((L.ᾤ S
        ((L.Ŭ S).ġ m) : S) :
          L.É) =
      L.ġ
        ⟨m.1, L.ï S m.2⟩ := by
  rw [Ῠw, Ἆ]
  apply ď L.ġ
  exact è (by rfl)
omit [Æ G] in
lemma ῤr
    (L : Ç K) (S : Ú L.É) :
    (L.ħ S).map L.ġ = S := Subgroup.map_comap_eq_self_of_surjective
    L.ᾙ S
instance Ὺg
    (L : Ç K) (S : Ú L.É)
    [b : S.Normal] :
    ῥ K (L.ý S) :=
  L.ὁ S b
def ℜ (L : Ç K)
    (S : Ú L.É) : Type _ :=
  L.É ⧸ S
instance Ὺv (L : Ç K)
    (S : Ú L.É) [S.Normal] :
    ē (L.ℜ S) := by
  change ē (L.É ⧸ S)
  infer_instance
def Ῠt (L : Ç K)
    (S : Ú L.É) [S.Normal] :
    L.ℜ S ≃* (L.É ⧸ S) :=
  MulEquiv.refl _
def Ῡu (L : Ç K)
    (S : Ú L.É) [S.Normal] :
    L.ℜ S ≃*
      (L.ῤv S ἃ).É := by
  let H := ΰ K L.Á
  let P := L.ħ S
  let π : K.1 →* L.É := L.ġ
  have k : H ≤ P := L.Ϩ S
  have j : P.map π = S := L.ῤr S
  have g : ΰ K (L.ý S) = P :=
    L.ľ S
  letI : H.Normal := L.İ
  letI : P.Normal := L.ΰe S ἃ
  letI : (P.map π).Normal := by rw [j]; infer_instance
  exact (L.Ῠt S).trans
    ((Ῥ j.symm).trans
      ((QuotientGroup.quotientQuotientEquivQuotient H P k).trans
        ((Ῥ g.symm).trans
          (L.ῤv S ἃ).Î.symm)))
end Ç
end
section Representation
variable {G : Type} [ē G] [Í G]
  [Æ G]
namespace Ç
variable {K : Â G}
end Ç
end Representation
section ῒ
variable {G : Type u} [ē G] [Í G] [Æ G]
namespace Ç
variable {K : Â G}
def Ű (L : Ç K)
    (S : Ú L.É) :
    ῤ (L.ý S) L.Á →*
      L.É :=
  S.subtype.comp (L.ᾤ S).toMonoidHom
@[simp]
lemma Ῡb (L : Ç K)
    (S : Ú L.É)
    (m : (L.ý S).1) :
    L.Ű S (Α m) =
      (ñ
        (ΰ K L.Á))
          ⟨m.1, L.ï S m.2⟩ := L.ῧo S m
lemma ῥu (L : Ç K)
    (S : Ú L.É) [Ζ L.É] :
    Ζ
      (ῤ (L.ý S) L.Á) :=
  (L.ᾤ S).isCyclic.2 ἃ
lemma Ῠq (L : Ç K)
    (S : Ú L.É) [S.Normal]
    [Ζ L.É] :
    Ζ
      (ῤ K (L.ý S)) := by
  have d : Ζ (L.É ⧸ S) :=
    isCyclic_of_surjective (ñ S)
      (Ž S)
  exact (L.Ῡu S).isCyclic.1 d
def Ĉ (D : Ã G) (L : Ç K) :
    Ú L.É :=
  (D.Ė K).map
    (ñ (ΰ K L.Á))
omit [Æ G] in
lemma Ῡi (D : Ã G)
    (L : Ç K) : (L.Ĉ D).Normal := (ἃ : (D.Ė K).Normal).map
    (ñ (ΰ K L.Á))
    (Ž
      (ΰ K L.Á))
instance Ὺw (D : Ã G)
    (L : Ç K) : (L.Ĉ D).Normal :=
  L.Ῡi D
def ü (D : Ã G)
    (L : Ç K) : Â G :=
  L.ý (L.Ĉ D)
lemma ᾼ
    (D : Ã G) (L : Ç K) :
    (Ã.Ù.mk (L.ü D) K
      (L.ï (L.Ĉ D))).Ą D := by
  change (Ã.Ù.mk
    (L.ý (L.Ĉ D)) K
    (L.ï (L.Ĉ D))).Ą D
  rw [(Ã.Ù.mk
    (L.ý (L.Ĉ D)) K
    (L.ï (L.Ĉ D))).ů D]
  intro x s
  let k : K.1 := ⟨x, s.1⟩
  have q : k ∈ D.Ė K := s.2
  have d :
      (ñ
        (ΰ K L.Á)) k ∈ L.Ĉ D :=
    ⟨k, q, rfl⟩
  have j : k ∈ L.ħ (L.Ĉ D) := d
  exact ⟨k, j, rfl⟩
lemma ἐ
    (D : Ã G) (L : Ç K) :
    (Ã.Ù.mk L.Á
      (L.ü D)
      (L.ì (L.Ĉ D))).Û D := by
  let S := L.Ĉ D
  let M := L.ü D
  let B := L.ì S
  let E := L.ï S
  change (Ã.Ù.mk L.Á
    (L.ý (L.Ĉ D)) B).Û D
  rw [(Ã.Ù.mk L.Á
    (L.ý (L.Ĉ D)) B).ő D]
  rintro z ⟨x, hxM, rfl⟩
  let C : K.1 := ⟨x, E hxM⟩
  have A : C ∈ L.ħ S := by
    rw [← L.ľ S]
    exact (ä K M E C).2 hxM
  change (ñ
    (ΰ K L.Á)) C ∈
      (D.Ė K).map
        (ñ
          (ΰ K L.Á)) at A
  obtain ⟨i, F, O⟩ := A
  have N :=
    QuotientGroup.eq.mp O
  have J : i.1⁻¹ * x ∈ L.Á.1 := (ä K L.Á L.Ä (i⁻¹ * C)).1 N
  refine ⟨i.1⁻¹ * x, J, ?_⟩
  have j :=
    (D.œ K i).1 F
  simp [j]
end Ç
end ῒ
section Representation
variable {G : Type} [ē G] [Í G]
  [Æ G]
namespace Ç
variable {K : Â G}
lemma ῤw
    (A : Rep ℤ G) (J : Ď A)
    (D : Ã G) (L : Ç K)
    [ῦ (å G) K]
    [Ζ L.É] :
    let S := L.Ĉ D
    let M := L.ý S
    let z := L.ì S
    let k := L.ï S
    let :=
      L.Ľ S
    let :=
      L.ϥ S
    let : ῦ K L.Á := by
      simpa only using L.ě
    Ε
      (Ņ A K M L.Á z k) := by
  dsimp only
  let S := L.Ĉ D
  let M := L.ý S
  let z := L.ì S
  let k := L.ï S
  let : ῥ K L.Á := by
    simpa only using L.İ
  let :=
    L.ὁ S ἃ
  let : ῦ K L.Á := by
    simpa only using L.ě
  let :=
    L.Ľ S
  let :=
    L.ϥ S
  let : Ζ
      (ῤ M L.Á) :=
    L.ῥu S
  let : Ζ
      (ῤ K M) :=
    L.Ῠq S
  obtain ⟨Q, B⟩ := Ω
    (α := L.É)
  obtain ⟨O, H⟩ := Ω
    (α := ῤ M L.Á)
  obtain ⟨P, E⟩ := Ω
    (α := ῤ K M)
  exact ῑ
    A J K M L.Á z k Q B O H P E
end Ç
lemma ΰq
    {S Q α Y B z : Type*}
    [AddGroup S] [AddGroup Q] [AddGroup α]
    [AddGroup Y] [AddGroup B] [AddGroup z]
    (K : S →+ Q) (N : Q →+ α)
    (L : Y →+ B) (k : B →+ z)
    (V : S →+ Y) (r : Q →+ B) (j : α →+ z)
    (C : Function.Exact L k)
    (M : Δ N)
    (I : ∀ q, r (K q) = L (V q))
    (D : ∀ q, k (r q) = j (N q))
    (X : Δ V)
    (β : Δ j) :
    Δ r := by
  intro b
  obtain ⟨δ, η⟩ := β (k b)
  obtain ⟨q, J⟩ := M δ
  have H : k (b - r q) = 0 := by
    calc
      k (b - r q) = k b - k (r q) := map_sub k b (r q)
      _ = k b - j (N q) := by rw [D q]
      _ = k b - j δ := by rw [J]
      _ = k b - k b := by rw [η]
      _ = 0 := sub_self _
  obtain ⟨γ, ζ⟩ := (C (b - r q)).mp H
  obtain ⟨g, ε⟩ := X γ
  refine ⟨K g + q, ?_⟩
  calc
    r (K g + q) = r (K g) + r q := map_add r _ _
    _ = L (V g) + r q := by rw [I g]
    _ = L γ + r q := by rw [ε]
    _ = (b - r q) + r q := by rw [ζ]
    _ = b := sub_add_cancel b (r q)
lemma ῤa
    {η Q θ ι B ζ : Type*}
    [AddGroup η] [AddGroup Q] [AddGroup θ]
    [AddGroup ι] [AddGroup B] [AddGroup ζ]
    (R : η →+ Q) (O : Q →+ θ)
    (N : ι →+ B) (P : B →+ ζ)
    (α : η →+ ι) (r : Q →+ B) (ε : θ →+ ζ)
    (J : Function.Exact R O)
    (H : Function.Exact N P)
    (V : Δ O)
    (U : Ε N)
    (K : ∀ q, r (R q) = N (α q))
    (k : ∀ q, P (r q) = ε (O q))
    (γ : Ϝ α)
    (δ : Ϝ ε) :
    Ϝ r := by
  refine ⟨?_, ΰq
    R O N P α r ε H V K k γ.2 δ.2⟩
  rw [injective_iff_map_eq_zero]
  intro q M
  have L : P (r q) = 0 := by rw [M, map_zero]
  have S : ε (O q) = 0 := by
    rw [← k q]
    exact L
  have C : O q = 0 := by
    apply δ.1
    simpa using S
  obtain ⟨β, κ⟩ := (J q).mp C
  have D : N (α β) = 0 := by
    calc
      N (α β) = r (R β) := (K β).symm
      _ = r q := by rw [κ]
      _ = 0 := M
  have X : α β = 0 := by
    apply U
    simpa using D
  have Y : β = 0 := by
    apply γ.1
    simpa using X
  rw [← κ, Y, map_zero]
end Representation
section
variable {G : Type} [ē G] [Í G]
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
lemma ᾷ
    (v : Ò D A)
    (K L S : Ü G)
    (x : L.Á.1 ≤ K.Á.1)
    (z : S.Á.1 ≤ K.Á.1)
    (Y : (Ã.Ù.mk
      L.Á K.Á x).Û D)
    [I : ῦ K.Á L.Á]
    [ῦ K.Á S.Á]
    (q :
      ((Ã.ß.ĳ
        S.Á K.Á z).È D : ℕ) = 1)
    (k : ℕ)
    (F : Å A S.Á)
    (O : Å A L.Á)
    (X : v.ĸ S F)
    (Z : v.ĸ L O)
    (Q :
      ĉ A K.Á L.Á x
          (Ì A K.Á S.Á z (k • F)) = 0) :
    ∃ w : v.ł L,
      Ì A K.Á L.Á x (k • O + w.1) =
        Ì A K.Á S.Á z (k • F) := by
  obtain ⟨b, δ⟩ :=
    (ś
      A K.Á L.Á x _).1 Q
  let W : æ G :=
    { Á := L
      Ê := K
      Ä := x
      ă := I }
  let M :=
    æ.ĳ S.Á K z
  have U : v.é L b = k • v.Ξ := by
    apply è
    have β := v.ŏ W b
    have γ := v.ŏ M (k • F)
    have P : W.Û D := by
      simpa [W, æ.Û,
        æ.Ö] using Y
    have J : (W.È D : ℕ) = 1 :=
      W.Ö.ŵ
        D P
    change (W.È D : ℕ) •
        ((v.é L b : v.ù) : ú) =
      ((v.é K (Ì A K.Á L.Á x b) :
        v.ù) : ú) at β
    rw [J, one_nsmul] at β
    have hSigmaResidue' : (M.È D : ℕ) = 1 := by
      let C :=
        Ã.ß.ĳ S.Á K.Á z
      have H :
          C.toÙ.ĕ D = 1 := by
        exact (C.Ἇ D).trans (by rw [q]; simp)
      apply Nat.cast_injective (R := ῂ)
      unfold æ.È
      rw [← M.Ö.Ἇ D]
      simpa [M, C, æ.Ö,
        æ.ĳ,
        Ã.ß.toÙ,
        Ã.ß.ĳ] using H
    change (M.È D : ℕ) •
        ((v.é S (k • F) : v.ù) : ú) =
      ((v.é K
        (Ì A K.Á S.Á z (k • F)) :
          v.ù) : ú) at γ
    rw [hSigmaResidue', one_nsmul] at γ
    calc
      ((v.é L b : v.ù) : ú) =
          ((v.é K (Ì A K.Á L.Á x b) :
            v.ù) : ú) := β
      _ = ((v.é K
          (Ì A K.Á S.Á z (k • F)) :
            v.ù) : ú) := by rw [δ]
      _ = ((v.é S (k • F) : v.ù) : ú) := γ.symm
      _ = ((k • v.Ξ : v.ù) : ú) := by
        congr 1
        rw [map_nsmul, X]
  let α : Å A L.Á := b - k • O
  have ε : v.é L α = 0 := by
    rw [map_sub, map_nsmul, U, Z, sub_self]
  let w : v.ł L :=
    ⟨α, (v.ź L α).2 ε⟩
  refine ⟨w, ?_⟩
  calc
    Ì A K.Á L.Á x (k • O + w.1) =
        Ì A K.Á L.Á x b := by
      congr 1
      apply è
      dsimp [w, α]
      abel
    _ = Ì A K.Á S.Á z (k • F) := δ
lemma ᾇ
    (v : Ò D A)
    (E : æ G)
    (g : ῥ E.Ê.Á E.Á.Á)
    (q : ῤ E.Ê.Á E.Á.Á)
    (a : (ë A E.Ê.Á E.Á.Á
      E.Ä g).V) :
    v.é E.Á
        (â A E.Ê.Á E.Á.Á
          E.Ä g
          ((ë A E.Ê.Á E.Á.Á
            E.Ä g).ρ q a)) =
      v.é E.Á
        (â A E.Ê.Á E.Á.Á
          E.Ä g a) := by
  let := g
  refine Quotient.inductionOn' q ?_
  intro r
  let s :=
    â A E.Ê.Á E.Á.Á
      E.Ä g a
  have j :
      â A E.Ê.Á E.Á.Á
          E.Ä g
          ((ë A E.Ê.Á E.Á.Á
            E.Ä g).ρ
            (Α r) a) =
        ř A E.Ê.Á E.Á.Á E.Ä
          g r s := by
    apply è
    rfl
  rw [j]
  exact v.ὶ E g r s
lemma ΰx
    (D : Ď A)
    (E : æ G)
    (d : ῥ E.Ê.Á E.Á.Á)
    (g : ῤ E.Ê.Á E.Á.Á)
    (F : ∀ q, q ∈ Β g)
    (u w : Å A E.Á.Á)
    (k : Ì A E.Ê.Á E.Á.Á E.Ä w =
      Ì A E.Ê.Á E.Á.Á E.Ä u) :
    let M := ë A E.Ê.Á E.Á.Á
      E.Ä d
    ∃ a : M.V,
      M.ρ g a - a =
        (â A E.Ê.Á E.Á.Á
          E.Ä d).symm
          (w - u) := by
  let := d
  let := E.ă
  let := ö
    (ῤ E.Ê.Á E.Á.Á)
  let M := ë A E.Ê.Á E.Á.Á
    E.Ä d
  let z :=
    (â A E.Ê.Á E.Á.Á
      E.Ä d).symm (w - u)
  have j : M.norm.hom z = 0 := by
    apply è
    calc
      (M.norm.hom z).1 =
          ((Ì A E.Ê.Á E.Á.Á E.Ä (w - u) :
            Å A E.Ê.Á) : A.V) :=
        Ł A E.Ê.Á E.Á.Á
          E.Ä d z
      _ = ((Ì A E.Ê.Á E.Á.Á E.Ä w -
          Ì A E.Ê.Á E.Á.Á E.Ä u :
            Å A E.Ê.Á) : A.V) := by
        rw [map_sub]
      _ = 0 := by rw [k, sub_self]; rfl
  let C : ÿ E.Ê :=
    { Á := E.Á.Á
      Ä := E.Ä
      İ := d
      ě := E.ă
      ἑ := g
      ἡ := F }
  have B : ᾄ (ė M (-1)) := by
    simpa [C,
      ÿ.ĩ] using
        D.ῦp E.Ê C
  obtain ⟨a, H⟩ :=
    î.ϝ
      M g F B z j
  exact ⟨a, H⟩
end Ò
end
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ç
def ţ
    {K : Â G}
    (M L : Ç K)
    (a : M.Á.1 ≤ L.Á.1) :
    M.É →* L.É :=
  L.Î.symm.toMonoidHom.comp
    ((í
      K L.Á M.Á a L.Ä).comp
        M.Î.toMonoidHom)
def Ϻ
    (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (k : M.Á.1 ≤ E.Á.1) :
    let m := M.ü D
    (ῤ m M.Á) →
      (E.Ê.1 ⧸ E.Φ) := by
  let S := M.Ĉ D
  let m := M.ü D
  let p : M.Á.1 ≤ m.1 :=
    M.ì S
  let g : m.1 ≤ E.Ê.1 :=
    M.ï S
  exact ῷ
    (fun x : m.1 ↦
      (⟨x.1, g x.2⟩ : E.Ê.1))
    (by
      intro x y j
      rw [Ϧ] at j ⊢
      exact k j)
lemma Ἂ
    (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (L : M.Á.1 ≤ E.Á.1)
    (N : E.Û D)
    (B : ∀ i : E.Ê.1,
      i ∈ D.Ė E.Ê →
      i.1 ∈ E.Á.1 → i.1 ∈ M.Á.1) :
    Ϝ (M.Ϻ D E L) := by
  let S := M.Ĉ D
  let ξ := M.ü D
  let ρ : M.Á.1 ≤ ξ.1 :=
    M.ì S
  let T : ξ.1 ≤ E.Ê.1 :=
    M.ï S
  constructor
  · intro x y δ
    refine Quotient.inductionOn₂' x y ?_ δ
    intro a b μ
    apply Quotient.sound'
    rw [Ϧ]
    let W : E.Ê.1 := ⟨a.1, T a.2⟩
    let Y : E.Ê.1 := ⟨b.1, T b.2⟩
    let z := W⁻¹ * Y
    have U : W⁻¹ * Y ∈ E.Φ := QuotientGroup.leftRel_apply.mp (Quotient.exact' μ)
    have η : z.1 ∈ E.Á.1 :=
      (ä E.Ê E.Á E.Ä z).1 U
    have ζ : W ∈ M.ħ S := by
      rw [← M.ľ S]
      exact (ä E.Ê ξ T W).2 a.2
    have ε : Y ∈ M.ħ S := by
      rw [← M.ľ S]
      exact (ä E.Ê ξ T Y).2 b.2
    have V : z ∈ M.ħ S :=
      (M.ħ S).mul_mem
        ((M.ħ S).inv_mem ζ) ε
    change (ñ
      (ΰ E.Ê M.Á)) z ∈
        (D.Ė E.Ê).map
          (ñ
            (ΰ E.Ê M.Á)) at V
    obtain ⟨i, F, ν⟩ := V
    have J :=
      QuotientGroup.eq.mp ν
    have hizM' :=
      (ä E.Ê M.Á M.Ä (i⁻¹ * z)).1 J
    have θ : i.1 ∈ E.Á.1 := by
      have C := E.Á.1.mul_mem η
        (E.Á.1.inv_mem (L hizM'))
      simpa [mul_inv_rev, mul_assoc] using C
    have Z := B i F θ
    have α : z.1 ∈ M.Á.1 := by
      have C := M.Á.1.mul_mem Z hizM'
      simpa [mul_assoc] using C
    exact α
  · intro x
    refine Quotient.inductionOn' x ?_
    intro k
    have A : D.Þ k.1 ∈
        E.Ê.1.map D.Þ.1 := ⟨k.1, k.2, rfl⟩
    obtain ⟨e, κ, j⟩ :=
      (E.ő D).1 N A
    let X : E.Á.1 := ⟨e, κ⟩
    let β : E.Ê.1 := ĥ E.Ä X
    let i : E.Ê.1 := k * β⁻¹
    have F : i ∈ D.Ė E.Ê := by
      change D.Þ i.1 = 1
      dsimp [i, β, X]
      rw [map_mul, map_inv]
      change D.Þ k.1 * (D.Þ e)⁻¹ = 1
      change D.Þ e = D.Þ k.1 at j
      rw [j]
      simp
    have ι : (ñ
        (ΰ E.Ê M.Á)) i ∈ S :=
      ⟨i, F, rfl⟩
    have γ : i ∈ M.ħ S := ι
    let ο : ξ.1 := ⟨i.1, ⟨i, γ, rfl⟩⟩
    refine ⟨Α ο, ?_⟩
    apply Quotient.sound'
    rw [Ϧ]
    change (i⁻¹ * k).1 ∈ E.Á.1
    simpa [i, β, X, mul_inv_rev, mul_assoc] using X.2
def Ἷ
    (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (s : M.Á.1 ≤ E.Á.1)
    (m : E.Û D)
    (k : ∀ i : E.Ê.1,
      i ∈ D.Ė E.Ê →
      i.1 ∈ E.Á.1 → i.1 ∈ M.Á.1) :
    let a := M.ü D
    (ῤ a M.Á) ≃
      E.Ϥ :=
  Equiv.ofBijective (M.Ϻ D E s)
    (M.Ἂ
      D E s m k)
def ΰy
    (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (z : M.Á.1 ≤ E.Á.1)
    [ῥ E.Ê E.Á]
    (C : E.Û D)
    (k : ∀ i : E.Ê.1,
      i ∈ D.Ė E.Ê →
      i.1 ∈ E.Á.1 → i.1 ∈ M.Á.1) :
    let S := M.Ĉ D
    let N := M.Ŭ S
    letI : ῥ (M.ü D) M.Á :=
      N.İ
    letI : ē E.Ϥ := by
      change ē
        (ῤ E.Ê E.Á)
      infer_instance
    N.É ≃*
      E.Ϥ := by
  let S := M.Ĉ D
  let L := M.ü D
  let N := M.Ŭ S
  let A : L.1 ≤ E.Ê.1 :=
    M.ï S
  letI : ῥ L M.Á := N.İ
  letI : ē E.Ϥ := by
    change ē
      (ῤ E.Ê E.Á)
    infer_instance
  let r : N.É →*
      E.Ϥ :=
    ῴ
      (ΰ L M.Á)
      (ΰ E.Ê E.Á)
      (ĥ A)
      (by
        intro m F
        exact z F)
  apply MulEquiv.ofBijective r
  have H : (r : N.É →
      E.Ϥ) =
      M.Ϻ D E z := by
    funext x
    refine Quotient.inductionOn' x ?_
    intro m
    rfl
  rw [H]
  exact M.Ἂ
    D E z C k
lemma Ἴ
    (A : Rep ℤ G) (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (q : M.Á.1 ≤ E.Á.1)
    (k : E.Û D)
    (j : ∀ i : E.Ê.1,
      i ∈ D.Ė E.Ê →
      i.1 ∈ E.Á.1 → i.1 ∈ M.Á.1)
    (a : Å A E.Á)
    (r : let s := M.ü D
      ῤ s M.Á) :
    let s := M.ü D
    let g : M.Á.1 ≤ s.1 :=
      M.ì (M.Ĉ D)
    Ñ A s M.Á g
        (Ï A E.Á M.Á q a) r =
      Ñ A E.Ê E.Á E.Ä a
        (M.Ἷ
          D E q k j r) := by
  let S := M.Ĉ D
  let s := M.ü D
  let g : M.Á.1 ≤ s.1 :=
    M.ì S
  let v : s.1 ≤ E.Ê.1 :=
    M.ï S
  refine Quotient.inductionOn' r ?_
  intro x
  rfl
lemma ἠ
    (A : Rep ℤ G) (D : Ã G) [Æ G]
    (E : Ã.ß G)
    (M : Ç E.Ê)
    (j : M.Á.1 ≤ E.Á.1)
    (k : E.Û D)
    (d : ∀ i : E.Ê.1,
      i ∈ D.Ė E.Ê →
      i.1 ∈ E.Á.1 → i.1 ∈ M.Á.1)
    (a : Å A E.Á) :
    let w := M.ü D
    let f : M.Á.1 ≤ w.1 :=
      M.ì (M.Ĉ D)
    let z : w.1 ≤ E.Ê.1 :=
      M.ï (M.Ĉ D)
    letI : ῦ w M.Á :=
      M.Ľ (M.Ĉ D)
    Ì A w M.Á f
        (Ï A E.Á M.Á j a) =
      Ï A E.Ê w z
        (Ì A E.Ê E.Á E.Ä a) := by
  let S := M.Ĉ D
  let w := M.ü D
  let f : M.Á.1 ≤ w.1 :=
    M.ì S
  let z : w.1 ≤ E.Ê.1 :=
    M.ï S
  let v : ῦ w M.Á :=
    M.Ľ S
  let : ῦ E.Ê E.Á :=
    E.ă
  let e : (ῤ w M.Á) ≃
      (ῤ E.Ê E.Á) :=
    M.Ἷ
      D E.toÙ j k d
  apply è
  let : ὲ
      (ῤ w M.Á) :=
    ö _
  let : ὲ
      (ῤ E.Ê E.Á) :=
    ö _
  change (∑ r, Ñ A w M.Á f
      (Ï A E.Á M.Á j a) r) =
    ∑ q, Ñ A E.Ê E.Á E.Ä a q
  calc
    ∑ r, Ñ A w M.Á f
        (Ï A E.Á M.Á j a) r =
      ∑ r, Ñ A E.Ê E.Á E.Ä a (e r) := by
        apply Fintype.sum_congr
        intro r
        exact M.Ἴ
          A D E.toÙ j k d a r
    _ = ∑ q, Ñ A E.Ê E.Á E.Ä a q :=
      e.sum_comp (Ñ A E.Ê E.Á E.Ä a)
lemma ῠ
    (D : Ã G) [Æ G]
    (E : Ã.Ù G)
    (M : Ç E.Ê)
    (j : M.Á.1 ≤ E.Á.1)
    (K : (D.ὰ E.Á).1 ≤ M.Á.1)
    [ῥ E.Ê E.Á]
    (g t : ῤ E.Ê M.Á)
    (F : í
        E.Ê E.Á M.Á j E.Ä g =
      í
        E.Ê E.Á M.Á j E.Ä t) :
    Commute g t := by
  rw [Commute]
  let a : E.Ê.1 := ύ g
  let b : E.Ê.1 := ύ t
  have J : (ñ
      (ΰ E.Ê M.Á)) a = g :=
    ά g
  have O : (ñ
      (ΰ E.Ê M.Á)) b = t :=
    ά t
  have x :
      (ñ
        (ΰ E.Ê E.Á)) (a * b) =
      (ñ
        (ΰ E.Ê E.Á)) (b * a) := by
    rw [map_mul, map_mul]
    have U : (ñ
        (ΰ E.Ê E.Á)) a =
        í
          E.Ê E.Á M.Á j E.Ä g := by
      exact ď (í
        E.Ê E.Á M.Á j E.Ä) J
    have P : (ñ
        (ΰ E.Ê E.Á)) b =
        í
          E.Ê E.Á M.Á j E.Ä t := by
      exact ď (í
        E.Ê E.Á M.Á j E.Ä) O
    rw [U, P, F]
  let z : E.Ê.1 := (a * b)⁻¹ * (b * a)
  have R : z ∈ ΰ E.Ê E.Á :=
    QuotientGroup.eq.mp x
  have hzE' : z.1 ∈ E.Á.1 :=
    (ä E.Ê E.Á E.Ä z).1 R
  have k : D.Þ z.1 = 1 := by
    dsimp [z]
    rw [map_mul, map_inv, map_mul, map_mul]
    apply ĵ
    change -((D.Þ a.1).toAdd + (D.Þ b.1).toAdd) +
        ((D.Þ b.1).toAdd + (D.Þ a.1).toAdd) = 0
    abel
  have L : z.1 ∈ M.Á.1 :=
    K ⟨hzE', k⟩
  have T : z ∈ ΰ E.Ê M.Á :=
    (ä E.Ê M.Á M.Ä z).2 L
  calc
    g * t = (ñ
        (ΰ E.Ê M.Á)) (a * b) := by
      rw [map_mul, J, O]
    _ = (ñ
        (ΰ E.Ê M.Á)) (b * a) :=
      QuotientGroup.eq.mpr T
    _ = t * g := by rw [map_mul, J, O]
lemma ΰc
    (A : Rep ℤ G) (E : Ã.Ù G)
    (M : Ç E.Ê)
    (j : M.Á.1 ≤ E.Á.1)
    [ῥ E.Ê E.Á]
    (a : Å A E.Á)
    (g t : ῤ E.Ê M.Á)
    (B : í
        E.Ê E.Á M.Á j E.Ä g =
      í
        E.Ê E.Á M.Á j E.Ä t) :
    Ñ A E.Ê M.Á M.Ä
        (Ï A E.Á M.Á j a) g =
      Ñ A E.Ê M.Á M.Ä
        (Ï A E.Á M.Á j a) t := by
  refine Quotient.inductionOn₂' g t ?_ B
  intro x y C
  simp
  have z :=
    QuotientGroup.eq.mp C
  let e : E.Á.1 := ⟨(x⁻¹ * y).1, z⟩
  have D : y = x * ĥ E.Ä e := by
    apply è
    simp [e]
  rw [D]
  change A.ρ x.1 a.1 = A.ρ (x.1 * e.1) a.1
  rw [map_mul]
  change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ e.1 a.1)
  rw [a.2 e]
end Ç
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ã
lemma ϓ
    (D : Ã G)
    (K : Ó D) (L : ň K.Á)
    (V : L.Û D)
    (q : L.É) :
    ∃ σ : D.á K L.Á L.Ä,
      D.ò K L.Á L.Ä σ = 1 ∧
      L.Î.symm
        (D.ī K L.Á L.Ä σ) = q := by
  let φ := D.ϒ K L.Á L.Ä
  let S := D.ī K L.Á L.Ä φ
  let J := L.Î q
  obtain ⟨s, Z⟩ := Ž
    (ΰ K.Á L.Á) (J * S⁻¹)
  have F : D.Þ s.1 ∈
      K.Á.1.map D.Þ.1 := ⟨s.1, s.2, rfl⟩
  have P :=
    (L.ő D).1 V F
  obtain ⟨l, X, C⟩ := P
  let Y : L.Á.1 := ⟨l, X⟩
  let W := ĥ L.Ä Y
  let i := s * W⁻¹
  let t :=
    Α i * φ.1
  have B : D.ô K i = 1 := by
    change i ∈ (D.ô K).1.ker
    rw [D.Ἒ K]
    change D.Þ i.1 = 1
    dsimp [i, W, Y]
    rw [map_mul, map_inv]
    rw [← C]
    simp
  have A : D.ą K L.Á L.Ä t =
      (Ý (1 : ú) : Ŋ) ^ (1 : ℕ) := by
    rw [map_mul, D.ἓ, B, one_mul]
    calc
      D.ą K L.Á L.Ä φ.1 =
          (Ý (1 : ú) : Ŋ) ^
              D.ò K L.Á L.Ä φ :=
        D.ı K L.Á L.Ä φ
      _ = (Ý (1 : ú) : Ŋ) ^ (1 : ℕ) := by
        rw [D.ὺ]
  let σ : D.á K L.Á L.Ä :=
    ⟨t, 1, Nat.one_pos, A⟩
  have O : D.ò K L.Á L.Ä σ = 1 := by
    apply Ϯ
    exact ((D.ı
      K L.Á L.Ä σ).symm).trans A
  refine ⟨σ, O, ?_⟩
  apply L.Î.injective
  rw [MulEquiv.apply_symm_apply]
  change D.Ŕ K.Á L.Á L.Ä
      (Α i * φ.1) = J
  rw [map_mul, D.Ῠh]
  have z :
      (Α i :
        ῤ K.Á L.Á) =
        Α s := by
    dsimp [i]
    change (ñ (ΰ K.Á L.Á))
        (s * W⁻¹) =
      (ñ (ΰ K.Á L.Á)) s
    rw [map_mul, map_inv]
    have U :
        (ñ (ΰ K.Á L.Á)) W = 1 := by
      apply (ş _).2
      exact Y.2
    rw [U, inv_one, mul_one]
  rw [z]
  change (ñ (ΰ K.Á L.Á)) s * S = J
  rw [Z]
  simp [S]
def Ő
    (D : Ã G)
    (K : Ó D) (L : ň K.Á)
    (b : L.Û D)
    (q : L.É) :
    D.á K L.Á L.Ä :=
  Ὺ
    (D.ϓ
      K L b q)
@[simp]
lemma Ἡ
    (D : Ã G)
    (K : Ó D) (L : ň K.Á)
    (d : L.Û D)
    (q : L.É) :
    D.ò K L.Á L.Ä
      (D.Ő
        K L d q) = 1 := (Ῡ
    (D.ϓ
      K L d q)).1
@[simp]
lemma Ἕ
    (D : Ã G)
    (K : Ó D) (L : ň K.Á)
    (d : L.Û D)
    (q : L.É) :
    L.Î.symm
        (D.ī K L.Á L.Ä
          (D.Ő
            K L d q)) = q := (Ῡ
    (D.ϓ
      K L d q)).2
lemma ϳ
    (D : Ã G)
    (K : Ó D) (L : ň K.Á)
    (d : L.Û D)
    (q : L.É) :
    D.ī K L.Á L.Ä
        (D.Ő
          K L d q) =
      L.Î q := by
  apply L.Î.symm.injective
  exact
    D.Ἕ
      K L d q
def Õ
    (D : Ã G)
    (K : Ó D)
    (L : Ç K.Á)
    (a : L.Û D)
    (q : L.É) :
    D.á K L.Á L.Ä :=
  D.Ő
    K L.ϗ
      (L.Ϗ D a)
      (L.Ϫ q)
@[simp]
lemma Ų
    (D : Ã G)
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É) :
    D.ò K L.Á L.Ä
      (D.Õ
        K L d q) = 1 := D.Ἡ
    K L.ϗ
      (L.Ϗ D d)
      (L.Ϫ q)
@[simp]
lemma Ἀ
    (D : Ã G)
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É) :
    L.Î.symm
        (D.ī K L.Á L.Ä
          (D.Õ
            K L d q)) = q := by
  apply L.Î.injective
  rw [L.Î.apply_symm_apply]
  have h :=
    D.ϳ
      K L.ϗ
        (L.Ϗ D d)
        (L.Ϫ q)
  change
    D.ī K L.Á L.Ä
        (D.Ő
          K L.ϗ
            (L.Ϗ D d)
            (L.Ϫ q)) =
      L.Î q at h
  exact h
lemma Ŗ
    (D : Ã G)
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É) :
    D.ī K L.Á L.Ä
        (D.Õ
          K L d q) =
      L.Î q := by
  apply L.Î.symm.injective
  exact
    D.Ἀ
      K L d q
def à
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (k : L.Û D)
    (q : L.É) :
    Ç K.Á := by
  let σ := D.Õ
    K L k q
  let :=
    L.ě
  let j := D.Ϸ K L.Á L.Ä σ
  let n := D.ϖ K.Á L.Á L.Ä
  let C := j.Χ n
  let :=
    D.Š K.Á L.Á L.Ä
  let M := C.ἕ
  exact
    { Á := M.Á
      Ä := M.Ä
      İ := Ā.Ῠg C
      ě := M.ě }
lemma Ĕ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (f : L.Û D)
    (q : L.É) :
    (D.à
      K L f q).Á.1 ≤ L.Á.1 := by
  let σ := D.Õ
    K L f q
  let :=
    L.ě
  let d := D.Ϸ K L.Á L.Ä σ
  let j := D.ϖ K.Á L.Á L.Ä
  let C := d.Χ j
  let :=
    D.Š K.Á L.Á L.Ä
  exact C.ῤh.trans
    (Ā.Ῡo d j)
lemma Ŏ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (f : L.Û D)
    (q : L.É) :
    (D.à
      K L f q).Á.1 ≤
      (D.Ø K L.Á L.Ä
        (D.Õ
          K L f q)).1 := by
  let σ := D.Õ
    K L f q
  let :=
    L.ě
  let d := D.Ϸ K L.Á L.Ä σ
  let j := D.ϖ K.Á L.Á L.Ä
  let C := d.Χ j
  let :=
    D.Š K.Á L.Á L.Ä
  exact C.ῤh.trans
    (Ā.Ῡv d j)
lemma ċ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (f : L.Û D)
    (q : L.É) :
    (D.į L.Á).1 ≤
      (D.à
        K L f q).Á.1 := by
  let σ := D.Õ
    K L f q
  let :=
    L.ě
  let d := D.Ϸ K L.Á L.Ä σ
  let j := D.ϖ K.Á L.Á L.Ä
  let C := d.Χ j
  let :=
    D.Š K.Á L.Á L.Ä
  exact (C.ἕ).Κ
end Ã
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ã
def ū
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (j : L.Û D)
    (q : L.É) :
    let M := D.à
      K L j q
    let S := M.Ĉ D
    let N := M.Ŭ S
    let :=
      N.İ
    N.É ≃* L.É := by
  let M := D.à
    K L j q
  let z := D.Ĕ
    K L j q
  have k : ∀ i : K.Á.1,
      i ∈ D.Ė K.Á →
      i.1 ∈ L.Á.1 → i.1 ∈ M.Á.1 := by
    intro i A B
    apply D.ċ
      K L j q
    exact ⟨B, (D.œ K.Á i).1 A⟩
  letI : ῥ K.Á L.Á := L.İ
  let w := L.Ö.toÙ
  letI : ῥ w.Ê w.Á := by
    change ῥ K.Á L.Á
    exact L.İ
  letI : ē w.Ϥ := by
    change ē
      (ῤ K.Á L.Á)
    infer_instance
  exact (M.ΰy
    D w
      z j k).trans
      L.Î.symm
lemma ῦv
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (f : L.Û D)
    (q : L.É) :
  let M := D.à
    K L f q
  let N := M.Ŭ (M.Ĉ D)
  (N.Ö.Þ : ℕ) =
    (L.Ö.Þ : ℕ) := by
  let M := D.à
    K L f q
  let S := M.Ĉ D
  let g := M.ü D
  let j : M.Á.1 ≤ g.1 :=
    M.ì S
  let N := M.Ŭ S
  let E := L.Ö
  let e := D.ū
    K L f q
  calc
    (N.Ö.Þ : ℕ) =
        (ΰ g M.Á).index :=
      N.Ö.Ţ.symm
    _ = ģ N.É :=
      Ρ (ΰ g M.Á)
    _ = ģ L.É :=
      ῲ e.toEquiv
    _ = (ΰ K.Á L.Á).index :=
      (Ρ (ΰ K.Á L.Á)).symm
    _ = (E.Þ : ℕ) :=E.Ţ
def ĺ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (g : L.Û D)
    (q : L.É) :
    let M := D.à
      K L g q
    let S := M.Ĉ D
    let N := M.Ŭ S
    let :=
      N.İ
    N.É := (D.ū
    K L g q).symm q
@[simp]
lemma ἔ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É) :
    D.ū K L d q
      (D.ĺ
        K L d q) = q := MulEquiv.apply_symm_apply _ q
lemma ΰm
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É)
    (k : ∀ x, x ∈ Β q) :
    ∀ x, x ∈ Β
      (D.ĺ
        K L d q) := by
  let e := D.ū
    K L d q
  let g := D.ĺ
    K L d q
  intro x
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (k (e x))
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨n, ?_⟩
  apply e.injective
  rw [map_zpow,
    D.ἔ, hn]
end Ã
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ã
def Ů
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (g : L.Û D)
    (q : L.É) :
    (D.à
      K L g q).É := by
  let σ := D.Õ
    K L g q
  let M := D.à
    K L g q
  let := M.İ
  have j : D.Ô K.Á L.Á L.Ä ≤
      ΰ K.Á M.Á := by
    intro x k
    apply (ä K.Á M.Á M.Ä x).2
    apply D.ċ
      K L g q
    exact ⟨(ä K.Á L.Á L.Ä x).1 k.1,
      (D.œ K.Á x).1 k.2⟩
  let r :=
    ῴ
      (D.Ô K.Á L.Á L.Ä)
      (ΰ K.Á M.Á)
      (MonoidHom.id K.Á.1) j
  exact M.Î.symm (r σ.1)
@[simp]
lemma ὄ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (k : L.Û D)
    (q : L.É) :
    let M := D.à
      K L k q
    let B := D.Ĕ
      K L k q
    M.ţ L B
      (D.Ů
        K L k q) = q := by
  let σ := D.Õ
    K L k q
  let M := D.à
    K L k q
  let B := D.Ĕ
    K L k q
  let : ῥ K.Á M.Á := M.İ
  have C : D.Ô K.Á L.Á L.Ä ≤
      ΰ K.Á M.Á := by
    intro x F
    apply (ä K.Á M.Á M.Ä x).2
    apply D.ċ
      K L k q
    exact ⟨(ä K.Á L.Á L.Ä x).1 F.1,
      (D.œ K.Á x).1 F.2⟩
  let r : (K.Á.1 ⧸
      D.Ô K.Á L.Á L.Ä) →*
      (ῤ K.Á M.Á) :=
    ῴ
      (D.Ô K.Á L.Á L.Ä)
      (ΰ K.Á M.Á)
      (MonoidHom.id K.Á.1) C
  change L.Î.symm
      (í K.Á L.Á M.Á B L.Ä
        (r σ.1)) = q
  apply L.Î.injective
  rw [MulEquiv.apply_symm_apply]
  have A : ∀ z : K.Á.1 ⧸
      D.Ô K.Á L.Á L.Ä,
      í K.Á L.Á M.Á B L.Ä (r z) =
        D.Ŕ K.Á L.Á L.Ä z := by
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    rfl
  exact (A σ.1).trans
    (D.Ŗ
      K L k q)
@[simp]
lemma ϴ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (j : L.Û D)
    (q : L.É) :
    let M := D.à
      K L j q
    let S := M.Ĉ D
    let z := D.Ĕ
      K L j q
    M.ţ L z
      (M.Ű S
        (D.ĺ
          K L j q)) = q := by
  let M := D.à
    K L j q
  let S := M.Ĉ D
  let z := D.Ĕ
    K L j q
  let e := D.ū
    K L j q
  let g := D.ĺ
    K L j q
  have k : ∀ x,
      M.ţ L z
        (M.Ű S x) = e x := by
    intro x
    refine Quotient.inductionOn' x ?_
    intro m
    rw [M.Ῡb S m]
    dsimp [e, ū]
    rfl
  exact (k g).trans
    (D.ἔ K L j q)
lemma ᾟ
    (D : Ã G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (f : L.Û D)
    (q : L.É) :
    let M := D.à
      K L f q
    let S := M.Ĉ D
    Commute
      (M.Ű S
        (D.ĺ
          K L f q))
      (D.Ů
        K L f q) := by
  let M := D.à
    K L f q
  let S := M.Ĉ D
  let F := D.Ĕ
    K L f q
  let g := D.ĺ
    K L f q
  let t := D.Ů
    K L f q
  let H : Ã.Ù G := {
    Á := L.Á
    Ê := K.Á
    Ä := L.Ä }
  let := L.İ
  have k :
      M.ţ L F (M.Ű S g) =
        M.ţ L F t := by
    rw [D.ϴ,
      D.ὄ]
  have A :
      í K.Á L.Á M.Á F L.Ä
          (M.Î (M.Ű S g)) =
        í K.Á L.Á M.Á F L.Ä
          (M.Î t) := by
    apply L.Î.symm.injective
    simpa [Ç.ţ] using k
  have z := M.ῠ
    D H F
    (D.ċ
      K L f q)
    (M.Î (M.Ű S g))
    (M.Î t) A
  rw [Commute]
  apply M.Î.injective
  simpa using z.eq
lemma ῤf
    (D : Ã G) (A : Rep ℤ G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (j : L.Û D)
    (q : L.É)
    (a : Å A
      (D.Ø K L.Á L.Ä
        (D.Õ
          K L j q))) :
    let σ := D.Õ
      K L j q
    let B := D.Ø K L.Á L.Ä σ
    let M := D.à
      K L j q
    let z :=
      D.Ŏ
        K L j q
    Ñ A K.Á M.Á M.Ä
        (Ï A B M.Á z a)
        (M.Î
          (D.Ů
            K L j q)) =
      (Ï A B M.Á z a).1 := by
  let σ := D.Õ
    K L j q
  let B := D.Ø K L.Á L.Ä σ
  let M := D.à
    K L j q
  let z :=
    D.Ŏ
      K L j q
  let : ῥ K.Á M.Á := M.İ
  have O : D.Ô K.Á L.Á L.Ä ≤
      ΰ K.Á M.Á := by
    intro x J
    apply (ä K.Á M.Á M.Ä x).2
    apply D.ċ
      K L j q
    exact ⟨(ä K.Á L.Á L.Ä x).1 J.1,
      (D.œ K.Á x).1 J.2⟩
  let r : (K.Á.1 ⧸
      D.Ô K.Á L.Á L.Ä) →*
      (ῤ K.Á M.Á) :=
    ῴ
      (D.Ô K.Á L.Á L.Ä)
      (ΰ K.Á M.Á)
      (MonoidHom.id K.Á.1) O
  change Ñ A K.Á M.Á M.Ä
      (Ï A B M.Á z a) (r σ.1) = _
  let x : K.Á.1 := ύ σ.1
  have J : (Α x :
      K.Á.1 ⧸
        D.Ô K.Á L.Á L.Ä) = σ.1 :=
    ά σ.1
  rw [← J]
  change A.ρ x.1 a.1 = a.1
  have E : (Α x :
      K.Á.1 ⧸
        D.Ô K.Á L.Á L.Ä) ∈
      (D.Ĝ K L.Á L.Ä σ).1 := by
    rw [J]
    exact (D.ų K L.Á L.Ä σ).2
  let F : B.1 :=
    ⟨x.1, ⟨x, E, rfl⟩⟩
  exact a.2 F
lemma ῥe
    (D : Ã G) (A : Rep ℤ G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É)
    (a : Å A L.Á) :
    let M := D.à
      K L d q
    let S := M.Ĉ D
    let f := D.Ĕ
      K L d q
    Ñ A K.Á M.Á M.Ä
        (Ï A L.Á M.Á f a)
        (M.Î
          (M.Ű S
            (D.ĺ
              K L d q))) =
      Ñ A K.Á M.Á M.Ä
        (Ï A L.Á M.Á f a)
        (M.Î
          (D.Ů
            K L d q)) := by
  let M := D.à
    K L d q
  let S := M.Ĉ D
  let f := D.Ĕ
    K L d q
  let k : Ã.Ù G := {
    Á := L.Á
    Ê := K.Á
    Ä := L.Ä }
  let := L.İ
  apply M.ΰc A k f
  apply L.Î.symm.injective
  simpa [Ç.ţ] using
    (show M.ţ L f
        (M.Ű S
          (D.ĺ
            K L d q)) =
      M.ţ L f
        (D.Ů
          K L d q) by
      rw [D.ϴ,
        D.ὄ])
lemma Ᾰ
    (D : Ã G) (A : Rep ℤ G)
    [Æ G] [ð G] [Ğ G]
    (K : Ó D)
    (L : Ç K.Á)
    (d : L.Û D)
    (q : L.É)
    (a : Å A L.Á) :
    let M := D.à
      K L d q
    let g := M.ü D
    let j := D.Ĕ
      K L d q
    let w : M.Á.1 ≤ g.1 :=
      M.ì (M.Ĉ D)
    let u : g.1 ≤ K.Á.1 :=
      M.ï (M.Ĉ D)
    letI : ῦ K.Á L.Á :=
      L.ě
    letI : ῦ g M.Á :=
      M.Ľ (M.Ĉ D)
    Ì A g M.Á w
        (Ï A L.Á M.Á j a) =
      Ï A K.Á g u
        (Ì A K.Á L.Á L.Ä a) := by
  let M := D.à
    K L d q
  let j := D.Ĕ
    K L d q
  let :=
    L.ě
  have f : ∀ i : K.Á.1,
      i ∈ D.Ė K.Á →
      i.1 ∈ L.Á.1 → i.1 ∈ M.Á.1 := by
    intro i k s
    apply D.ċ
      K L d q
    exact ⟨s, (D.œ K.Á i).1 k⟩
  exact M.ἠ
    A D L.Ö j d f a
lemma ᾑ
    (D : Ã G) (A : Rep ℤ G)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ó D)
    (L : Ç K.Á)
    (k : L.Û D)
    (q : L.É)
    (a : Å A
      (D.Ø K L.Á L.Ä
        (D.Õ
          K L k q))) :
    letI : ῦ K.Á L.Á :=
      L.ě
    let σ := D.Õ
      K L k q
    let j := D.Ø K L.Á L.Ä σ
    let f := D.ó K L.Á L.Ä σ
    letI : ῦ K.Á j :=
      D.û K L.Á L.Ä σ
    let M := D.à
      K L k q
    let g := M.ü D
    let z :=
      D.Ŏ
        K L k q
    let E : M.Á.1 ≤ g.1 :=
      M.ì (M.Ĉ D)
    let u : g.1 ≤ K.Á.1 :=
      M.ï (M.Ĉ D)
    letI : ῦ g M.Á :=
      M.Ľ (M.Ĉ D)
    Ì A g M.Á E
        (Ï A j M.Á z a) =
      Ï A K.Á g u
        (Ì A K.Á j f a) := by
  let : ῦ K.Á L.Á :=
    L.ě
  let σ := D.Õ
    K L k q
  let j := D.Ø K L.Á L.Ä σ
  let f := D.ó K L.Á L.Ä σ
  let N :=
    D.û K L.Á L.Ä σ
  let s :=
    Ã.ß.ĳ j K.Á f
  let M := D.à
    K L k q
  let z :=
    D.Ŏ
      K L k q
  have C : s.Û D := by
    have B : (s.È D : ℕ) = 1 := by
      exact (D.ϧ K L.Á L.Ä σ).trans (D.Ų
        K L k q)
    exact s.Ἦ D B
  have H : ∀ i : K.Á.1,
      i ∈ D.Ė K.Á →
      i.1 ∈ j.1 → i.1 ∈ M.Á.1 := by
    intro i O J
    apply D.ċ
      K L k q
    have d :
        i.1 ∈ (D.ὰ j).1 :=
      ⟨J, (D.œ K.Á i).1 O⟩
    rw [D.ῥw
      K L.Á L.Ä σ] at d
    exact d
  exact M.ἠ
    A D s z C H a
end Ã
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
lemma ΰn
    {Q : Type} [ē Q] (B : Rep ℤ Q)
    (g t : Q) (k : Commute g t) (c b a : B.V)
    (F : B.ρ t c = c)
    (E : B.ρ g b = B.ρ t b)
    (D : b - c = B.ρ g a - a) :
    B.ρ g (b + a - B.ρ t a) = b + a - B.ρ t a := by
  have j : B.ρ g (B.ρ t a) = B.ρ t (B.ρ g a) := by
    calc
      B.ρ g (B.ρ t a) = B.ρ (g * t) a := by
        rw [map_mul]
        rfl
      _ = B.ρ (t * g) a := by rw [k.eq]
      _ = B.ρ t (B.ρ g a) := by
        rw [map_mul]
        rfl
  have H : b = c + B.ρ g a - a := by
    calc
      b = (b - c) + c := by abel
      _ = (B.ρ g a - a) + c := by rw [D]
      _ = c + B.ρ g a - a := by abel
  have x := ď (fun z : B.V ↦ B.ρ t z) D
  have htbc' : B.ρ t b - c = B.ρ t (B.ρ g a) - B.ρ t a := by
    simpa only [map_sub, F] using x
  have G : B.ρ t b = c + B.ρ t (B.ρ g a) - B.ρ t a := by
    calc
      B.ρ t b = (B.ρ t b - c) + c := by abel
      _ = (B.ρ t (B.ρ g a) - B.ρ t a) + c := by rw [htbc']
      _ = c + B.ρ t (B.ρ g a) - B.ρ t a := by abel
  calc
    B.ρ g (b + a - B.ρ t a) =
        B.ρ g b + B.ρ g a - B.ρ g (B.ρ t a) := by
      simp
    _ = B.ρ t b + B.ρ g a - B.ρ t (B.ρ g a) := by
      rw [E, j]
    _ = c + B.ρ g a - B.ρ t a := by rw [G]; abel
    _ = b + a - B.ρ t a := by rw [H]; abel
namespace Ç
lemma ὓ
    (A : Rep ℤ G) [Æ G] {K : Â G}
    (M : Ç K) (S : Ú M.É)
    (a : Å A M.Á)
    (g : ῤ (M.ý S) M.Á) :
    Ñ A (M.ý S) M.Á
        (M.ì S) a g =
      Ñ A K M.Á M.Ä a
        (M.Ű S g) := by
  refine Quotient.inductionOn' g ?_
  intro m
  rfl
end Ç
namespace ÿ
variable {K : Ü G}
def ϔ (E : ÿ K) :
    Ç K.Á where
  Á := E.Á
  Ä := E.Ä
  İ := E.İ
  ě := E.ě
def ἦ (E : ÿ K) :
    E.ϔ.É :=
  E.ϔ.Î.symm E.ἑ
lemma ῧp (E : ÿ K) :
    ∀ x, x ∈ Β E.ἦ := by
  cases E with
  | mk L le İ ě g ἡ => exact ἡ
end ÿ
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
lemma ᾘ
    (v : Ò D A) (hcf : Ď A)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ü G)
    (E : ÿ K)
    (hTot : E.Û D)
    (k : ℕ)
    (Y : Å A
      (D.Ø (K.ç D)
        E.Á E.Ä
        (D.Õ
          (K.ç D)
          E.ϔ
          hTot
          E.ἦ)))
    (θ : Å A E.Á) :
    let L := E.ż.Á
    let η := K.ç D
    let : ῦ (å G) η.Á := K.ě
    let ε := E.ϔ
    letI : ῦ η.Á ε.Á :=
      ε.ě
    let q := E.ἦ
    let J := hTot
    let σ := D.Õ
      η ε J q
    let Z := D.Ø η ε.Á ε.Ä σ
    let α := D.ó η ε.Á ε.Ä σ
    letI : ῦ K.Á Z :=
      D.û η ε.Á ε.Ä σ
    ∀ (w : v.ł L)
      (_ : v.ĸ L θ)
      (_ :
        Ì A K.Á E.Á E.Ä (k • θ + w.1) =
          Ì A K.Á Z α (k • Y)),
    let M := D.à
      η ε J q
    letI : ῦ η.Á M.Á :=
      M.ě
    letI : ῦ (å G) M.Á :=
      Ç.ἂ M.Ä (ø K.Á)
    let MF : Ü G := ⟨M.Á, ἃ⟩
    let S := M.Ĉ D
    let ŧ := M.ü D
    let Ş : M.Á.1 ≤ ŧ.1 :=
      M.ì S
    ∃ x : Å A ŧ,
      ((v.é MF
        (Ï A ŧ M.Á Ş x) :
          v.ù) : ú) =
        ť ú (k : ℤ) := by
  dsimp only
  let L := E.ż.Á
  let η := K.ç D
  let ε := E.ϔ
  let Ὤ :=
    ε.ě
  let ℛ :=Ὤ
  let q := E.ἦ
  let hq := E.ῧp
  let J := hTot
  let hKRabsolute : ῦ (å G) η.Á := K.ě
  let σ := D.Õ
    η ε J q
  let Z := D.Ø η ε.Á ε.Ä σ
  let α := D.ó η ε.Á ε.Ä σ
  let hSigmaFinite :=
    D.û η ε.Á ε.Ä σ
  intro w hpiL hnorm
  let M := D.à
    η ε J q
  let hMfinite :=
    M.ě
  let ἑ :=
    Ç.ἂ M.Ä (ø K.Á)
  let MF : Ü G := ⟨M.Á, ἑ⟩
  let S := M.Ĉ D
  let ŧ := M.ü D
  let μ := D.Ĕ
    η ε J q
  let γ :=
    D.Ŏ
      η ε J q
  let Ş : M.Á.1 ≤ ŧ.1 :=
    M.ì S
  let ϋ : ŧ.1 ≤ K.Á.1 :=
    M.ï S
  let N := M.Ŭ S
  let hMnormal : ῥ K.Á M.Á := M.İ
  let hNnormal : ῥ ŧ M.Á := N.İ
  let Ῐ : ῦ ŧ M.Á :=
    N.ě
  let Ὧ : ῦ E.Á M.Á :=
    Ç.Ὦ
      M.Ä E.Ä μ
  let hM₀ě : ῦ K.Á ŧ :=
    M.ϥ S
  let ϰ : ῦ (å G) ŧ :=
    Ç.ἂ ϋ (ø K.Á)
  let M₀F : Ü G := ⟨ŧ, ϰ⟩
  let EN : æ G :=
    { Á := MF
      Ê := M₀F
      Ä := Ş
      ă := Ῐ }
  let EM : æ G :=
    { Á := MF
      Ê := K
      Ä := M.Ä
      ă := M.ě }
  let EML : æ G :=
    { Á := MF
      Ê := L
      Ä := μ
      ă := Ὧ }
  have ζ :
      EML.Ą D := by
    change EML.Ö.Ą D
    rw [EML.Ö.ů D]
    intro x hx
    apply D.ċ
      η ε J q
    exact hx
  let δ : Å A M.Á :=
    Ï A Z M.Á γ Y
  let ⅎ : Å A M.Á :=
    Ï A E.Á M.Á μ θ
  let ῒ : v.ł MF :=
    v.Ῡk EML ζ w
  let wM : Å A M.Á := ῒ.1
  have hpiLM : v.ĸ MF ⅎ := v.ῧf EML ζ θ hpiL
  let cM : Å A M.Á := k • δ
  let bM : Å A M.Á := k • ⅎ + wM
  let uM : Å A M.Á := cM - k • ⅎ
  have hbM :
      bM = Ï A E.Á M.Á μ (k • θ + w.1) := by
    apply è
    rfl
  have hcM :
      cM = Ï A Z M.Á γ (k • Y) := by
    apply è
    rfl
  have hNormL :
      Ì A ŧ M.Á Ş
          (Ï A E.Á M.Á μ (k • θ + w.1)) =
        Ï A K.Á ŧ ϋ
          (Ì A K.Á E.Á E.Ä (k • θ + w.1)) := by
    have h :=
      D.Ᾰ
        A η ε J q (k • θ + w.1)
    change
      Ì A ŧ M.Á Ş
          (Ï A E.Á M.Á μ (k • θ + w.1)) =
        Ï A K.Á ŧ ϋ
          (Ì A K.Á E.Á E.Ä (k • θ + w.1)) at h
    exact h
  have ψ :
      Ì A ŧ M.Á Ş
          (Ï A Z M.Á γ (k • Y)) =
        Ï A K.Á ŧ ϋ
          (Ì A K.Á Z α (k • Y)) := by
    have h :=
      D.ᾑ
        A η ε J q (k • Y)
    change
      Ì A ŧ M.Á Ş
          (Ï A Z M.Á γ (k • Y)) =
        Ï A K.Á ŧ ϋ
          (Ì A K.Á Z α (k • Y)) at h
    exact h
  have κ : Ì A ŧ M.Á Ş bM =
      Ì A ŧ M.Á Ş cM := by
    calc
      Ì A ŧ M.Á Ş bM =
          Ì A ŧ M.Á Ş
            (Ï A E.Á M.Á μ
              (k • θ + w.1)) := ď _ hbM
      _ =
          Ï A K.Á ŧ ϋ
            (Ì A K.Á E.Á E.Ä (k • θ + w.1)) :=
        hNormL
      _ = Ï A K.Á ŧ ϋ
          (Ì A K.Á Z α (k • Y)) := ď
          (Ï A K.Á ŧ ϋ) hnorm
      _ = Ì A ŧ M.Á Ş
          (Ï A Z M.Á γ (k • Y)) :=
        ψ.symm
      _ = Ì A ŧ M.Á Ş cM :=
        ď _ hcM.symm
  have hnormWU : Ì A ŧ M.Á Ş wM =
      Ì A ŧ M.Á Ş uM := by
    dsimp only [bM, cM, uM] at κ ⊢
    rw [map_add, map_nsmul, map_nsmul] at κ
    rw [map_sub, map_nsmul, map_nsmul]
    exact eq_sub_of_add_eq' κ
  let g := D.ĺ
    η ε J q
  have hg : ∀ x, x ∈ Subgroup.zpowers g :=
    D.ΰm
      η ε J q hq
  let hNFintype : ὲ N.É := ö _
  let hNCyclic : IsCyclic N.É := by
    rw [isCyclic_iff_exists_zpowers_eq_top]
    refine ⟨g, ?_⟩
    ext x
    constructor
    · intro _
      exact Subgroup.mem_top x
    · intro _
      exact hg x
  let hNcomm : Ź N.É := ļ
  obtain ⟨aN, haN⟩ :=
    ΰx hcf
      EN N.İ g hg uM wM hnormWU
  let B := ë A K.Á M.Á M.Ä M.İ
  let B₀ := ë A ŧ M.Á Ş N.İ
  let β := â A K.Á M.Á M.Ä M.İ
  let ἅ := â A ŧ M.Á Ş N.İ
  let ο := M.Î (M.Ű S g)
  let υ := M.Î
    (D.Ů
      η ε J q)
  let χ : B.V := β.symm (ἅ aN)
  let bB := β.symm bM
  let cB := β.symm cM
  have Κ :=haN
  have ι : β (B.ρ ο χ) = ἅ (B₀.ρ g aN) := by
    apply è
    calc
      (β (B.ρ ο χ)).1 =
          Ñ A K.Á M.Á M.Ä (β χ) ο :=
        ę
          A K.Á M.Á M.Ä M.İ ο χ
      _ = Ñ A ŧ M.Á Ş (ἅ aN) g := (M.ὓ A S (ἅ aN) g).symm
      _ = (ἅ (B₀.ρ g aN)).1 := (ę
          A ŧ M.Á Ş N.İ g aN).symm
  have ς : B.ρ ο χ - χ = β.symm (wM - uM) := by
    apply β.injective
    calc
      β (B.ρ ο χ - χ) =
          ἅ (B₀.ρ g aN) - ἅ aN := by
        rw [map_sub, ι]
        simp [χ]
      _ = ἅ (B₀.ρ g aN - aN) := by
        rw [map_sub]
      _ = ἅ (ἅ.symm (wM - uM)) :=
        ď ἅ Κ
      _ = wM - uM := ἅ.apply_symm_apply _
      _ = β (β.symm (wM - uM)) :=
        (β.apply_symm_apply _).symm
  have hbc : bB - cB = B.ρ ο χ - χ := by
    rw [ς]
    apply β.injective
    dsimp only [bB, cB]
    simp
    dsimp only [bM, cM, uM]
    abel
  have htc : B.ρ υ cB = cB := by
    apply β.injective
    apply è
    calc
      (β (B.ρ υ cB)).1 =
          Ñ A K.Á M.Á M.Ä cM υ :=
        ę
          A K.Á M.Á M.Ä M.İ υ cB
      _ = cM.1 := by
        dsimp only [cM]
        have ν :
            Ñ A K.Á M.Á M.Ä
                (k • δ) υ =
              k • Ñ A K.Á M.Á M.Ä
                δ υ := by
          refine Quotient.inductionOn' υ ?_
          intro t
          simp only [Ħ]
          exact map_nsmul (A.ρ t.1) k δ.1
        rw [ν]
        congr 1
        have h :=
          D.ῤf
            A η ε J q Y
        change
          Ñ A K.Á M.Á M.Ä
              (Ï A Z M.Á γ Y) υ =
            (Ï A Z M.Á γ Y).1 at h
        simpa [δ] using h
      _ = (β cB).1 := rfl
  have hgb : B.ρ ο bB = B.ρ υ bB := by
    apply β.injective
    apply è
    calc
      (β (B.ρ ο bB)).1 =
          Ñ A K.Á M.Á M.Ä bM ο :=
        ę
          A K.Á M.Á M.Ä M.İ ο bB
      _ = Ñ A K.Á M.Á M.Ä bM υ := by
        have h :=
          D.ῥe
            A η ε J q (k • θ + w.1)
        change
          Ñ A K.Á M.Á M.Ä
              (Ï A E.Á M.Á μ (k • θ + w.1)) ο =
            Ñ A K.Á M.Á M.Ä
              (Ï A E.Á M.Á μ (k • θ + w.1)) υ at h
        rw [hbM]
        exact h
      _ = (β (B.ρ υ bB)).1 := (ę
          A K.Á M.Á M.Ä M.İ υ bB).symm
  have hcomm :=
    (D.ᾟ
      η ε J q).map M.Î.toMonoidHom
  let ξ : B.V := bB + χ - B.ρ υ χ
  have hxB :=
    ΰn
      B ο υ hcomm cB bB χ htc hgb hbc
  let ξ₀ : B₀.V := ἅ.symm (β ξ)
  have ῡ : ἅ (B₀.ρ g ξ₀) = β (B.ρ ο ξ) := by
    apply è
    calc
      (ἅ (B₀.ρ g ξ₀)).1 =
          Ñ A ŧ M.Á Ş (ἅ ξ₀) g :=
        ę
          A ŧ M.Á Ş N.İ g ξ₀
      _ = Ñ A K.Á M.Á M.Ä (β ξ) ο :=
        M.ὓ A S (β ξ) g
      _ = (β (B.ρ ο ξ)).1 := by
        exact (ę
          A K.Á M.Á M.Ä M.İ ο ξ).symm
  have hxB₀ : B₀.ρ g ξ₀ = ξ₀ := by
    apply ἅ.injective
    rw [ῡ, hxB]
    rfl
  let T := č B₀ g
  let xCycle : T.moduleCatLeftHomologyData.K := ⟨ξ₀, by
    exact sub_eq_zero.mpr hxB₀⟩
  let x :=
    (Ἄ A ŧ M.Á Ş
      N.İ N.ě g hg).symm xCycle
  refine ⟨x, ?_⟩
  have ἡ : Ï A ŧ M.Á Ş x = β ξ := by
    apply è
    rfl
  have ω :=
    v.ᾇ
      EM M.İ υ χ
  have hval : v.é MF
      (Ï A ŧ M.Á Ş x) =
      k • v.Ξ := by
    rw [ἡ]
    have φ : β ξ = bM + β χ - β (B.ρ υ χ) := by
      apply è
      rfl
    rw [φ]
    dsimp only [bM]
    rw [map_sub, map_add, map_add, map_nsmul, hpiLM,
      ῒ.2, ω]
    abel
  calc
    ((v.é MF
        (Ï A ŧ M.Á Ş x) :
          v.ù) : ú) =
        ((k • v.Ξ : v.ù) : ú) :=
      ď Ÿ hval
    _ = k • (1 : ú) := rfl
    _ = ť ú (k : ℤ) := by
      simp
end Ò
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
lemma ὴ
    (v : Ò D A) (ζ : Ď A)
    [Æ G] [ð G] [Ğ G]
    [ā G]
    (K : Ü G)
    (E : ÿ K)
    (U : E.Û D)
    (k : ℕ)
    (ι : k < (E.Ö.Þ : ℕ))
    (P : Å A
      (D.Ø (K.ç D)
        E.Á E.Ä
        (D.Õ
          (K.ç D)
          E.ϔ
          U
          E.ἦ)))
    (α : Å A E.Á) :
    let L := E.ż.Á
    let C := K.ç D
    let : ῦ (å G) C.Á := K.ě
    let B := E.ϔ
    let :=
      B.ě
    let q := E.ἦ
    let z := U
    let σ := D.Õ
      C B z q
    let H := D.Ø C B.Á B.Ä σ
    let j := D.ó C B.Á B.Ä σ
    let :=
      D.û C B.Á B.Ä σ
    ∀ (w : v.ł L)
      (_ : v.ĸ L α)
      (_ :
        Ì A K.Á E.Á E.Ä (k • α + w.1) =
          Ì A K.Á H j (k • P)),
      k = 0 := by
  dsimp only
  let L := E.ż.Á
  let C := K.ç D
  let B := E.ϔ
  let Q :=
    B.ě
  let q := E.ἦ
  let z := U
  let Z : ῦ (å G) C.Á := K.ě
  let σ := D.Õ
    C B z q
  let H := D.Ø C B.Á B.Ä σ
  let j := D.ó C B.Á B.Ä σ
  let Y :=
    D.û C B.Á B.Ä σ
  intro w ε β
  let M := D.à
    C B z q
  let γ : ῦ C.Á M.Á :=
    M.ě
  let S := M.Ĉ D
  let O := M.ü D
  let T : M.Á.1 ≤ O.1 :=
    M.ì S
  let μ : O.1 ≤ K.Á.1 :=
    M.ï S
  let N := M.Ŭ S
  let δ : ῥ O M.Á := N.İ
  let V :=
    N.ě
  let ξ : ῦ K.Á O :=
    M.ϥ S
  let f : ῦ (å G) O :=
    Ç.ἂ μ (ø K.Á)
  let J :=
    Ç.ἂ M.Ä (ø K.Á)
  let κ : Ü G := ⟨M.Á, J⟩
  let ν : Ü G := ⟨O, f⟩
  let η : æ G :=
    { Á := κ
      Ê := ν
      Ä := T
      ă := V }
  obtain ⟨x, θ⟩ :=
    v.ᾘ ζ
      K E U k P α w ε β
  have X : k < (N.Ö.Þ : ℕ) := by
    rw [D.ῦv
      C B z q]
    exact ι
  exact ὂ
    v η (by
      simpa [η, æ.Û,
        æ.Ö] using
          M.ἐ D)
      k X x θ
end Ò
end Ð
namespace ê
open Ð Topology Set
abbrev R := ∀ n:ℕ+,ϟ (n:ℕ)
abbrev Z := (ť R).range.topologicalClosure
def ℇ : ú →+ R := AddMonoidHom.pi (fun n:ℕ+ ↦ (Ć n n.2).1)
lemma ℨ : Continuous ℇ :=
  continuous_pi (fun n ↦ (Ć n n.2).continuous)
lemma K (z:ℤ) : ℇ (z:ú) = (ť R) z := by ext n; exact ΐ n n.2 z
lemma inRange (x:ú) : ℇ x ∈ Z := by
  have k := ᾔ
  have h := ℨ
  have j := (isClosed_closure (s:=((ť R).range : Set R))).preimage h
  exact k.induction_on x j (fun z ↦ K z ▸ ᾋ _ ⟨z,rfl⟩)
def coords : ú →+ Z.toAddSubgroup := ℇ.codRestrict Z.toAddSubgroup inRange
lemma bijective : Ϝ coords := by
  constructor
  · intro a b h
    apply ú.ext
    intro n hn
    exact congrFun (ď Ÿ h) ⟨n,hn⟩
  · intro x
    have q := isCompact_range ℨ |>.isClosed
    have k : ((ť R).range : Set R) ⊆ Η ℇ := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_,K z⟩
    obtain ⟨y,w⟩ := closure_minimal k q x.2
    exact ⟨y,è w⟩
def equiv : ú ≃+ Z := AddEquiv.ofBijective coords bijective
lemma Ὺj : Continuous equiv := ℨ.subtype_mk _
lemma continuous_inv : Continuous equiv.symm :=
  (Continuous.homeoOfEquivCompactToT2 Ὺj).symm.continuous
end ê
namespace Ŀ
open Ð
section
variable {G : Type} [ē G] [Í G]
abbrev U (H : Â G) := H.1
abbrev M (H J : Â G) := (U J).subgroupOf (U H)
abbrev B (A : Rep ℤ G) (H : Â G) :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
abbrev N (A : Rep ℤ G) (H J : Â G) (a : A.V) :=
  ∃ b : B A J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
lemma ℊ (A : Rep ℤ G) (H J : Â G) (h : J ≤ H)
    [Ë (U H ⧸ M H J)] (a : Å A H) :
    N A H J a.val ↔ a ∈ (Ì A H J h).range := by
  let : ὲ (U H ⧸ M H J) := ö _
  have d (b : Å A J) :
      ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = (Ì A H J h b).val := by
    rw [finsum_eq_sum_of_fintype]
    apply Τ rfl
    intro q _
    exact ď (Ñ A H J h b) (ά q)
  constructor
  · rintro ⟨b,j⟩
    exact ⟨b, è ((d b).symm.trans j)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,d b⟩
lemma ℬ (H : Ü G) : (U H.Á).FiniteIndex := by
  let := H.ě
  constructor
  rw [← ᾴ]
  exact Ϟ (H := ΰ (å G) H.Á)
def Ὺi (H : Â G) [(U H).FiniteIndex] : Ü G :=
  ⟨H, by
    apply ὡ
    change H.1.relIndex ⊤ ≠ 0
    rw [ᾴ]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
abbrev Tate (A : Rep ℤ G) : Prop :=
  ∀ (H J : Â G) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [ὲ (U H ⧸ M H J)]
    [Ζ (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    ģ (ė P 0) = ģ (U H ⧸ M H J) ∧
      Subsingleton (ė P (-1))
lemma Ύt (A : Rep ℤ G) : Tate A ↔ Ď A := by
  constructor
  · intro D K E
    let := ℬ K
    let := E.İ
    let := E.ě
    let : ὲ (U K.Á ⧸ M K.Á E.Á) := ö _
    let : Ζ (U K.Á ⧸ M K.Á E.Á) := Ġ E.ἑ E.ἡ
    obtain ⟨L,P⟩ := D K.Á E.Á E.Ä
    have : Ë (ė (E.ĩ A) 0) :=
      ὡ (L.trans_ne Nat.card_pos.ne')
    have : Subsingleton (ė (E.ĩ A) (-1)) := P
    exact ⟨ἃ,ἃ,L, Nat.card_unique⟩
  · intro D H J _ h z k B
    obtain ⟨g,O⟩ := Ω (α:=U H ⧸ M H J)
    let K := Ὺi H
    let E : ÿ K := ⟨J,h,z,@Finite.of_fintype _ k,g,O⟩
    have c := D K E
    have htype' : k = ö (U H ⧸ M H J) := Subsingleton.elim _ _
    constructor
    · convert c.ῼ using 1
      · rw [htype']
        rfl
      · rfl
    · convert (Nat.card_eq_one_iff_unique.mp c.ᾦ).1 using 1
      rw [htype']
      rfl
end
end Ŀ
namespace ŋ
open Ð Ŀ
section
abbrev I := ê.equiv
abbrev Z := ê.Z
lemma ℭ (m : ℤ) : I (m : ú) = (m : Z) :=
  è (ê.K m)
lemma Ύm {P : Type} [AddCommGroup P] (v : P →+ ú)
    (B : ∀ m : ℤ, (m : ú) ∈ v.range) (n : ℕ+) :
    Ϝ (ἶ v.range n n.2) ↔
      ∀ x : P, Ć n n.2 (v x) = 0 → ∃ y : P, (n : ℕ) • v y = v x := by
  let q := ᾃ (Ἱ v.range n)
  let c := ἶ v.range n n.2
  constructor
  · intro J x E
    let a : v.range := ⟨v x,⟨x,rfl⟩⟩
    have L := J.injective ((show c (q a) = 0 from E).trans (map_zero c).symm)
    obtain ⟨b,I⟩ := (Ψ a).mp L
    obtain ⟨y,F⟩ := b.2
    have hb' := ď Ÿ I
    exact ⟨y, (ď ((n : ℕ) • ·) F).trans hb'⟩
  · intro D
    constructor
    · intro a b
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      intro h
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      obtain ⟨x,E⟩ := (a - b).2
      have K : Ć n n.2 (v x) = 0 := by
        rw [E]
        change Ć n n.2 (a.val - b.val) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h
      obtain ⟨y,F⟩ := D x K
      exact ⟨(⟨v y,⟨y,rfl⟩⟩ : v.range), è (F.trans E)⟩
    · intro z
      let a : v.range := ⟨((z.val : ℤ) : ú), B z.val⟩
      refine ⟨q a, ?_⟩
      exact (ΐ n n.2 (z.val : ℤ)).trans (by simp)
variable {G : Type} [ē G] [Í G]
lemma ℯ (D : Ã G) (H : Ü G) :
    ((U H.Á).map D.Þ.1).index = (H.È D : ℕ) := by
  rw [← D.ῇ]
  exact D.ⅅ (H.ç D)
abbrev e := I.toMultiplicative
omit [Í G] in
lemma Ύh {X Y : Type*} [ē X] [ē Y] (f : G →* X) (i : X ≃* Y)
    (H : Ú G) : (H.map (i.toMonoidHom.comp f)).index = (H.map f).index := by
  rw [← Subgroup.map_map]
  exact Subgroup.index_map_equiv _ _
lemma ℰ (d : G →* Ļ ú) (H : Â G) :
    ((U H).map (e.toMonoidHom.comp d)).index = ((U H).map d).index :=
  Ύh d e (U H)
lemma Ὺx (A : Rep ℤ G) (D : Ã G)
    (v : Å A (å G) →+ ú)
    (H : Ü G) :
    (v.comp (ἧ A H.Á)).range = Ώ v.range (H.È D : ℕ) ↔
      ∀ z : Z, (∃ x : B A (å G), N A (å G) H.Á x.val ∧ I (v x) = z) ↔
        ∃ x, ((U H.Á).map (e.toMonoidHom.comp D.Þ.1)).index • I (v x) = z := by
  rw [ℰ, ℯ]
  constructor
  · intro E z
    constructor
    · rintro ⟨a,q,rfl⟩
      obtain ⟨b,k⟩ := (ℊ A _ _ (ø H.Á) a).mp q
      obtain ⟨_,⟨x,rfl⟩,C⟩ := E.le (show v a ∈ (v.comp (ἧ A H.Á)).range from
        ⟨b,ď v k⟩)
      exact ⟨x, (map_nsmul I _ _).symm.trans (ď I C)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨b,k⟩ := E.ge (show (H.È D : ℕ) • v x ∈ Ώ v.range _ from
        ⟨_,⟨x,rfl⟩,rfl⟩)
      refine ⟨_,(ℊ A _ _ (ø H.Á) _).mpr ⟨b,rfl⟩,?_⟩
      exact (ď I k).trans (map_nsmul I _ _)
  · intro h
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨x,C⟩ := (h _).mp ⟨_,(ℊ A _ _ (ø H.Á) _).mpr ⟨b,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩, I.injective ((map_nsmul I _ _).trans C)⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      obtain ⟨a,q,F⟩ := (h _).mpr ⟨x,rfl⟩
      obtain ⟨b,k⟩ := (ℊ A _ _ (ø H.Á) a).mp q
      exact ⟨b,(ď v k).trans (I.injective (F.trans (map_nsmul I _ _).symm))⟩
end
end ŋ
namespace Ὓ
open Ð Ŀ ŋ
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G] [Ğ G]
abbrev ῃ (D : Ã G) := ŋ.e.toMonoidHom.comp D.Þ.1
abbrev Υ (d : G →* Ļ ê.Z) (H J : Â G) :=
  M H J ⊓ (d.comp (U H).subtype).ker
instance İ (d : G →* Ļ ê.Z) (H J : Â G)
    [(M H J).Normal] : (Υ d H J).Normal := Subgroup.normal_inf_normal _ _
def shape (H : Â G) (I : Ú (U H)) [I.Normal] (t : U H) : Ú G :=
  ((Β (ñ I t)).topologicalClosure.comap (ñ I)).map (U H).subtype
omit [Æ G] [ð G] [Ğ G] in
lemma Ύn (D : Ã G) (H J : Â G) (h : J ≤ H) :
    Υ (ῃ D) H J = D.Ô H J h := by
  ext t
  change (_ ∧ ŋ.e (D.Þ t.val) = 1) ↔ (_ ∧ D.Þ t.val = 1)
  rw [ŋ.e.map_eq_one_iff]
omit [ð G] [Ğ G] in
lemma fixed (D : Ã G) (K : Ü G) (J : Â G) (h : J ≤ K.Á)
    [(M K.Á J).Normal] (t : U K.Á)
    (σ : D.á (K.ç D) J h)
    (A : σ.val = Α t) :
    shape K.Á (Υ (ῃ D) K.Á J) t = (D.Ø (K.ç D) J h σ).1 := by
  have j (I L : Ú (U K.Á)) [I.Normal] [L.Normal] (hIL : I = L) :
      shape K.Á I t = shape K.Á L t := by subst L; rfl
  rw [j _ _ (Ύn D K.Á J h)]
  change (((Subgroup.zpowers (ñ _ t)).topologicalClosure.comap _).map _) =
    (((Subgroup.closure (Set.range (fun _ : Unit ↦ σ.val))).topologicalClosure.comap _).map _)
  rw [Set.range_const,← ῳ,A]
  rfl
omit [Æ G] [ð G] [Ğ G] in
lemma Ὺq (D : Ã G) (K : Ü G) (t : U K.Á) (n : ℕ) :
    ((ῃ D t.val).toAdd = ((U K.Á).map (ῃ D)).index • (n : ê.Z)) ↔
      (D.ô (K.ç D) t).toAdd = (n : ú) := by
  let i := ê.equiv
  let z := K.ç D
  have k := D.Ń z t
  have B : i (n : ú) = (n : ê.Z) := by
    simpa using ℭ (n : ℤ)
  change i (D.Þ t.val).toAdd = ((U K.Á).map (ῃ D)).index • _ ↔ _
  rw [ℰ,ℯ,← B,← map_nsmul,i.injective.eq_iff, ← k]
  exact (ō z.È.2).eq_iff
omit [Æ G] [ð G] [Ğ G] in
lemma Ὺz (D : Ã G) (A : Rep ℤ G) (V : Ò D A)
    (K : Ü G) (b : Å A K.Á) :
    ê.equiv (V.toAddMonoidHom (ἧ A K.Á b)) =
      (((U K.Á).map (ῃ D)).index : ê.Z) ↔ V.ĸ K b := by
  let i := ê.equiv
  rw [ℰ,ℯ]
  have B : i ((K.È D : ℕ) : ú) = ((K.È D : ℕ) : ê.Z) := by
    simpa using ℭ ((K.È D : ℕ) : ℤ)
  rw [← B,i.injective.eq_iff]
  have h := V.ϛ K b
  change V.1 (ἧ A K.Á b) = _ ↔ _
  constructor
  · intro k
    apply è
    apply ō (K.È D).2
    change (K.È D : ℕ) • V.Ὲ K b = (K.È D : ℕ) • (1 : ú)
    simpa using h.trans k
  · intro E
    have C : V.Ὲ K b = 1 := ď Ÿ E
    change V.Ū K b = _
    rw [← h,C,nsmul_one]
end
end Ὓ
namespace ΰt
open Ð Ŀ
section
variable {G : Type} [ē G] [Í G]
def codomain (A : Rep ℤ G) (K : Ü G) (E : Ç K.Á)
    (W : ϊ (Å A K.Á)) (B : ∀ x, x ∈ W ↔ N A K.Á E.Á x.val) :
    let := E.ě
    ã A K.Á E.Á E.Ä ≃+ Å A K.Á ⧸ W := by
  let := E.ě
  have k := AddSubgroup.ext fun x ↦
    ((ℊ A K.Á E.Á E.Ä x).symm.trans (B x).symm)
  let j : W.Normal := by
    constructor
    intro n hn z
    rw [add_comm z n,add_assoc,add_neg_cancel,add_zero]
    exact hn
  exact (ᾎ A K.Á E.Á E.Ä).trans
    (@QuotientAddGroup.quotientAddEquivOfEq (Å A K.Á) _ _ W _ j k)
end
end ΰt
namespace ᾭ
open Ð Ŀ ŋ
open Ὓ
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G] [Ğ G]
  [ā G]
abbrev tr (A : Rep ℤ G) (H J : Â G) (b : A.V) :=
  ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
omit [Æ G] [ð G] [Ğ G] [ā G] in
lemma ℍ (A : Rep ℤ G) (H J : Â G) (h : J ≤ H) [Ë (U H ⧸ M H J)]
    (b : B A J) : tr A H J b.val = (Ì A H J h b).val := by
  let : ὲ (U H ⧸ M H J) := ö _
  unfold tr
  rw [finsum_eq_sum_of_fintype]
  apply Τ rfl
  intro q _
  exact ď (Ñ A H J h b) (ά q)
abbrev Ὺp (d : G →* Ļ ê.Z) (A : Rep ℤ G)
    (v : B A (å G) →+ ê.Z)
    (H J : Â G) [(M H J).Normal] (W : ϊ (B A H))
    (r : ὢ (U H ⧸ M H J) →+ B A H ⧸ W) :=
  ∀ (t : U H) (n : ℕ+) (F : Â G) (b : B A F) (a : B A (å G)) (x : B A H),
    (d t.val).toAdd = ((U H).map d).index • ((n : ℕ) : ê.Z) →
    U F = shape H (Υ d H J) t → tr A (å G) F b.val = a.val →
    v a = (((U F).map d).index : ê.Z) → tr A H F b.val = x.val →
    r (ἀ (t : U H ⧸ M H J)) = x
variable (D : Ã G) (A : Rep ℤ G) (V : Ò D A)
    (K : Ü G) (E : Ç K.Á)
local instance : ῥ K.Á E.Á := E.İ
local instance : ῦ K.Á E.Á := E.ě
def Ύf (W : ϊ (B A K.Á))
    (r : ὢ E.É →+ B A K.Á ⧸ W) : Prop :=
  ∀ σ : D.á (K.ç D) E.Á E.Ä,
    let F := D.Ø (K.ç D) E.Á E.Ä σ
    let F' : Ü G := ⟨F,D.Ĭ K E.Á E.Ä σ⟩
    letI : Ë (U K.Á ⧸ M K.Á F) := D.û (K.ç D) E.Á E.Ä σ
    ∀ b : B A F, V.ĸ F' b →
      r (ἀ (D.ī (K.ç D) E.Á E.Ä σ)) =
      QuotientAddGroup.mk (Ì A K.Á F (D.ó (K.ç D) E.Á E.Ä σ) b)
omit [ā G] in
lemma normalize (W : ϊ (B A K.Á))
    (r : ὢ E.É →+ B A K.Á ⧸ W) :
    letI := E.İ
    letI := E.ě
    Ύf D A V K E W r ↔ Ὺp (ῃ D) A
      (ê.equiv.toAddMonoidHom.comp V.toAddMonoidHom) K.Á E.Á W r := by
  let := E.İ
  let := E.ě
  constructor
  · intro h t n F b a x N P X O Y
    let σ : D.á (K.ç D) E.Á E.Ä := ⟨Α t,
      n,n.2,by
        apply Multiplicative.toAdd.injective
        change (D.ô (K.ç D) t).toAdd = _
        simpa using (Ὺq D K t n).mp N⟩
    have δ : F = D.Ø (K.ç D) E.Á E.Ä σ :=
      ClosedSubgroup.toSubgroup_injective (P.trans (fixed D K E.Á E.Ä t σ rfl))
    subst F
    let S := D.Ø (K.ç D) E.Á E.Ä σ
    let S' : Ü G := ⟨S,D.Ĭ K E.Á E.Ä σ⟩
    let := S'.ě
    let := D.û (K.ç D) E.Á E.Ä σ
    have β : ἧ A S b = a := è ((ℍ A _ S (ø S) b).symm.trans X)
    have γ : V.ĸ S' b := (Ὺz D A V S' b).mp ((ď (fun y ↦ ê.equiv (V.1 y)) β).trans O)
    exact (h σ b γ).trans (ď QuotientAddGroup.mk (è
      ((ℍ A K.Á S (D.ó (K.ç D) E.Á E.Ä σ) b).symm.trans Y)))
  · intro h σ
    dsimp only
    intro b O
    let S := D.Ø (K.ç D) E.Á E.Ä σ
    let S' : Ü G := ⟨S,D.Ĭ K E.Á E.Ä σ⟩
    let := S'.ě
    let := D.û (K.ç D) E.Á E.Ä σ
    let t := σ.val.out
    have R := (ά σ.val).symm
    obtain ⟨n,hn,J⟩ := σ.2
    have α : (D.ô (K.ç D) t).toAdd = (n : ú) := by
      have T := ď (D.ą (K.ç D) E.Á E.Ä) R
      rw [J, D.ἓ] at T
      simpa using ď ό T.symm
    let L := D.ó (K.ç D) E.Á E.Ä σ
    have ε := h t ⟨n,hn⟩ S b (ἧ A S b) (Ì A K.Á S L b)
      ((Ὺq D K t n).mpr α) (fixed D K E.Á E.Ä t σ R).symm (ℍ A _ S (ø S) b)
      ((Ὺz D A V S' b).mpr O) (ℍ A K.Á S L b)
    have Z :=
      ď (D.Ŕ K.Á E.Á E.Ä) R
    exact (ď (fun z ↦ r (ἀ z)) Z).trans ε
end
end ᾭ
namespace Ť
open Ð
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G]
  [Ğ G] [ā G]
structure Μ (D : Ã G) (A : Rep ℤ G) (v : Ò D A) where
  raw
    (K : Ü G) (L : Â G)
    (hLK : L ≤ K.Á)
    [hLnormal : ῥ K.Á L]
    [hLfinite : ῦ K.Á L] :
    ὢ (ῤ K.Á L) →+
      ã A K.Á L hLK
  prime
    (K : Ü G) (L : Â G)
    (hLK : L ≤ K.Á)
    [hLnormal : ῥ K.Á L]
    [hLfinite : ῦ K.Á L]
    (q : ὢ
      (ῤ K.Á L))
    (σ : D.á (K.ç D) L hLK)
    (hσ : D.ī
      (K.ç D) L hLK σ = q.toMul)
    (π : Å A
      (D.Ø (K.ç D) L hLK σ))
    (hπ :
      let Sigma : Ü G :=
        { Á := D.Ø
            (K.ç D) L hLK σ
          ě := D.Ĭ K L hLK σ }
      v.ĸ Sigma π) :
    let KR := K.ç D
    let S := D.Ø KR L hLK σ
    let hSK := D.ó KR L hLK σ
    let :=
      D.û KR L hLK σ
    raw K L hLK q =
      ĉ A K.Á L hLK
        (Ì A K.Á S hSK π)
end
end Ť
namespace Ð.Ã
open Ð Ť
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G]
  [Ğ G] [ā G]
def õ
    (D : Ã G) (A : Rep ℤ G) (v : Ò D A) (n : Μ D A v)
    (K : Ü G) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L] :
    ὢ (ῤ K.Á L) →+
      ã A K.Á L b := n.raw K L b
omit [ā G] in
lemma ŉ
    (D : Ã G) (A : Rep ℤ G) (v : Ò D A) (n : Μ D A v)
    (K : Ü G) (L : Â G)
    (b : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (q : ὢ
      (ῤ K.Á L))
    (σ : D.á (K.ç D) L b)
    (d : D.ī
      (K.ç D) L b σ = q.toMul)
    (π : Å A
      (D.Ø (K.ç D) L b σ))
    (f :
      let c : Ü G :=
        { Á := D.Ø
            (K.ç D) L b σ
          ě := D.Ĭ K L b σ }
      v.ĸ c π) :
    let k := K.ç D
    let S := D.Ø k L b σ
    let j := D.ó k L b σ
    let :=
      D.û k L b σ
    D.õ A v n K L b q =
      ĉ A K.Á L b
        (Ì A K.Á S j π) := n.prime K L b q σ d π f
end
end Ð.Ã
namespace ᾱ
section
variable {G : Type} [ē G] [Í G]
abbrev U (H : Â G) := H.1
abbrev M (H J : Â G) := (U J).subgroupOf (U H)
abbrev B (A : Rep ℤ G) (H : Â G) :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
abbrev tr (A : Rep ℤ G) (H J : Â G) (b : A.V) :=
  ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
abbrev P (G : Type) [ē G] [Í G] :=
  {p : Â G × Â G //
    (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Ë (U p.1 ⧸ M p.1 p.2)}
abbrev H (p : P G) := p.val.1
abbrev J (p : P G) := p.val.2
instance İ (p : P G) : (M (H p) (J p)).Normal := p.2.2.2.1
instance fnt (p : P G) : ὲ (U (H p) ⧸ M (H p) (J p)) := @ö _ p.2.2.2.2
instance idx (p : P G) : (U (H p)).FiniteIndex := p.2.1
abbrev Q (p : P G) := U (H p) ⧸ M (H p) (J p)
abbrev W (A : Rep ℤ G) (p : P G) :=
  AddSubgroup.closure { x : B A (H p) | ∃ b : B A (J p), tr A (H p) (J p) b.val = x.val }
lemma mem (A : Rep ℤ G) (p : P G) (x : B A (H p)) :
    x ∈ W A p ↔ ∃ b : B A (J p), tr A (H p) (J p) b.val = x.val := by
  let : Module ℤ A.V := A.hV2
  let f := ∑ q : Q p, A.ρ q.out.val
  have z (b : A.V) : f b = tr A (H p) (J p) b := by simp only [f,tr,finsum_eq_sum_of_fintype,LinearMap.sum_apply]
  let D := ((f.toAddMonoidHom.comp (B A (J p)).subtype).range.comap (B A (H p)).subtype)
  have j (a : B A (H p)) : a ∈ D ↔ ∃ b : B A (J p), tr A (H p) (J p) b.val = a.val := by
    change (∃ b : B A (J p), f b.val = a.val) ↔ _
    simp only [z]
  have k : W A p = D := by
    change AddSubgroup.closure _ = D
    rw [show {a : B A (H p) | ∃ b : B A (J p), tr A (H p) (J p) b.val = a.val} = (D : Set _) from
      Set.ext fun a ↦ (j a).symm, AddSubgroup.closure_eq]
  exact k ▸ j x
end
end ᾱ
namespace ῄ
open Ð Ὓ ᾭ
open ᾱ
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G] [Ğ G]
  [ā G]
variable (D : Ã G) (A : Rep ℤ G) (V : Ò D A)
variable (r : ∀ p : P G, ὢ (Q p) →+ B A (H p) ⧸ W A p)
variable (hn : ∀ p : P G, Ὺp (ῃ D) A
  (ê.equiv.toAddMonoidHom.comp V.toAddMonoidHom) (H p) (J p) (W A p) (r p))
def point (K : Ü G) (E : Ç K.Á) : P G :=
  ⟨(K.Á,E.Á),Ŀ.ℬ K,E.Ä,E.İ,E.ě⟩
def Ϥ (K : Ü G) (E : Ç K.Á) :
    letI := E.ě
    ã A K.Á E.Á E.Ä ≃+
      B A (H (point K E)) ⧸ W A (point K E) :=
  let p := point K E
  ΰt.codomain A K E (W A p) (mem A p)
def family : Ť.Μ D A V where
  raw K J h İ fin :=
    let E : Ç K.Á := ⟨J,h,İ,fin⟩
    (Ϥ A K E).symm.toAddMonoidHom.comp (r (point K E))
  prime K J h İ fin q σ hσ π prime := by
    let E : Ç K.Á := ⟨J,h,İ,fin⟩
    let p := point K E
    have k := (normalize D A V K E (W A p) (r p)).mpr (hn p)
    apply (Ϥ A K E).injective
    change Ϥ A K E ((Ϥ A K E).symm (r p q)) = _
    rw [(Ϥ A K E).apply_symm_apply]
    have u : ἀ (D.ī (K.ç D) J h σ) = q :=
      ď ἀ hσ
    rw [← u]
    exact k σ π prime
end
end ῄ
namespace Ð
section ῡ
variable {G : Type} [ē G] [Í G]
variable {D : Ã G} {A : Rep ℤ G}
namespace Ò
lemma ώ
    (v : Ò D A) (_ : Ĩ D v)
    [Æ G] [ð G] [Ğ G]
    [ā G] (I : Ť.Μ D A v)
    (K : Ü G) (L : Â G)
    (c : L ≤ K.Á)
    [B : ῥ K.Á L]
    [ῦ K.Á L]
    (j :
      (Ã.Ù.mk L K.Á c).Ą D) :
    D.õ A v I K L c
        (ἀ (D.ἄ
          (K.ç D) L c)) =
      ĉ A K.Á L c (v.Ĥ K) := by
  let E := K.ç D
  let C : ῥ E.Á L := by
    simpa using B
  let σ := D.ĝ E L c
  let S := D.Ø E L c σ
  let z := D.ó E L c σ
  let H :=
    D.û E L c σ
  let q :=
    D.Ĭ K L c σ
  let F : Ü G := ⟨S, q⟩
  let π : Å A S :=
    Ï A K.Á S z (v.Ĥ K)
  have d : v.ĸ F π := by
    simpa [σ, S, z, π] using
      v.Ί K L c j
  rw [D.ŉ
    A v I K L c
      (ἀ (D.ἄ E L c)) σ
      (by rfl) π d]
  rw [show Ì A K.Á S z π = v.Ĥ K by
    simpa [σ, S, z, π] using
      v.ῦr K L c j]
def ῤi
    (v : Ò D A) (g : Ĩ D v)
    [Æ G] [ð G] [Ğ G]
    [ā G] (p : Ť.Μ D A v)
    (K : Ü G) (L : Â G)
    (c : L ≤ K.Á)
    [ῥ K.Á L]
    [ῦ K.Á L]
    (b :
      (Ã.Ù.mk L K.Á c).Ą D) :
    ὢ (ῤ K.Á L) ≃+
      ã A K.Á L c :=
  v.ΰf g K L c b
    (D.õ A v p K L c)
    (v.ώ g p
      K L c b)
end Ò
end ῡ
section ῒ
variable {G : Type u} [ē G] [Í G]
lemma ΰj
    (K d f : Â G)
    (c : d.1 ≤ K.1)
    (b : f.1 ≤ d.1)
    [ῦ K d]
    [ῦ d f] :
    ῦ K f :=
  ŭ K d f b c
end ῒ
section Representation
variable {G : Type} [ē G] [Í G]
namespace Ã
lemma ϫ
    (D : Ã G) (A : Rep ℤ G) (v : Ò D A)
    [Æ G] [ð G] [Ğ G]
    [ā G] (J : Ť.Μ D A v)
    (E : æ G)
    (L F : Â G)
    (z : L.1 ≤ E.Ê.Á.1)
    (k : F.1 ≤ E.Á.Á.1)
    (B : F.1 ≤ L.1)
    [hLnormal : ῥ E.Ê.Á L]
    [Z : ῥ E.Á.Á F]
    [Y : ῦ E.Ê.Á L]
    [U : ῦ E.Á.Á F] :
    (Ř A E.Ê.Á E.Á.Á L F
      z k E.Ä B).comp
        (D.õ A v J E.Á F k) =
      (D.õ A v J E.Ê L z).comp
      (ŝ
          E.Ê.Á E.Á.Á L F
          z k E.Ä B).toAdditive := by
  let P := E.Ἢ D
  let ε : ῦ P.Á.Á F :=U
  let ζ : ῦ P.Ê.Á L :=Y
  let γ :
      ῥ P.Ê.Á L :=hLnormal
  let α :
      ῥ P.Á.Á F :=Z
  apply AddMonoidHom.ext
  intro q
  let σ := D.ὔ P.Á F k q.toMul
  let τ := D.Ģ
    P L F z k B σ
  have ξ : D.ī P.Á F k σ = q.toMul :=
    D.Ὁ
      P.Á F k q.toMul
  have ρ : D.ī P.Ê L z τ =
      ((ŝ
        E.Ê.Á E.Á.Á L F
        z k E.Ä B).toAdditive q).toMul := by
    rw [← D.ᾍ
      P L F z k B σ, ξ]
    rfl
  let S' := D.Ø P.Á F k σ
  let S := D.Ø P.Ê L z τ
  let hS'K' := D.ó P.Á F k σ
  let β := D.ó P.Ê L z τ
  let O := D.Ϲ
    P L F z k B σ
  let η : ῦ E.Á.Á S' :=
    D.û P.Á F k σ
  let ι : ῦ E.Ê.Á S :=
    D.û P.Ê L z τ
  let θ : ῦ E.Ê.Á S' :=
    ΰj
      E.Ê.Á E.Á.Á S' E.Ä hS'K'
  let W :=
    Ā.ᾯ
      (K := E.Ê.Á) (O.trans β) β O
  let V :=
    D.Ĭ E.Ê L z τ
  let Q :=
    D.Ĭ E.Á F k σ
  let X : Ü G := ⟨S, V⟩
  let C : Ü G := ⟨S', Q⟩
  let δ : æ G :=
    { Á := C
      Ê := X
      Ä := O
      ă := W }
  let π : Å A S' := v.Ĥ C
  have ο : v.ĸ C π := v.Ŷ C
  let μ : Å A S := Ì A S S' O π
  have κ : δ.Û D := by
    have hTot' :=
      D.ὠ
        P L F z k B σ
    change δ.Û D at hTot'
    exact hTot'
  have ν : v.ĸ X μ :=
    v.ῦw δ κ π ο
  calc
    Ř
        A E.Ê.Á E.Á.Á L F z k E.Ä B
        (D.õ A v J E.Á F k q) =
      Ř
        A E.Ê.Á E.Á.Á L F z k E.Ä B
        (ĉ A E.Á.Á F k
          (Ì A E.Á.Á S' hS'K' π)) := by
      apply ď (Ř
        A E.Ê.Á E.Á.Á L F z k E.Ä B)
      have I :=
        D.ŉ
          A v J E.Á F k q σ ξ π ο
      change D.õ A v J E.Á F k q =
        ĉ A E.Á.Á F k
          (Ì A E.Á.Á S' hS'K' π) at I
      exact I
    _ = ĉ A E.Ê.Á L z
        (Ì A E.Ê.Á S β μ) := ῥn
        A E.Ê.Á E.Á.Á L F S S'
        z k E.Ä B β hS'K' O π
    _ = D.õ A v J E.Ê L z
        ((ŝ
          E.Ê.Á E.Á.Á L F
          z k E.Ä B).toAdditive q) := by
      symm
      have I :=
        D.ŉ
          A v J E.Ê L z _ τ ρ μ ν
      change D.õ A v J E.Ê L z _ =
        ĉ A E.Ê.Á L z
          (Ì A E.Ê.Á S β μ) at I
      exact I
end Ã
end Representation
end Ð
section
namespace Ð
variable {G : Type} [ē G] [Í G]
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
lemma ϻ
    (v : Ò D A) (ρ : Ď A)
    [Æ G] [ð G] [Ğ G]
    [ā G] (ν : Ť.Μ D A v)
    (_ : v.Ĩ D)
    (K : Ü G)
    (E : ÿ K)
    (δ : E.Û D) :
    Function.Injective
      (D.õ A v ν K E.Á E.Ä) := by
  let L := E.ż.Á
  let β := K.ç D
  let W := E.ϔ
  let Z :=
    W.ě
  let γ : ῦ K.Á W.Á :=Z
  let q := E.ἦ
  let Y := E.ἑ
  let X := δ
  let η : ῦ (å G) β.Á := K.ě
  let Q := ῤ K.Á E.Á
  let ο := E.Ö
  let κ : ὲ Q := ö _
  let σ := D.Õ
    β W X q
  let H := D.Ø β W.Á W.Ä σ
  let B := D.ó β W.Á W.Ä σ
  let ε : ῦ K.Á H :=
    D.û β W.Á W.Ä σ
  let P :=
    D.Ĭ K W.Á W.Ä σ
  let U : Ü G := ⟨H, P⟩
  let J := v.Ĥ U
  let ξ : Å A E.Á := v.Ĥ L
  rw [injective_iff_map_eq_zero]
  intro x ς
  obtain ⟨i, υ, _⟩ :=
    IsCyclic.unique_zpow_zmod (a := Y) E.ἡ x.toMul
  let k := i.val
  have ι : Fintype.card Q = (ο.Þ : ℕ) := by
    calc
      Fintype.card Q = ģ Q := Nat.card_eq_fintype_card.symm
      _ = (ΰ K.Á E.Á).index :=
        (Ρ
          (ΰ K.Á E.Á)).symm
      _ = (ο.Þ : ℕ) :=
        ο.Ţ
  have φ : k < (ο.Þ : ℕ) := by
    rw [← ι]
    exact i.val_lt
  have α : x = k • ἀ Y := Additive.toMul.injective υ
  rw [α, map_nsmul,
    D.ŉ
      A v ν K E.Á E.Ä (ἀ Y) σ
      (by
        exact
          (D.Ŗ
            β W X q).trans
            (E.ϔ.Î.apply_symm_apply
              E.ἑ))
      J (v.Ŷ U)] at ς
  have ζ :
      ĉ A K.Á E.Á E.Ä
          (Ì A K.Á H B (k • J)) = 0 := by
    have hx' := ς
    change k • ĉ A K.Á E.Á E.Ä
        (Ì A K.Á H B J) = 0 at hx'
    rw [map_nsmul, ῦh]
    exact hx'
  have V :
      ((Ã.ß.ĳ
        H K.Á B).È D : ℕ) = 1 := by
    exact (D.ϧ β W.Á W.Ä σ).trans (D.Ų
      β W X q)
  let := E.ě
  obtain ⟨w, μ⟩ :=
    v.ᾷ
      K L U E.Ä B δ V
      k J ξ (v.Ŷ U)
      (v.Ŷ L) ζ
  have θ := v.ὴ
    ρ K E δ k φ J ξ
      w (v.Ŷ L) μ
  rw [α, θ, zero_nsmul]
lemma ϸ
    (v : Ò D A) (w : Ď A)
    [Æ G] [ð G] [Ğ G]
    [ā G] (z : Ť.Μ D A v)
    (q : v.Ĩ D)
    (K : Ü G)
    (E : ÿ K)
    (B : E.Û D) :
    Ϝ
      (D.õ A v z K E.Á E.Ä) := by
  let C := E.Ö
  let k : ῦ (å G) C.Ê := by
    simpa [C, ÿ.Ö] using K.ě
  let : Ë (ã A K.Á E.Á E.Ä) :=
    Ũ
      A w C E.İ E.ἑ E.ἡ
  apply (Nat.bijective_iff_injective_and_card
    (D.õ A v z K E.Á E.Ä)).2
  exact ⟨v.ϻ
      w z q K E B,
    ῦa
      A w C E.İ E.ἑ E.ἡ⟩
end Ò
section
variable {G : Type} [ē G] [Í G]
lemma ᾪ
    (K M L : Â G)
    (z : L.1 ≤ M.1)
    (B : M.1 ≤ K.1)
    [ῥ K L]
    [ῥ K M] :
    letI : ῥ M L :=
      Ē K M L z B
    Function.Exact
      (ᾅ (ŗ K M L z B))
      (ᾅ (í K M L z B)) := by
  let : ῥ M L :=
    Ē K M L z B
  intro q
  constructor
  · intro J
    have H : í K M L z B q.toMul = 1 := Additive.ofMul.injective (by simpa using J)
    have C : q.toMul ∈
        (í K M L z B).ker := H
    rw [ῤt K M L z B] at C
    obtain ⟨x, O⟩ := C
    refine ⟨ἀ x, ?_⟩
    exact Additive.toMul.injective O
  · rintro ⟨x, rfl⟩
    have C : ŗ K M L z B x.toMul ∈
        (ŗ K M L z B).range :=
      ⟨x.toMul, rfl⟩
    rw [← ῤt K M L z B] at C
    exact Additive.ofMul.injective (by simpa using C)
namespace Ò
variable {D : Ã G} {A : Rep ℤ G}
lemma ὧ
    (v : Ò D A)
    [Æ G] [ð G] [Ğ G]
    [ā G] (C : Ť.Μ D A v)
    (_ : v.Ĩ D)
    (K M : Ü G) (L : Â G)
    (z : L.1 ≤ M.Á.1)
    (k : M.Á.1 ≤ K.Á.1)
    [ῥ K.Á L]
    [ῦ K.Á L]
    [R : ῥ K.Á M.Á]
    [I : ῦ K.Á M.Á]
    [ῥ M.Á L]
    [ῦ M.Á L] :
    let E := D.õ A v C M L z
    let r := D.õ A v C K L (z.trans k)
    let F := D.õ A v C K M.Á k
    let i := ᾅ
      (ŗ K.Á M.Á L z k)
    let q := ᾅ
      (í K.Á M.Á L z k)
    let n := Ņ A K.Á M.Á L z k
    let p := ĭ A K.Á M.Á L z k
    Δ q ∧
      (∀ x, r (i x) = n (E x)) ∧
      (∀ x, p (r x) = F (q x)) := by
  let V : æ G :=
    { Á := M
      Ê := K
      Ä := k
      ă := I }
  let U : æ G :=
    { Á := K
      Ê := K
      Ä := le_rfl
      ă := (Ç.refl K.Á).ě }
  let E := D.õ A v C M L z
  let r := D.õ A v C K L (z.trans k)
  let F := D.õ A v C K M.Á k
  let i := ᾅ
    (ŗ K.Á M.Á L z k)
  let q := ᾅ
    (í K.Á M.Á L z k)
  let n := Ņ A K.Á M.Á L z k
  let p := ĭ A K.Á M.Á L z k
  have X : Δ q := by
    intro y
    obtain ⟨x, W⟩ := ἵ
      K.Á M.Á L z k y.toMul
    refine ⟨ἀ x, ?_⟩
    exact Additive.toMul.injective W
  have O : ∀ x, r (i x) = n (E x) := by
    intro x
    have B := D.ϫ
      A v C V L L (z.trans k) z le_rfl
    simpa only [r, E, n, i, Ņ,
      ŗ, ἢ,
      AddMonoidHom.comp_apply] using
        (ď (fun f ↦ f x) B).symm
  have J : ∀ x, p (r x) = F (q x) := by
    intro x
    have B := D.ϫ
      A v C U M.Á L k (z.trans k) z
    rw [έ,
      Ὢ] at B
    simpa only [r, F, p, q, AddMonoidHom.comp_apply] using
      ď (fun f ↦ f x) B
  exact ⟨X, O, J⟩
lemma Ἳ
    (v : Ò D A) (W : Ď A)
    [Æ G] [ð G] [Ğ G]
    [ā G] (B : Ť.Μ D A v)
    (q : v.Ĩ D)
    (K : Ü G) (L : Ç K.Á)
    [Ζ L.É] :
    letI : ῦ K.Á L.Á := L.ě
    Ϝ
      (D.õ A v B K L.Á L.Ä) := by
  let : ῦ K.Á L.Á := L.ě
  let S := L.Ĉ D
  let M := L.ü D
  let d : L.Á.1 ≤ M.1 :=
    L.ì S
  let k : M.1 ≤ K.Á.1 :=
    L.ï S
  let hLnormal :
      ῥ K.Á L.Á := by
    simpa only using L.İ
  let U : ῦ K.Á L.Á := by
    simpa only using L.ě
  let T : ῥ K.Á M :=
    L.ὁ S ἃ
  let V : ῦ K.Á M :=
    L.ϥ S
  let H : ῥ M L.Á :=
    L.ŕ S
  let J : ῦ M L.Á :=
    L.Ľ S
  let z : ῦ (å G) M :=
    Ç.ἂ k (ø K.Á)
  let Z : Ü G := ⟨M, z⟩
  let O : Ζ
      (ῤ M L.Á) :=
    L.ῥu S
  obtain ⟨g, γ⟩ := Ω
    (α := ῤ M L.Á)
  let X : ÿ Z :=
    { Á := L.Á
      Ä := d
      İ := H
      ě := J
      ἑ := g
      ἡ := γ }
  let F := D.õ A v B Z L.Á d
  let r := D.õ A v B K L.Á (d.trans k)
  let E := D.õ A v B K M k
  have f : Ϝ F :=
    v.ϸ
      W B q Z X
        (L.ἐ D)
  have C : Ϝ E :=
    (v.ῤi q B K M k
      (L.ᾼ D)).bijective
  obtain ⟨β, R, P⟩ :=
    ὧ
      v B q K Z L.Á d k
  exact ῤa
    (ᾅ
      (ŗ K.Á M L.Á d k))
    (ᾅ
      (í K.Á M L.Á d k))
    (Ņ A K.Á M L.Á d k)
    (ĭ A K.Á M L.Á d k)
    F r E
    (ᾪ K.Á M L.Á d k)
    (ᾝ A K.Á M L.Á d k)
    β (L.ῤw A W D)
    R P f C
end Ò
end
end Ð
namespace ΰv
open Ð Ŀ ŋ
section
variable {G : Type} [ē G] [Í G] [Æ G] [ð G] [Ğ G]
variable (A : Rep.{0} ℤ G)
def degreeOf (d : G →* Ļ (ê.Z)) (b : Continuous d) (a : Function.Surjective d) : Ã G :=
  ⟨⟨e.symm.toMonoidHom.comp d,ê.continuous_inv.comp b⟩,e.symm.surjective.comp a⟩
omit [Æ G] [ð G] [Ğ G] in
lemma Ύa (d : G →* Ļ (ê.Z)) (k : Continuous d) (b : Function.Surjective d) :
    e.toMonoidHom.comp (degreeOf d k b).Þ.toMonoidHom = d :=
  MonoidHom.ext fun _ ↦ e.apply_symm_apply _
def valueOf (d : G →* Ļ (ê.Z)) (v : Å A (å G) →+ (ê.Z))
    (W : Continuous d) (X : Function.Surjective d) (P : ∀ m : ℤ, (m : (ê.Z)) ∈ v.range)
    (L : ∀ (n : ℕ+) (x : Å A (å G)), (v x).val n = 0 →
      ∃ y : Å A (å G), (n : ℕ) • v y = v x)
    (k : ∀ (H : Â G) [(U H).FiniteIndex] (z : (ê.Z)),
      (∃ a : B A (å G), N A (å G) H a.val ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) : Ò (degreeOf d W X) A := by
  let D := degreeOf d W X
  let i := ê.equiv
  have d' := Ύa d W X
  let J := i.symm.toAddMonoidHom.comp v
  have E (a) : i (J a) = v a := i.apply_symm_apply _
  have Y (m : ℤ) : (m : ú) ∈ J.range := by
    obtain ⟨x,R⟩ := P m
    exact ⟨x,i.injective ((E x).trans (R.trans (ℭ m).symm))⟩
  exact {
    toAddMonoidHom := J
    ⅎ := Y
    Ὧ := fun n hn ↦
      (Ύm J Y ⟨n,hn⟩).mpr fun x R ↦ by
        have β : (v x).val ⟨n,hn⟩ = 0 :=
          (ď (fun a : ê.Z ↦ a.val ⟨n,hn⟩) (E x).symm).trans R
        obtain ⟨y,α⟩ := L ⟨n,hn⟩ x β
        refine ⟨y, i.injective ?_⟩
        rw [map_nsmul,E,E]
        exact α
    Ὺt := fun K ↦ by
      let := ℬ K
      apply (Ὺx A D J K).mpr
      rw [d']
      intro z
      constructor
      · rintro ⟨a,Q,V⟩
        obtain ⟨b,T⟩ := (k K.Á z).mp ⟨a,Q,(E a).symm.trans V⟩
        exact ⟨b,(ď (((U K.Á).map d).index • ·) (E b)).trans T⟩
      · rintro ⟨a,Q⟩
        obtain ⟨b,T,V⟩ := (k K.Á z).mpr
          ⟨a,(ď (((U K.Á).map d).index • ·) (E a).symm).trans Q⟩
        exact ⟨b,T,(E b).trans V⟩
  }
omit [Æ G] [ð G] [Ğ G] in
lemma realize (d : G →* Ļ (ê.Z)) (v : Å A (å G) →+ (ê.Z))
    (J : Continuous d) (K : Function.Surjective d) (E : ∀ m : ℤ, (m : (ê.Z)) ∈ v.range)
    (w : ∀ (n : ℕ+) (x : Å A (å G)), (v x).val n = 0 →
      ∃ y : Å A (å G), (n : ℕ) • v y = v x)
    (k : ∀ (H : Â G) [(U H).FiniteIndex] (z : (ê.Z)),
      (∃ a : B A (å G), N A (å G) H a.val ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) :
    ∃ (D : Ã G) (V : Ò D A),
      ŋ.e.toMonoidHom.comp D.Þ.1 = d ∧
      ê.equiv.toAddMonoidHom.comp V.toAddMonoidHom = v := by
  let D := degreeOf d J K
  let V := valueOf A d v J K E w k
  refine ⟨D,V,Ύa d J K,?_⟩
  apply AddMonoidHom.ext
  intro x
  exact ê.equiv.apply_symm_apply (v x)
end
end ΰv
section
open Ð ᾱ ῄ
theorem OMA_TUNNELL_P1.sol :
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p : S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  let Q := fun p : P => U (H p) ⧸ M (H p) (J p)
  let W := fun p : P => AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  (∀ p : P, ∀ [Fintype (Q p)] [IsCyclic (Q p)],
    let C := (Rep.res (U (H p)).subtype A).quotientToInvariants (M (H p) (J p))
    Nat.card (tateCohomology C 0) = Nat.card (Q p) ∧ Subsingleton (tateCohomology C (-1))) →
  ∀ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
)
 := by
  intro G A
  dsimp only
  intro d v U Z T W g q r k p B
  obtain ⟨D,V,β,α⟩ := ΰv.realize A d v U Z T W (by
    intro H _ z
    constructor
    · rintro ⟨a,⟨b,N⟩,w⟩
      exact (g H z).mp ⟨a,b,N,w⟩
    · intro Y
      obtain ⟨a,b,N,w⟩ := (g H z).mpr Y
      exact ⟨a,⟨b,N⟩,w⟩)
  subst d v
  have Q : Ď A := (Ŀ.Ύt A).mp (by
    intro H J fi hj İ ft cyclic
    let u : P G := ⟨(H,J),fi,hj,İ,@Finite.of_fintype _ ft⟩
    exact @q u ft cyclic)
  let K := Ŀ.Ὺi (H p)
  let E : Ç K.Á := ⟨J p,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  let : IsCyclic E.É := B
  have X := (V.Ἳ Q
    (family D A V r k) (V.ᾁ Q) K E).1
  intro x y h
  exact X (ď (Ϥ A K E).symm h)
end

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA_TUNNELL_P1.sol
