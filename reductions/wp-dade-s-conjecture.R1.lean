import OMAStatements.S_wp_dade_s_conjecture

/-!
Reduction of the ordinary blockwise form of Dade's conjecture from universe-polymorphic finite
groups (G : Type u) to small finite groups (G : Type) split into the solvable case
(Group.IsSolvable G) and the non-solvable case (not Group.IsSolvable G).

Unconditional results established before splitting:
1. Complete p-regular group-order discharge (defect_eq_zero_of_not_dvd): whenever p does not divide
   Nat.card G (including all trivial groups), padicValNat p (Nat.card G) = 0 forces defect p psi = 0
   for every irreducible character psi, vacuously resolving Dade's conjecture.
2. Cayley embedding universe reduction (exists_cayley_perm_subgroup): every finite group G : Type u
   is isomorphic via its left-regular permutation action to a subgroup K of Equiv.Perm (Fin n) in
   Type 0.
3. Full isomorphism invariance across arbitrary multiplicative equivalences phi : G_1 ≃* G_2 across
   universes for IrreducibleCharacter, centralValue, SameBlock, defect, restrictedCentralValue,
   InducesToBlock, localCount, TrivialPCore, IsPChain, chainNormalizer, and alternatingCount.
-/

open OMA.S_wp_dade_s_conjecture
open scoped BigOperators

namespace OMA.R_wp_dade_s_conjecture_R1

universe u v

private lemma defect_eq_zero_of_not_dvd {G : Type u} [Group G]
    {p : ℕ} (hndvd : ¬ p ∣ Nat.card G) (ψ : IrreducibleCharacter G) :
    defect p ψ = 0 := by
  unfold defect
  rw [padicValNat.eq_zero_of_not_dvd hndvd, Nat.zero_sub]

private lemma exists_cayley_perm_subgroup (G : Type u) [Group G] [Finite G] :
    ∃ (n : ℕ) (K : Subgroup (Equiv.Perm (Fin n))), Nonempty (G ≃* K) := by
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin G
  let ePerm : Equiv.Perm G ≃* Equiv.Perm (Fin n) :=
    { toEquiv := Equiv.permCongr eFin
      map_mul' := fun σ τ => by
        ext x
        simp [Equiv.permCongr_apply] }
  let ι : G →* Equiv.Perm (Fin n) := ePerm.toMonoidHom.comp (MulAction.toPermHom G G)
  have hι : Function.Injective ι := by
    intro g₁ g₂ hg
    have hperm : MulAction.toPermHom G G g₁ = MulAction.toPermHom G G g₂ :=
      ePerm.injective hg
    have h1 := Equiv.congr_fun hperm (1 : G)
    simpa [MulAction.toPerm_apply] using h1
  refine ⟨n, ι.range, ⟨MulEquiv.ofBijective ι.rangeRestrict ⟨?_, ι.rangeRestrict_surjective⟩⟩⟩
  intro g₁ g₂ hg
  exact hι (congr_arg Subtype.val hg)

private lemma irreducibleCharacter_ext {G : Type u} [Group G]
    {χ₁ χ₂ : IrreducibleCharacter G}
    (hdeg : χ₁.degree = χ₂.degree) (hval : χ₁.values = χ₂.values) : χ₁ = χ₂ := by
  cases χ₁; cases χ₂
  cases hdeg
  cases hval
  rfl

private lemma exists_map_irreducibleCharacter {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] (φ : G₁ ≃* G₂) (χ : IrreducibleCharacter G₁) :
    ∃ χ' : IrreducibleCharacter G₂,
      χ'.degree = χ.degree ∧ ∀ g : G₁, χ'.values (φ g) = χ.values g := by
  obtain ⟨ρ, hρ_irr, hρ_val⟩ := χ.realized
  let ρ' : Representation ℂ G₂ (Fin χ.degree → ℂ) := ρ.comp φ.symm.toMonoidHom
  let eSub : Subrepresentation ρ ≃o Subrepresentation ρ' :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g₂ v hv => S.apply_mem_toSubmodule (φ.symm g₂) hv }
      invFun := fun T =>
        { toSubmodule := T.toSubmodule
          apply_mem_toSubmodule := fun g₁ v hv => by
            simpa [ρ'] using T.apply_mem_toSubmodule (φ g₁) hv }
      left_inv := fun S => by cases S; rfl
      right_inv := fun T => by cases T; rfl
      map_rel_iff' := Iff.rfl }
  have hρ'_irr : ρ'.IsIrreducible := (OrderIso.isSimpleOrder_iff eSub).mp hρ_irr
  refine ⟨⟨χ.degree, χ.positive, ρ'.character, ⟨ρ', hρ'_irr, rfl⟩⟩, rfl, fun g => ?_⟩
  simp [ρ', Representation.character, hρ_val]

private lemma isConj_map_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (a b : G₁) : IsConj (φ a) (φ b) ↔ IsConj a b := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c₂, hc₂⟩
    refine ⟨φ.symm c₂, φ.injective ?_⟩
    simpa [map_mul, map_inv] using hc₂
  · rintro ⟨c₁, hc₁⟩
    refine ⟨φ c₁, ?_⟩
    simpa [map_mul, map_inv] using congr_arg φ hc₁

private lemma centralValue_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hdeg : χ₂.degree = χ₁.degree) (hval : ∀ g : G₁, χ₂.values (φ g) = χ₁.values g)
    (g : G₁) : centralValue χ₂ (φ g) = centralValue χ₁ g := by
  have hcard : Nat.card {h₂ : G₂ // IsConj (φ g) h₂} = Nat.card {h₁ : G₁ // IsConj g h₁} := by
    symm
    exact Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv (fun h => (isConj_map_iff φ g h).symm))
  unfold centralValue
  rw [hcard, hval g, hdeg]

private lemma sameBlock_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (P : Ideal AlgebraicIntegers)
    {χ₁ ψ₁ : IrreducibleCharacter G₁} {χ₂ ψ₂ : IrreducibleCharacter G₂}
    (hχd : χ₂.degree = χ₁.degree) (hχv : ∀ g : G₁, χ₂.values (φ g) = χ₁.values g)
    (hψd : ψ₂.degree = ψ₁.degree) (hψv : ∀ g : G₁, ψ₂.values (φ g) = ψ₁.values g) :
    SameBlock P χ₂ ψ₂ ↔ SameBlock P χ₁ ψ₁ := by
  constructor
  · intro h g
    have hg := h (φ g)
    rwa [centralValue_congr φ hχd hχv g, centralValue_congr φ hψd hψv g] at hg
  · intro h g₂
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    rw [centralValue_congr φ hχd hχv g, centralValue_congr φ hψd hψv g]
    exact h g

private lemma defect_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (p : ℕ) {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hdeg : χ₂.degree = χ₁.degree) : defect p χ₂ = defect p χ₁ := by
  unfold defect
  rw [Nat.card_congr φ.toEquiv, hdeg]

private lemma restrictedCentralValue_congr {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (φ : G₁ ≃* G₂) (H : Subgroup G₁)
    {ψ₁ : IrreducibleCharacter H} {ψ₂ : IrreducibleCharacter (H.map φ.toMonoidHom)}
    (hdeg : ψ₂.degree = ψ₁.degree)
    (hval : ∀ h : H, ψ₂.values (φ.subgroupMap H h) = ψ₁.values h) (g : G₁) :
    restrictedCentralValue (H.map φ.toMonoidHom) ψ₂ (φ g) =
      restrictedCentralValue H ψ₁ g := by
  unfold restrictedCentralValue
  have hsum1 : @Finset.sum H ℂ _ (@Finset.univ H (Fintype.ofFinite H))
      (fun h : H => @ite ℂ (IsConj g (h : G₁)) (Classical.propDecidable _) (ψ₁.values h) 0) =
      ∑ᶠ h : H, @ite ℂ (IsConj g (h : G₁)) (Classical.propDecidable _) (ψ₁.values h) 0 := by
    symm
    exact @finsum_eq_sum_of_fintype H ℂ _ (Fintype.ofFinite H) _
  have hsum2 : @Finset.sum (H.map φ.toMonoidHom) ℂ _
      (@Finset.univ (H.map φ.toMonoidHom) (Fintype.ofFinite (H.map φ.toMonoidHom)))
      (fun h' : H.map φ.toMonoidHom =>
        @ite ℂ (IsConj (φ g) (h' : G₂)) (Classical.propDecidable _) (ψ₂.values h') 0) =
      ∑ᶠ h' : H.map φ.toMonoidHom,
        @ite ℂ (IsConj (φ g) (h' : G₂)) (Classical.propDecidable _) (ψ₂.values h') 0 := by
    symm
    exact @finsum_eq_sum_of_fintype (H.map φ.toMonoidHom) ℂ _
      (Fintype.ofFinite (H.map φ.toMonoidHom)) _
  rw [hsum1, hsum2, hdeg]
  congr 1
  have hreindex :
      (∑ᶠ h' : H.map φ.toMonoidHom,
        @ite ℂ (IsConj (φ g) (h' : G₂)) (Classical.propDecidable _) (ψ₂.values h') 0) =
      ∑ᶠ h : H,
        @ite ℂ (IsConj (φ g) ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G₂))
          (Classical.propDecidable _) (ψ₂.values (φ.subgroupMap H h)) 0 :=
    (finsum_comp_equiv (φ.subgroupMap H).toEquiv
      (f := fun h' : H.map φ.toMonoidHom =>
        @ite ℂ (IsConj (φ g) (h' : G₂)) (Classical.propDecidable _) (ψ₂.values h') 0)).symm
  rw [hreindex]
  apply finsum_congr
  intro h
  have hcoe : ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G₂) = φ (h : G₁) := rfl
  have hconj : IsConj (φ g) ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G₂) ↔
      IsConj g (h : G₁) := by
    rw [hcoe]
    exact isConj_map_iff φ g (h : G₁)
  by_cases hc : IsConj g (h : G₁)
  · rw [if_pos (hconj.mpr hc), if_pos hc, hval h]
  · rw [if_neg (fun h' => hc (hconj.mp h')), if_neg hc]

private lemma inducesToBlock_congr {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (φ : G₁ ≃* G₂) (P : Ideal AlgebraicIntegers) (H : Subgroup G₁)
    {ψ₁ : IrreducibleCharacter H} {ψ₂ : IrreducibleCharacter (H.map φ.toMonoidHom)}
    (hψd : ψ₂.degree = ψ₁.degree)
    (hψv : ∀ h : H, ψ₂.values (φ.subgroupMap H h) = ψ₁.values h)
    {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hχd : χ₂.degree = χ₁.degree) (hχv : ∀ g : G₁, χ₂.values (φ g) = χ₁.values g) :
    InducesToBlock P (H.map φ.toMonoidHom) ψ₂ χ₂ ↔ InducesToBlock P H ψ₁ χ₁ := by
  constructor
  · intro h g
    have hg := h (φ g)
    rwa [restrictedCentralValue_congr φ H hψd hψv g, centralValue_congr φ hχd hχv g] at hg
  · intro h g₂
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    rw [restrictedCentralValue_congr φ H hψd hψv g, centralValue_congr φ hχd hχv g]
    exact h g

private lemma localCount_congr {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (φ : G₁ ≃* G₂) (p d : ℕ) (P : Ideal AlgebraicIntegers)
    {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hχd : χ₂.degree = χ₁.degree) (hχv : ∀ g : G₁, χ₂.values (φ g) = χ₁.values g)
    (H : Subgroup G₁) :
    localCount p d P χ₂ (H.map φ.toMonoidHom) = localCount p d P χ₁ H := by
  let eH : H ≃* H.map φ.toMonoidHom := φ.subgroupMap H
  let fwd : IrreducibleCharacter H → IrreducibleCharacter (H.map φ.toMonoidHom) :=
    fun ψ => Classical.choose (exists_map_irreducibleCharacter eH ψ)
  have hfwd : ∀ ψ, (fwd ψ).degree = ψ.degree ∧ ∀ h : H, (fwd ψ).values (eH h) = ψ.values h :=
    fun ψ => Classical.choose_spec (exists_map_irreducibleCharacter eH ψ)
  let bwd : IrreducibleCharacter (H.map φ.toMonoidHom) → IrreducibleCharacter H :=
    fun ψ' => Classical.choose (exists_map_irreducibleCharacter eH.symm ψ')
  have hbwd : ∀ ψ', (bwd ψ').degree = ψ'.degree ∧
      ∀ h' : H.map φ.toMonoidHom, (bwd ψ').values (eH.symm h') = ψ'.values h' :=
    fun ψ' => Classical.choose_spec (exists_map_irreducibleCharacter eH.symm ψ')
  let eChar : IrreducibleCharacter H ≃ IrreducibleCharacter (H.map φ.toMonoidHom) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ψ => by
        apply irreducibleCharacter_ext ((hbwd (fwd ψ)).1.trans (hfwd ψ).1)
        ext h
        calc (bwd (fwd ψ)).values h
            = (bwd (fwd ψ)).values (eH.symm (eH h)) := by rw [eH.symm_apply_apply]
          _ = (fwd ψ).values (eH h) := (hbwd (fwd ψ)).2 (eH h)
          _ = ψ.values h := (hfwd ψ).2 h
      right_inv := fun ψ' => by
        apply irreducibleCharacter_ext ((hfwd (bwd ψ')).1.trans (hbwd ψ').1)
        ext h'
        calc (fwd (bwd ψ')).values h'
            = (fwd (bwd ψ')).values (eH (eH.symm h')) := by rw [eH.apply_symm_apply]
          _ = (bwd ψ').values (eH.symm h') := (hfwd (bwd ψ')).2 (eH.symm h')
          _ = ψ'.values h' := (hbwd ψ').2 h' }
  unfold localCount
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv eChar (fun ψ => ?_))
  have hd_eq : defect p (eChar ψ) = defect p ψ := defect_congr eH p (hfwd ψ).1
  have hind_eq : InducesToBlock P (H.map φ.toMonoidHom) (eChar ψ) χ₂ ↔ InducesToBlock P H ψ χ₁ :=
    inducesToBlock_congr φ P H (hfwd ψ).1 (hfwd ψ).2 hχd hχv
  rw [hd_eq, hind_eq]

private lemma subgroup_map_eq_bot_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (Q : Subgroup G₁) :
    Q.map φ.toMonoidHom = ⊥ ↔ Q = ⊥ := by
  constructor
  · intro h
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      have hmem : φ x ∈ (⊥ : Subgroup G₂) := h ▸ Subgroup.mem_map_of_mem φ.toMonoidHom hx
      exact (map_eq_one_iff φ φ.injective).mp (Subgroup.mem_bot.mp hmem)
    · rintro rfl
      exact Q.one_mem
  · rintro rfl
    simp

private lemma isPGroup_map_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (p : ℕ) (Q : Subgroup G₁) :
    IsPGroup p (Q.map φ.toMonoidHom) ↔ IsPGroup p Q := by
  constructor
  · intro h
    exact h.of_surjective (φ.subgroupMap Q).symm.toMonoidHom (φ.subgroupMap Q).symm.surjective
  · intro h
    exact h.map φ.toMonoidHom

private lemma normal_map_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (Q : Subgroup G₁) :
    (Q.map φ.toMonoidHom).Normal ↔ Q.Normal := by
  constructor
  · intro hN
    refine ⟨fun q hq g => ?_⟩
    have hmem : φ g * φ q * (φ g)⁻¹ ∈ Q.map φ.toMonoidHom :=
      hN.conj_mem (φ q) (Subgroup.mem_map_of_mem φ.toMonoidHom hq) (φ g)
    rw [← map_inv, ← map_mul, ← map_mul] at hmem
    rcases Subgroup.mem_map.mp hmem with ⟨x, hx, hxeq⟩
    exact φ.injective hxeq ▸ hx
  · intro hN
    refine ⟨fun q₂ hq₂ g₂ => ?_⟩
    rcases Subgroup.mem_map.mp hq₂ with ⟨q, hq, rfl⟩
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    have hmem : g * q * g⁻¹ ∈ Q := hN.conj_mem q hq g
    simpa [map_mul, map_inv] using Subgroup.mem_map_of_mem φ.toMonoidHom hmem

private lemma trivialPCore_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (p : ℕ) : TrivialPCore (G := G₂) p ↔ TrivialPCore (G := G₁) p := by
  constructor
  · intro h2 Q hN hpQ
    exact (subgroup_map_eq_bot_iff φ Q).mp
      (h2 (Q.map φ.toMonoidHom) ((normal_map_iff φ Q).mpr hN) ((isPGroup_map_iff φ p Q).mpr hpQ))
  · intro h1 Q' hN' hpQ'
    exact (subgroup_map_eq_bot_iff φ.symm Q').mp
      (h1 (Q'.map φ.symm.toMonoidHom) ((normal_map_iff φ.symm Q').mpr hN')
        ((isPGroup_map_iff φ.symm p Q').mpr hpQ'))

private lemma map_normalizer_eq {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (Q : Subgroup G₁) :
    (Subgroup.normalizer (Q : Set G₁)).map φ.toMonoidHom =
      Subgroup.normalizer ((Q.map φ.toMonoidHom : Subgroup G₂) : Set G₂) := by
  ext g₂
  obtain ⟨g, rfl⟩ := φ.surjective g₂
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Subgroup.mem_normalizer_iff]
  constructor
  · intro hg x₂
    obtain ⟨x, rfl⟩ := φ.surjective x₂
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    rw [← map_inv, ← map_mul, ← map_mul]
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    exact hg x
  · intro hg x
    have hx := hg (φ x)
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hx
    rw [← map_inv, ← map_mul, ← map_mul] at hx
    simpa only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx

private lemma chainNormalizer_map {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (C : List (Subgroup G₁)) :
    chainNormalizer (C.map (Subgroup.map φ.toMonoidHom)) =
      (chainNormalizer C).map φ.toMonoidHom := by
  induction C with
  | nil =>
    unfold chainNormalizer
    ext g₂
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    simp
  | cons Q L ih =>
    have hc1 : chainNormalizer (Q :: L) =
        Subgroup.normalizer (Q : Set G₁) ⊓ chainNormalizer L := rfl
    have hc2 : chainNormalizer ((Q :: L).map (Subgroup.map φ.toMonoidHom)) =
        Subgroup.normalizer ((Q.map φ.toMonoidHom : Subgroup G₂) : Set G₂) ⊓
          chainNormalizer (L.map (Subgroup.map φ.toMonoidHom)) := rfl
    rw [hc2, hc1, ih, ← map_normalizer_eq φ Q]
    ext g₂
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

private lemma alternatingCount_congr {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (φ : G₁ ≃* G₂) (p d : ℕ) (P : Ideal AlgebraicIntegers)
    {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hχd : χ₂.degree = χ₁.degree) (hχv : ∀ g : G₁, χ₂.values (φ g) = χ₁.values g) :
    alternatingCount p d P χ₁ = alternatingCount p d P χ₂ := by
  let eSub : Subgroup G₁ ≃o Subgroup G₂ :=
    { toFun := Subgroup.map φ.toMonoidHom
      invFun := Subgroup.map φ.symm.toMonoidHom
      left_inv := fun Q => by ext x; simp
      right_inv := fun Q' => by ext x'; simp
      map_rel_iff' := by
        intro A B
        constructor
        · intro h x hx
          rcases Subgroup.mem_map.mp (h (Subgroup.mem_map_of_mem φ.toMonoidHom hx)) with
            ⟨y, hy, hyeq⟩
          exact φ.injective hyeq ▸ hy
        · exact Subgroup.map_mono }
  unfold alternatingCount
  rw [← finsum_comp_equiv (Equiv.listEquivOfEquiv eSub.toEquiv)]
  apply finsum_congr
  intro C
  have hmap_eq : Equiv.listEquivOfEquiv eSub.toEquiv C = C.map (Subgroup.map φ.toMonoidHom) := by
    induction C with
    | nil => rfl
    | cons Q L ih => exact congr_arg (List.cons (Subgroup.map φ.toMonoidHom Q)) ih
  rw [hmap_eq]
  have hchain : IsPChain p (C.map (Subgroup.map φ.toMonoidHom)) ↔ IsPChain p C := by
    unfold IsPChain
    rw [List.pairwise_map]
    refine and_congr ?_ ?_
    · exact List.Pairwise.iff (fun A B => eSub.lt_iff_lt)
    · rw [List.forall_mem_map]
      refine forall₂_congr (fun Q _ => and_congr ?_ (isPGroup_map_iff φ p Q))
      exact not_congr (subgroup_map_eq_bot_iff φ Q)
  by_cases hc : IsPChain p C
  · rw [if_pos hc, if_pos (hchain.mpr hc), List.length_map]
    dsimp only
    rw [chainNormalizer_map φ C]
    have hcard : Nat.card ((chainNormalizer C).map φ.toMonoidHom) =
        Nat.card (chainNormalizer C) :=
      (Nat.card_congr (φ.subgroupMap (chainNormalizer C)).toEquiv).symm
    have hloc : localCount p d P χ₂ ((chainNormalizer C).map φ.toMonoidHom) =
        localCount p d P χ₁ (chainNormalizer C) :=
      localCount_congr φ p d P hχd hχv (chainNormalizer C)
    rw [hcard, hloc]
  · rw [if_neg hc, if_neg (fun hc' => hc (hchain.mp hc'))]

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, alternatingCount p d P χ = 0

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, alternatingCount p d P χ = 0

theorem main : H1 → H2 → type_of% @OMA.S_wp_dade_s_conjecture.main := by
  intro h1 h2 G _ _ p hp hcore P hPmax hpP χ hpos d
  by_cases hdvd : p ∣ Nat.card G
  · obtain ⟨n, K, ⟨φ⟩⟩ := exists_cayley_perm_subgroup G
    obtain ⟨χ₀, hχd, hχv⟩ := exists_map_irreducibleCharacter φ χ
    rcases hpos with ⟨ψ, hblk, hdef⟩
    obtain ⟨ψ₀, hψd, hψv⟩ := exists_map_irreducibleCharacter φ ψ
    have hdvd₀ : p ∣ Nat.card K := by
      rwa [← Nat.card_congr φ.toEquiv]
    have hcore₀ : TrivialPCore (G := K) p := (trivialPCore_congr φ p).mpr hcore
    have hblk₀ : SameBlock P χ₀ ψ₀ := (sameBlock_congr φ P hχd hχv hψd hψv).mpr hblk
    have hdef₀ : 0 < defect p ψ₀ := by
      rwa [defect_congr φ p hψd]
    rw [alternatingCount_congr φ p d P hχd hχv]
    by_cases hsolv : Group.IsSolvable K
    · exact h1 K hsolv p hp hdvd₀ hcore₀ P hPmax hpP χ₀ ⟨ψ₀, hblk₀, hdef₀⟩ d
    · exact h2 K hsolv p hp hdvd₀ hcore₀ P hPmax hpP χ₀ ⟨ψ₀, hblk₀, hdef₀⟩ d
  · rcases hpos with ⟨ψ, _, hdef⟩
    rw [defect_eq_zero_of_not_dvd hdvd ψ] at hdef
    exact False.elim (Nat.not_lt_zero 0 hdef)

end OMA.R_wp_dade_s_conjecture_R1
