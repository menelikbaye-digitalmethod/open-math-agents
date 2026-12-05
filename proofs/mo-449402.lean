import OMAStatements.S_mo_449402

open IntermediateField

namespace Scr

lemma isGalois_sup (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [hK : IsGalois ℚ K] [hM : IsGalois ℚ M]
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] : IsGalois ℚ ↥(K ⊔ M) := by
  have nK : Normal ℚ ↥K := @IsGalois.to_normal _ _ _ _ _ hK
  have nM : Normal ℚ ↥M := @IsGalois.to_normal _ _ _ _ _ hM
  have nS := @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ K M (by exact nK) (by exact nM)
  exact isGalois_iff.mpr ⟨inferInstance, by exact nS⟩

lemma restrict_top (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    K.restrict (le_sup_left : K ≤ K ⊔ M) ⊔ M.restrict (le_sup_right : M ≤ K ⊔ M) = ⊤ := by
  rw [← lift_inj, lift_top, lift_sup, lift_restrict le_sup_left, lift_restrict le_sup_right]

lemma gal_sup_prod (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [hK : IsGalois ℚ K] [hM : IsGalois ℚ M]
    [fK : FiniteDimensional ℚ K] [fM : FiniteDimensional ℚ M] (h : K ⊓ M = ⊥) :
    Nonempty (Gal(↥(K ⊔ M)/ℚ) ≃* Gal(↥K/ℚ) × Gal(↥M/ℚ)) := by
  haveI : IsGalois ℚ ↥(K ⊔ M) := isGalois_sup K M
  let K' : IntermediateField ℚ ↥(K ⊔ M) := K.restrict le_sup_left
  let M' : IntermediateField ℚ ↥(K ⊔ M) := M.restrict le_sup_right
  let eK : K ≃ₐ[ℚ] K' := restrictAlgEquiv le_sup_left
  let eM : M ≃ₐ[ℚ] M' := restrictAlgEquiv le_sup_right
  haveI : IsGalois ℚ K' := IsGalois.of_algEquiv eK
  haveI : IsGalois ℚ M' := IsGalois.of_algEquiv eM
  let f : Gal(↥(K ⊔ M)/ℚ) →* Gal(↥K'/ℚ) × Gal(↥M'/ℚ) :=
    (AlgEquiv.restrictNormalHom K').prod (AlgEquiv.restrictNormalHom M')
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have h1 : AlgEquiv.restrictNormalHom K' σ = 1 := congrArg Prod.fst hσ
    have h2 : AlgEquiv.restrictNormalHom M' σ = 1 := congrArg Prod.snd hσ
    have hK : σ ∈ fixingSubgroup K' := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := AlgEquiv.restrictNormal_commutes σ K' ⟨x, hx⟩
      rw [show σ.restrictNormal K' = 1 from h1] at this
      simpa using this.symm
    have hM : σ ∈ fixingSubgroup M' := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := AlgEquiv.restrictNormal_commutes σ M' ⟨x, hx⟩
      rw [show σ.restrictNormal M' = 1 from h2] at this
      simpa using this.symm
    have : σ ∈ fixingSubgroup (K' ⊔ M') := by
      rw [fixingSubgroup_sup]; exact ⟨hK, hM⟩
    rw [show K' ⊔ M' = ⊤ from restrict_top K M, fixingSubgroup_top] at this
    exact this
  have : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
  have : FiniteDimensional ℚ M' := LinearEquiv.finiteDimensional eM.toLinearEquiv
  have hcard : Nat.card (Gal(↥K'/ℚ) × Gal(↥M'/ℚ)) ≤ Nat.card Gal(↥(K ⊔ M)/ℚ) := by
    have ld := @IntermediateField.LinearDisjoint.of_inf_eq_bot _ _ _ _ _ K M hK (by exact fK) (by exact fM) h
    have e0 : Module.finrank ℚ ↥(K ⊔ M) = Module.finrank ℚ K * Module.finrank ℚ M := by
      exact ld.finrank_sup
    have e1 : Module.finrank ℚ K' = Module.finrank ℚ K := by exact eK.symm.toLinearEquiv.finrank_eq
    have e2 : Module.finrank ℚ M' = Module.finrank ℚ M := by exact eM.symm.toLinearEquiv.finrank_eq
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank ℚ K', IsGalois.card_aut_eq_finrank ℚ M',
      IsGalois.card_aut_eq_finrank ℚ ↥(K ⊔ M), e1, e2, e0]
  have hbij : Function.Bijective f := hinj.bijective_of_nat_card_le hcard
  exact ⟨(MulEquiv.ofBijective f hbij).trans
    (MulEquiv.prodCongr (AlgEquiv.autCongr eK.symm) (AlgEquiv.autCongr eM.symm))⟩


abbrev HH := Multiplicative (ZMod 2)
abbrev GG := HH × (ZMod 5)ˣ

def psi : Multiplicative (ZMod 4) →* HH :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

lemma psi_surj : Function.Surjective psi := by
  intro y
  refine ⟨Multiplicative.ofAdd (ZMod.cast (Multiplicative.toAdd y)), ?_⟩
  revert y
  decide

lemma psi_sq (x : Multiplicative (ZMod 4)) (hx : x ^ 2 = 1) : psi x = 1 := by
  revert x
  decide

lemma card_u5 : Nat.card (ZMod 5)ˣ = Nat.card (Multiplicative (ZMod 4)) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.card_eq_fintype_card]
  rfl

lemma card_u4 : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rfl

lemma e5 : Nonempty ((ZMod 5)ˣ ≃* Multiplicative (ZMod 4)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨mulEquivOfCyclicCardEq card_u5⟩

lemma e20 : Nonempty ((ZMod 20)ˣ ≃* GG) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have e4 : (ZMod 4)ˣ ≃* HH := mulEquivOfPrimeCardEq card_u4 (by simp)
  let c : ZMod (4 * 5) ≃+* ZMod 4 × ZMod 5 := ZMod.chineseRemainder (by norm_num)
  exact ⟨((Units.mapEquiv c.toMulEquiv).trans MulEquiv.prodUnits).trans
    (MulEquiv.prodCongr e4 (MulEquiv.refl _))⟩

lemma prim : ∃ ζ : (AlgebraicClosure ℚ), IsPrimitiveRoot ζ 20 := HasEnoughRootsOfUnity.prim


lemma cyc_adj {n : ℕ} [NeZero n] {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ n) :
    IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos n)).tower_top
  change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension ℚ

lemma inf_bot (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] (h2 : Module.finrank ℚ K = 2)
    (hn : ¬ K ≤ M) : K ⊓ M = ⊥ := by
  have hd : Module.finrank ℚ ↥(K ⊓ M) ∣ 2 := h2 ▸ IntermediateField.finrank_dvd_of_le_right inf_le_left
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    apply hn
    have : K ⊓ M = K := IntermediateField.eq_of_le_of_finrank_eq inf_le_left (h1.trans h2.symm)
    rw [← this]
    exact inf_le_right

theorem disproof : ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (φ : G →* H),
      Function.Surjective φ →
      (¬ ∃ σ : H →* G, φ.comp σ = MonoidHom.id H) →
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
        IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* H) ∧
        ∀ L : IntermediateField ℚ (AlgebraicClosure ℚ),
          IsGalois ℚ L → K ≤ L → IsEmpty ((L ≃ₐ[ℚ] L) ≃* G)) := by
  intro hmain
  obtain ⟨f5⟩ := e5
  obtain ⟨f20⟩ := e20
  obtain ⟨ζ, hζ⟩ := prim
  let φ : GG →* HH := psi.comp (f5.toMonoidHom.comp (MonoidHom.snd _ _))
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := psi_surj y
    exact ⟨(1, f5.symm x), by simp [φ, hx]⟩
  have hns : ¬ ∃ σ : HH →* GG, φ.comp σ = MonoidHom.id HH := by
    rintro ⟨σ, hσ⟩
    have hh : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    have hg : (σ (Multiplicative.ofAdd (1 : ZMod 2))) ^ 2 = 1 := by rw [← map_pow, hh, map_one]
    have h1 : φ (σ (Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
      apply psi_sq
      have : (σ (Multiplicative.ofAdd (1 : ZMod 2))).2 ^ 2 = 1 := by
        rw [← Prod.pow_snd, hg, Prod.snd_one]
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_snd, MulEquiv.coe_toMonoidHom]
      rw [← map_pow, this, map_one]
    have h2 := congrArg (fun g => g (Multiplicative.ofAdd (1 : ZMod 2))) hσ
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  obtain ⟨K, hKg, ⟨eK⟩, hK⟩ := hmain GG HH φ hsurj hns
  let M20 : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮ζ⟯
  let M5 : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮ζ ^ 4⟯
  have hζ5 : IsPrimitiveRoot (ζ ^ 4) 5 := hζ.pow (by norm_num) (by norm_num)
  have : IsCyclotomicExtension {20} ℚ M20 := cyc_adj hζ
  have : IsCyclotomicExtension {5} ℚ M5 := cyc_adj hζ5
  have g20 : Gal(↥M20/ℚ) ≃* (ZMod 20)ˣ :=
    IsCyclotomicExtension.autEquivPow M20 (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  have g5 : Gal(↥M5/ℚ) ≃* (ZMod 5)ˣ :=
    IsCyclotomicExtension.autEquivPow M5 (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  have gal20 : IsGalois ℚ M20 := IsCyclotomicExtension.isGalois {20} ℚ M20
  have gal5 : IsGalois ℚ M5 := IsCyclotomicExtension.isGalois {5} ℚ M5
  have fd5 : FiniteDimensional ℚ M5 := IsCyclotomicExtension.finiteDimensional {5} ℚ M5
  have h520 : M5 ≤ M20 := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) 4
  by_cases hle : K ≤ M20
  · exact (hK M20 gal20 hle).false (g20.trans f20)
  · have : Finite Gal(↥K/ℚ) := Finite.of_equiv _ eK.symm.toEquiv
    have fdK : FiniteDimensional ℚ K := IsGalois.finiteDimensional_of_finite ℚ K
    have h2 : Module.finrank ℚ K = 2 := by
      rw [← IsGalois.card_aut_eq_finrank ℚ K, Nat.card_congr eK.toEquiv]
      simp
    have hbot : K ⊓ M5 = ⊥ := inf_bot K M5 h2 (fun h => hle (h.trans h520))
    obtain ⟨p⟩ := gal_sup_prod K M5 hbot
    exact (hK (K ⊔ M5) (isGalois_sup K M5) le_sup_left).false
      (p.trans (MulEquiv.prodCongr eK g5))

end Scr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449402.main) := by
  exact Scr.disproof
