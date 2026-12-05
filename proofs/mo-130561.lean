import OMAStatements.S_mo_130561

-- Problem: extension classes and Galois cohomology (MathOverflow 130561)
-- Statement: statements/mo-130561.lean (OMA.S_mo_130561.main)
-- Counterexample for every field K: A = ℤ and C = ZMod 2 with trivial G_K-actions.
-- Then HomCont(C, A) = {0} so H¹(G_K, HomCont(C, A)) is a subsingleton, whereas
-- 0 → ℤ → ℤ × ZMod 2 → ZMod 2 → 0 (split) and 0 → ℤ → ℤ → ZMod 2 → 0 (non-split)
-- are non-isomorphic extensions because ℤ × ZMod 2 has 2-torsion and ℤ is torsion-free.

namespace OMA.P130561

open OMA.S_mo_130561

noncomputable section

abbrev trivAction (K M : Type) [Field K] [AddCommGroup M] :
    DistribMulAction (Field.absoluteGaloisGroup K) M where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma trivContinuousSMul (K M : Type) [Field K] [AddCommGroup M] :
    @ContinuousSMul (Field.absoluteGaloisGroup K) M (trivAction K M).toSMul _ ⊥ :=
  @ContinuousSMul.mk (Field.absoluteGaloisGroup K) M (trivAction K M).toSMul _ ⊥
    (@continuous_snd (Field.absoluteGaloisGroup K) M _ ⊥)

private lemma zmod2_hom_int_subsingleton : Subsingleton (ZMod 2 →+ ℤ) := by
  refine ⟨fun φ ψ => ?_⟩
  ext c
  have h0 : ∀ χ : ZMod 2 →+ ℤ, χ 1 = 0 := fun χ => by
    have h2 : χ 1 + χ 1 = 0 := by
      rw [← map_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero]
    omega
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · rw [map_zero, map_zero]
  · exact (h0 φ).trans (h0 ψ).symm

private abbrev extSplit (K : Type) [Field K]
    [DistribMulAction (Field.absoluteGaloisGroup K) ℤ]
    [DistribMulAction (Field.absoluteGaloisGroup K) (ZMod 2)]
    (hA : ∀ g : Field.absoluteGaloisGroup K, ∀ a : ℤ, g • a = a)
    (hC : ∀ g : Field.absoluteGaloisGroup K, ∀ c : ZMod 2, g • c = c) :
    Ext K ℤ (ZMod 2) where
  B := ℤ × ZMod 2
  addCommGroupB := inferInstance
  actionB := trivAction K (ℤ × ZMod 2)
  continuousSMulB := trivContinuousSMul K (ℤ × ZMod 2)
  i := AddMonoidHom.inl ℤ (ZMod 2)
  p := AddMonoidHom.snd ℤ (ZMod 2)
  i_smul g a := Prod.ext (hA g a).symm rfl
  p_smul g b := (hC g b.2).symm
  i_inj _ _ h := (Prod.mk.inj h).1
  p_surj k := ⟨(0, k), rfl⟩
  exact b :=
    ⟨fun hb => ⟨b.1, Prod.ext rfl hb.symm⟩, fun ⟨_, ha⟩ => by rw [← ha]; rfl⟩

private abbrev extNonSplit (K : Type) [Field K]
    [DistribMulAction (Field.absoluteGaloisGroup K) ℤ]
    [DistribMulAction (Field.absoluteGaloisGroup K) (ZMod 2)]
    (hA : ∀ g : Field.absoluteGaloisGroup K, ∀ a : ℤ, g • a = a)
    (hC : ∀ g : Field.absoluteGaloisGroup K, ∀ c : ZMod 2, g • c = c) :
    Ext K ℤ (ZMod 2) where
  B := ℤ
  addCommGroupB := inferInstance
  actionB := trivAction K ℤ
  continuousSMulB := trivContinuousSMul K ℤ
  i :=
    { toFun := fun n => 2 * n
      map_zero' := by simp
      map_add' := fun x y => by ring }
  p := Int.castAddHom (ZMod 2)
  i_smul g a := congrArg (2 * ·) (hA g a).symm
  p_smul g b := (hC g (b : ZMod 2)).symm
  i_inj _ _ h := by dsimp at h; omega
  p_surj k := ⟨(k.val : ℤ), by simp⟩
  exact b := by
    change (b : ZMod 2) = 0 ↔ ∃ a : ℤ, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

lemma not_equiv_aux (K : Type) [Field K]
    [DistribMulAction (Field.absoluteGaloisGroup K) ℤ]
    [DistribMulAction (Field.absoluteGaloisGroup K) (ZMod 2)]
    (hA : ∀ g : Field.absoluteGaloisGroup K, ∀ a : ℤ, g • a = a)
    (hC : ∀ g : Field.absoluteGaloisGroup K, ∀ c : ZMod 2, g • c = c) :
    ¬ Nonempty (ExtClasses K ℤ (ZMod 2) ≃ H1Cont K (HomCont K (ZMod 2) ℤ)) := by
  rintro ⟨e⟩
  have hsubHom : Subsingleton (HomCont K (ZMod 2) ℤ) :=
    haveI := zmod2_hom_int_subsingleton
    Subtype.val_injective.subsingleton
  have hsubCoc : Subsingleton (Cocycle1 K (HomCont K (ZMod 2) ℤ)) :=
    ⟨fun f₁ f₂ => by
      cases f₁; cases f₂; congr 1; funext g; exact Subsingleton.elim _ _⟩
  have hsubH1 : Subsingleton (H1Cont K (HomCont K (ZMod 2) ℤ)) :=
    ⟨Quotient.ind₂ fun f₁ f₂ => congrArg Quotient.mk'' (Subsingleton.elim f₁ f₂)⟩
  have hne :
      (⟦extSplit K hA hC⟧ : ExtClasses K ℤ (ZMod 2)) ≠ ⟦extNonSplit K hA hC⟧ := by
    intro h
    obtain ⟨φ, _, _, _⟩ := Quotient.exact h
    have hφ_add : ∀ a b : ℤ × ZMod 2, φ.toFun (a + b) = φ.toFun a + φ.toFun b := φ.map_add'
    let x : ℤ × ZMod 2 := ((0 : ℤ), (1 : ZMod 2))
    have hx : x + x = 0 := by
      change ((0 : ℤ) + 0, (1 : ZMod 2) + 1) = (0, 0)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h11]
    let a : ℤ := φ.toFun 0
    have h0 : a = 0 := by
      have ha : a = a + a := by
        have h1 := hφ_add 0 0
        rw [add_zero] at h1
        exact h1
      omega
    let b : ℤ := φ.toFun x
    have hfx : b = 0 := by
      have hb : b + b = 0 := by
        have h1 := hφ_add x x
        rw [hx] at h1
        change a = b + b at h1
        rw [h0] at h1
        exact h1.symm
      omega
    have hx0 : x = 0 := φ.toEquiv.injective (hfx.trans h0.symm)
    have h10 : (1 : ZMod 2) = 0 := congrArg Prod.snd hx0
    exact absurd h10 (by decide)
  exact hne (e.injective (Subsingleton.elim _ _))

end

end OMA.P130561

theorem OMA.solution : type_of% @OMA.S_mo_130561.main := by
  intro K _
  exact ⟨ℤ, ZMod 2, inferInstance, inferInstance,
    OMA.P130561.trivAction K ℤ, OMA.P130561.trivAction K (ZMod 2),
    OMA.P130561.trivContinuousSMul K ℤ, OMA.P130561.trivContinuousSMul K (ZMod 2),
    @OMA.P130561.not_equiv_aux K _
      (OMA.P130561.trivAction K ℤ) (OMA.P130561.trivAction K (ZMod 2))
      (fun _ _ => rfl) (fun _ _ => rfl)⟩
