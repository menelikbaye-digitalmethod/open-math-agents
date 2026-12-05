import OMAStatements.S_mo_402794

open OMA.S_mo_402794

namespace MO402794

universe u

private abbrev F := ULift.{u} (ZMod 3)
private abbrev IntAlg := MonoidAlgebra F (Multiplicative ℤ)
private abbrev RatAlg := MonoidAlgebra F (Multiplicative ℚ)

private def intToRat : Multiplicative ℤ →* Multiplicative ℚ :=
  (Int.castAddHom ℚ).toMultiplicative

private noncomputable def inclusion : IntAlg →ₐc[F] RatAlg :=
  MonoidAlgebra.mapDomainBialgHom F intToRat

private theorem inclusion_injective : Function.Injective inclusion :=
  MonoidAlgebra.mapDomain_injective (f := intToRat) (by
    intro a b h
    apply Multiplicative.toAdd.injective
    exact Int.cast_injective (congrArg Multiplicative.toAdd h))

private def minusOneUnit : Fˣ :=
  Units.mkOfMulEqOne (-1) (-1) (by simp)

private noncomputable def signCharacter : IntAlg →ₐ[F] F :=
  MonoidAlgebra.lift F F (Multiplicative ℤ)
    ((Units.coeHom F).comp (zpowersHom Fˣ minusOneUnit))

private theorem sign_in_dual : InHopfDual F IntAlg signCharacter.toLinearMap := by
  let I := RingHom.ker (signCharacter : IntAlg →+* F)
  refine ⟨I, inferInstance, ?_, ?_⟩
  · exact Module.Finite.of_injective (Ideal.kerLiftAlg signCharacter).toLinearMap
      (Ideal.kerLiftAlg_injective signCharacter)
  · intro x hx
    change signCharacter x = 0
    exact RingHom.mem_ker.mp hx

private def intGenerator : Multiplicative ℤ :=
  Multiplicative.ofAdd (1 : ℤ)

private def ratGenerator : Multiplicative ℚ :=
  Multiplicative.ofAdd (1 : ℚ)

private noncomputable def intWitness : IntAlg :=
  MonoidAlgebra.single intGenerator 1 - 1

private noncomputable def ratWitness : RatAlg :=
  MonoidAlgebra.single ratGenerator 1 - 1

private theorem inclusion_witness : inclusion intWitness = ratWitness := by
  simp only [intWitness, ratWitness, map_sub, map_one, inclusion,
    MonoidAlgebra.mapDomainBialgHom_single]
  rfl

private theorem sign_witness : signCharacter intWitness = 1 := by
  simp only [intWitness, map_sub, map_one, signCharacter, MonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply]
  change (↑(minusOneUnit ^ (1 : ℤ)) : F) - 1 = 1
  rw [zpow_one]
  exact congrArg ULift.up (show (-1 : ZMod 3) - 1 = 1 by decide)

private theorem rat_dual_vanishes (g : RatAlg →ₗ[F] F) (hg : InHopfDual F RatAlg g) :
    g ratWitness = 0 := by
  obtain ⟨I, hI, hfinite, hvanish⟩ := hg
  let : Finite (RatAlg ⧸ I) := Module.finite_of_finite F
  let basisToUnits : Multiplicative ℚ →* (RatAlg ⧸ I)ˣ :=
    ((Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of F (Multiplicative ℚ))).toHomUnits
  let m := Nat.card (RatAlg ⧸ I)ˣ
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let root := Multiplicative.ofAdd ((m : ℚ)⁻¹)
  have hroot : root ^ m = ratGenerator := by
    apply Multiplicative.toAdd.injective
    change m • ((m : ℚ)⁻¹) = 1
    rw [nsmul_eq_mul, mul_inv_cancel₀ hm]
  have hunit : basisToUnits ratGenerator = 1 := by
    rw [← hroot, map_pow]
    exact pow_card_eq_one'
  have hquot : Ideal.Quotient.mk I (MonoidAlgebra.single ratGenerator 1)
      = 1 := congrArg Units.val hunit
  apply hvanish
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp only [ratWitness, map_sub, map_one, hquot, sub_self]

end MO402794

open MO402794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402794.main) := by
  intro extend
  obtain ⟨g, hg, hExtends⟩ :=
    extend F RatAlg IntAlg inclusion inclusion_injective signCharacter.toLinearMap sign_in_dual
  have h := hExtends intWitness
  rw [inclusion_witness, rat_dual_vanishes g hg] at h
  change (0 : F) = signCharacter intWitness at h
  rw [sign_witness] at h
  exact zero_ne_one h
