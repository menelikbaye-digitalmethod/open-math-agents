import OMAStatements.S_mo_157055

open OMA.S_mo_157055 IsLocalRing TrivSqZeroExt

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157055.main) := by
  classical
  intro claim
  let A : Type u_1 := PowerSeries (ULift.{u_1} (ZMod 2))
  let k := A ⧸ maximalIdeal A
  let R := TrivSqZeroExt A k
  letI : CommRing R := inferInstanceAs (CommRing (TrivSqZeroExt A k))
  let I : Ideal R := kerIdeal A k
  letI : IsLocalRing R := of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases isUnit_or_isUnit_one_sub_self x.fst with h | h
    · exact Or.inl ((isUnit_iff_isUnit_fst (x := x)).mpr h)
    · exact Or.inr ((isUnit_iff_isUnit_fst (x := 1 - x)).mpr h)
  letI : Module.Finite A R :=
    Module.Finite.equiv (show (A × k) ≃ₗ[A] R from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  letI : IsNoetherianRing R := IsNoetherianRing.of_finite A R
  -- The projection identifies R/I with A, and every prime contains the square-zero ideal I.
  have surj : Function.Surjective (fstHom A A k).toRingHom :=
    fun a => ⟨inl a, rfl⟩
  have dimQuot : ringKrullDim (R ⧸ I) = 1 :=
    (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective surj)).trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one A)
  have nil : I ≤ nilradical R := by
    intro x hx
    rw [mem_nilradical]
    use 2
    rw [pow_two, (mem_kerIdeal_iff_inr A k x).mp hx, inr_mul_inr]
  have dimEq : ringKrullDim (R ⧸ I) = ringKrullDim R := by
    rw [ringKrullDim_quotient, (PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr nil]
    exact Order.krullDim_eq_of_orderIso OrderIso.Set.univ
  have dimR : ringKrullDim R = 1 := dimEq.symm.trans dimQuot
  have gcm (M : ModuleCat R) [Module.Finite R M] : GeneralizedCohenMacaulay R M := by
    intro i hi
    cases i with
    | zero => exact inferInstanceAs (IsNoetherian R ((maximalIdeal R).primaryComponent M))
    | succ n =>
      have lt := hi.trans_le ((Module.supportDim_le_ringKrullDim R M).trans dimR.le)
      have ge : (1 : WithBot ℕ∞) ≤ (↑(n + 1) : WithBot ℕ∞) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (not_lt_of_ge ge lt).elim
  have maxQuot : MaximalGeneralizedCohenMacaulay R (ModuleCat.of R (R ⧸ I)) :=
    ⟨(Module.supportDim_quotient_eq_ringKrullDim I).trans dimEq, gcm _⟩
  have syz : IsSyzygy R 1 (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I) := by
    refine ⟨ModuleCat.of R R, inferInstance, inferInstance, I.mkQ, I.mkQ_surjective, ?_, ?_⟩
    · change LinearMap.ker I.mkQ ≤ maximalIdeal R • (⊤ : Ideal R)
      rw [Submodule.ker_mkQ, Ideal.smul_eq_mul, Ideal.mul_top]
      exact nil.trans (nilradical_le_prime (maximalIdeal R))
    · change Nonempty (I ≃ₗ[R] LinearMap.ker I.mkQ)
      exact ⟨LinearEquiv.ofEq _ _ I.ker_mkQ.symm⟩
  -- The maximal ideal annihilates I, so the syzygy has support dimension at most zero.
  have ann : maximalIdeal R ≤ Module.annihilator R I := by
    intro r hr
    have hr' : r.fst ∈ maximalIdeal A := fun hunit => hr (isUnit_iff_isUnit_fst.mpr hunit)
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    change r * x.val = 0
    rw [(mem_kerIdeal_iff_inr A k x.val).mp x.property]
    apply TrivSqZeroExt.ext
    · change r.fst * 0 = 0
      exact mul_zero _
    · change r.fst • x.val.snd + (0 : Aᵐᵒᵖ) • r.snd = 0
      rw [zero_smul, add_zero]
      change (Ideal.Quotient.mk _ r.fst : k) * _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr', zero_mul]
  have dimI : Module.supportDim R I ≤ 0 := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective ann)).trans
      (ringKrullDim_eq_zero_of_field (ResidueField R)).le
  have full := (claim R 1 (by simpa using dimR) (gcm _) _ maxQuot _ syz).1
  change Module.supportDim R I = ringKrullDim R at full
  rw [full, dimR] at dimI
  exact (not_le_of_gt zero_lt_one) dimI
