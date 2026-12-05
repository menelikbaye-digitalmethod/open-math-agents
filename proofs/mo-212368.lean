import OMAStatements.S_mo_212368

-- Problem: mo-212368
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_212368.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO212368

open IsLocalRing OMA.S_mo_212368

abbrev R := ℤ_[2]
noncomputable abbrev I (n : ℕ) : Ideal R := maximalIdeal R ^ n
abbrev Q (n : ℕ) := R ⧸ I n

noncomputable def singletonEquiv (A : Type) [CommRing A] [IsLocalRing A] (n : ℕ) :
    TypeModule A [n] ≃ₗ[A] A ⧸ (maximalIdeal A ^ n) :=
  LinearEquiv.piUnique A (fun i : Fin 1 => A ⧸ (maximalIdeal A ^ [n].get i))

theorem ideal_eq (n : ℕ) : I n = Ideal.span {(2 : R) ^ n} := by
  rw [I, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  rfl

theorem mem_ideal (n : ℕ) (x : R) : x ∈ I n ↔ (2 : R) ^ n ∣ x := by
  rw [ideal_eq, Ideal.mem_span_singleton]

noncomputable def residueEquiv (n : ℕ) : Q n ≃+* ZMod (2 ^ n) :=
  (Ideal.quotEquivOfEq ((ideal_eq n).trans (PadicInt.ker_toZModPow n).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))

theorem card_quotient (n : ℕ) : Nat.card (Q n) = 2 ^ n := by
  rw [Nat.card_congr (residueEquiv n).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem four_mem (x : R) : 4 * x ∈ I 4 ↔ x ∈ I 2 := by
  rw [mem_ideal, mem_ideal]
  norm_num
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, mul_left_cancel₀ (show (4 : R) ≠ 0 by norm_num) ?_⟩
    calc 4 * x = 16 * a := ha
         _ = 4 * (4 * a) := by ring
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ring⟩

noncomputable def timesFour : R →ₗ[R] Q 4 := (4 : R) • (I 4).mkQ

theorem ker_timesFour : LinearMap.ker timesFour = I 2 := by
  ext x
  change Ideal.Quotient.mk (I 4) (4 * x) = 0 ↔ x ∈ I 2
  exact Ideal.Quotient.eq_zero_iff_mem.trans (four_mem x)

noncomputable def reduce : Q 4 →ₗ[R] Q 2 :=
  (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (by decide : 2 ≤ 4) :
    I 4 ≤ I 2)).toLinearMap

theorem reduce_surjective : Function.Surjective reduce := by
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (I 4) r, rfl⟩

theorem range_eq_ker : LinearMap.range timesFour = LinearMap.ker reduce := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change Ideal.Quotient.mk (I 2) (4 * a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [mem_ideal]
    exact ⟨a, by norm_num⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hr
    change Ideal.Quotient.mk (I 2) r = 0 at hr
    obtain ⟨a, ha⟩ := (mem_ideal 2 r).mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk (I 4) (4 * a) = Ideal.Quotient.mk (I 4) r
    rw [ha]
    norm_num

noncomputable def kernelEquiv : LinearMap.ker reduce ≃ₗ[R] Q 2 :=
  ((LinearEquiv.ofEq _ _ range_eq_ker.symm).trans timesFour.quotKerEquivRange.symm).trans
    (Submodule.quotEquivOfEq _ _ ker_timesFour)

theorem four_annihilates (x : Q 2) : (4 : R) • x = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I 2) (4 * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ideal 2 _).mpr ⟨r, by norm_num⟩)

theorem mem_kernel_of_annihilated (x : Q 4) (hx : (4 : R) • x = 0) :
    x ∈ LinearMap.ker reduce := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I 4) (4 * r) = 0 at hx
  change Ideal.Quotient.mk (I 2) r = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((four_mem r).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))

theorem intersection_obstruction (L : Submodule R (Q 4))
    (hL : HasType R L [2]) (hI : HasType R ((LinearMap.ker reduce).comap L.subtype) [1]) :
    False := by
  obtain ⟨eL⟩ := hL
  let e := eL.trans (singletonEquiv R 2)
  have htop : (LinearMap.ker reduce).comap L.subtype = ⊤ := by
    apply top_unique
    intro x _
    apply mem_kernel_of_annihilated
    have hx : (4 : R) • x = 0 := e.injective (by
      rw [map_smul, map_zero]
      exact four_annihilates _)
    exact congrArg Subtype.val hx
  rw [htop] at hI
  obtain ⟨ei⟩ := hI
  have hc := Nat.card_congr ((((Submodule.topEquiv : (⊤ : Submodule R L) ≃ₗ[R] L).symm.trans
    (ei.trans (singletonEquiv R 1))).symm.trans e).toEquiv)
  rw [card_quotient, card_quotient] at hc
  norm_num at hc

end MO212368

open MO212368 OMA.S_mo_212368 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212368.main) := by
  classical
  intro hall
  let : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_equiv (ZMod 2) (PadicInt.residueField (p := 2)).toEquiv.symm
  let : Finite (Q 4) := Finite.of_equiv (ZMod (2 ^ 4)) (residueEquiv 4).toEquiv.symm
  have p1 : IsPartition [1] := by simp [IsPartition]
  have p2 : IsPartition [2] := by simp [IsPartition]
  obtain ⟨L, hL, hI, _⟩ := hall R (Q 4) (LinearMap.ker reduce) [2] [1] [1] 2
    p2 p1 p1 (by decide)
    ⟨(singletonEquiv R 4).symm⟩
    ⟨kernelEquiv.trans (singletonEquiv R 2).symm⟩
    ⟨(reduce.quotKerEquivOfSurjective reduce_surjective).trans (singletonEquiv R 2).symm⟩
  exact intersection_obstruction L hL hI
