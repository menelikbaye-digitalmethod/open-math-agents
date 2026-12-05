import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3
-- Credit: @meat-daemon-404

/-!
# Exact 2-descent rank identity reduction of the cofinal comparison step (`R1.H3.R1.H3.R3.H3`)

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3` to two independent components:

1. `H1` (Mordell-Weil + uniform positive bound on `Sha[2^n]`): `E(ℚ)` is finitely generated and
   `s(n) = Nat.card Sha[2^n]` satisfies `1 ≤ s(n) ≤ C₁` for some `C₁ > 0`.
2. `H2` (Taylor order equals algebraic rank): for any coefficient-matched weight-2 cusp form
   `f ∈ S₂(Γ₀(N))`, the first nonvanishing Taylor derivative of `ModularForm.L two_pos f` at `1`
   occurs at order `a = Module.finrank ℤ E.Point`.

In `main` we prove unconditionally via `Module.equiv_free_prod_directSum` that every finitely
generated abelian group `A` satisfies `|A / 2 A| = 2 ^ (finrank ℤ A) * |A[2]|`, whence
`D ^ n = (2 ^ a * T) ^ n` identically for every `n`, and `1 ≤ s(n) ≤ C₁` yields both
`D^n * s(n) ≤ C₁ * (2^a * T)^n` and `(2^a * T)^n ≤ C₁ * (D^n * s(n))`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1

/-- Mordell-Weil finite generation and uniform positive bound on `Nat.card Sha[2^n]`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point ∧
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C₁ : ℕ, 0 < C₁ ∧ ∀ n : ℕ, 0 < s n ∧ s n ≤ C₁

/-- The modular L-function of a matching weight-2 cusp form vanishes to exact order `finrank ℤ E(ℚ)` at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let a := Module.finrank ℤ E.Point
    (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

lemma card_quot_two_eq_card_two_torsion_of_finite {T : Type*} [AddCommGroup T] [Finite T] :
    Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) 2).range) =
      Nat.card {x : T // (2 : ℕ) • x = 0} := by
  let f : T →+ T := nsmulAddMonoidHom (α := T) 2
  have h1 : Nat.card (T ⧸ f.range) * Nat.card f.range = Nat.card T :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range).symm
  have h2 : Nat.card f.range * Nat.card f.ker = Nat.card T := by
    have hq : Nat.card (T ⧸ f.ker) * Nat.card f.ker = Nat.card T :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).symm
    have heq : Nat.card (T ⧸ f.ker) = Nat.card f.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    rwa [heq] at hq
  have hpos : 0 < Nat.card f.range := by
    have : Nonempty f.range := ⟨⟨0, f.range.zero_mem⟩⟩
    exact Nat.card_pos
  have hker_eq : Nat.card f.ker = Nat.card {x : T // (2 : ℕ) • x = 0} := rfl
  rw [← hker_eq]
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans (h2.symm.trans (mul_comm _ _)))

lemma card_quot_two_fin_int (r : ℕ) :
    Nat.card ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range) = 2 ^ r := by
  let φ : (Fin r → ℤ) →+ (Fin r → ZMod 2) :=
    { toFun := fun v i => (v i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun u v => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨fun i => (w i).val, ?_⟩
    ext i
    simp [φ]
  have hker : φ.ker = (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range := by
    ext v
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · intro hv
      have hdiv : ∀ i, (2 : ℤ) ∣ v i := fun i => by
        have hi : (v i : ZMod 2) = 0 := congrFun hv i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp hi
      choose u hu using hdiv
      refine ⟨u, ?_⟩
      ext i
      have := hu i
      simpa [two_smul, two_mul] using this.symm
    · rintro ⟨u, rfl⟩
      ext i
      show (((2 : ℕ) • u i : ℤ) : ZMod 2) = 0
      rw [two_smul, Int.cast_add, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
  have heq : ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range) ≃ (Fin r → ZMod 2) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma finite_int_quot_span {p : ℤ} (hp : p ≠ 0) :
    Finite (ℤ ⧸ (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ)) := by
  let φ : ℤ →+ ZMod p.natAbs := (Int.castRingHom (ZMod p.natAbs)).toAddMonoidHom
  have hne : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp⟩
  have hker : φ.ker = (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, φ,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  have hinj : Function.Injective (QuotientAddGroup.lift _ φ (fun x hx => by
      have : x ∈ φ.ker := hker.symm ▸ hx
      exact this)) := by
    intro a b hab
    refine QuotientAddGroup.induction_on a (fun x => QuotientAddGroup.induction_on b (fun y => ?_)) hab
    intro hxy
    simp only [QuotientAddGroup.lift_mk] at hxy
    rw [QuotientAddGroup.eq]
    have hmem : -x + y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_add, map_neg, hxy, neg_add_cancel]
    exact hker ▸ hmem
  exact Finite.of_injective _ hinj

lemma two_descent_rank_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) =
      2 ^ (Module.finrank ℤ A) * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := by
  classical
  obtain ⟨r, ι, hι, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := DirectSum ι (fun i => ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ)) :=
      fun i => finite_int_quot_span (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
      (DFinsupp.equivFunOnFintype).symm
  let eqv' : A ≃ₗ[ℤ] (Fin r → ℤ) × T :=
    eqv.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).prodCongr (LinearEquiv.refl ℤ T))
  have hfinrank : Module.finrank ℤ A = r := by
    rw [eqv'.finrank_eq]
    have hfin_prod : Module.Finite ℤ ((Fin r → ℤ) × T) := Module.Finite.equiv eqv'
    have hge : r ≤ Module.finrank ℤ ((Fin r → ℤ) × T) := by
      let b : Fin r → (Fin r → ℤ) × T := fun i => (Pi.single i 1, 0)
      have hb : LinearIndependent ℤ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 : (∑ j : Fin r, g j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) i = 0 := by
          have := congrArg Prod.fst hg
          simp only [b, Prod.smul_fst, Prod.fst_sum, Prod.fst_zero] at this
          exact congrFun this i
        simpa [Finset.sum_apply, Pi.single_apply] using h1
      simpa [Fintype.card_fin] using hb.fintype_card_le_finrank
    have hle : Module.finrank ℤ ((Fin r → ℤ) × T) ≤ r := by
      have hcard_le : Module.rank ℤ ((Fin r → ℤ) × T) ≤ (r : Cardinal) := by
        rw [Module.rank_def]
        refine ciSup_le fun ⟨s, hs⟩ => ?_
        have hs' : LinearIndependent ℤ (fun x : s => (x.1).1) := by
          have hs_ind : LinearIndependent ℤ (fun x : s => x.1) := hs
          rw [linearIndependent_iff'] at hs_ind ⊢
          intro t g hg i hi
          let z : (Fin r → ℤ) × T := ∑ j ∈ t, g j • j.1
          have hz1 : z.1 = 0 := by simpa [z, Prod.fst_sum, Prod.smul_fst] using hg
          have hord : 0 < addOrderOf z.2 := (isOfFinAddOrder_of_finite z.2).addOrderOf_pos
          have hz0 : (addOrderOf z.2 : ℤ) • z = 0 := by
            apply Prod.ext
            · simp [hz1]
            · change (addOrderOf z.2 : ℤ) • z.2 = 0
              rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
          have hsum0 : ∑ j ∈ t, ((addOrderOf z.2 : ℤ) * g j) • j.1 = 0 := by
            simpa [z, Finset.smul_sum, mul_smul] using hz0
          have hmul0 := hs_ind t (fun j => (addOrderOf z.2 : ℤ) * g j) hsum0 i hi
          exact (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr hord.ne')
        have hle_rank := hs'.cardinal_lift_le_rank
        have hFr : Module.rank ℤ (Fin r → ℤ) = r := by rw [rank_fun', Fintype.card_fin]
        rw [hFr] at hle_rank
        simpa using hle_rank
      have hnat : Module.finrank ℤ ((Fin r → ℤ) × T) =
          Cardinal.toNat (Module.rank ℤ ((Fin r → ℤ) × T)) := rfl
      rw [hnat]
      exact (Cardinal.toNat_le_toNat hcard_le Cardinal.natCast_lt_aleph0).trans_eq
        (Cardinal.toNat_natCast r)
    exact le_antisymm hle hge
  have hquot_equiv : (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) ≃
      ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range) ×
      (T ⧸ (nsmulAddMonoidHom (α := T) 2).range) := by
    let q1 : (Fin r → ℤ) →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range) :=
      QuotientAddGroup.mk' _
    let q2 : T →+ (T ⧸ (nsmulAddMonoidHom (α := T) 2).range) :=
      QuotientAddGroup.mk' _
    let ψ : A →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range) ×
        (T ⧸ (nsmulAddMonoidHom (α := T) 2).range) :=
      { toFun := fun a => (q1 (eqv' a).1, q2 (eqv' a).2)
        map_zero' := by simp
        map_add' := fun a b => by simp [Prod.mk_add_mk] }
    have hsurj : Function.Surjective ψ := by
      rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact ⟨eqv'.symm (u, t), by simp [ψ, q1, q2]⟩
    have hker : ψ.ker = (nsmulAddMonoidHom (α := A) 2).range := by
      ext a
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, ψ,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, q1, q2,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
        refine ⟨eqv'.symm (u, t), ?_⟩
        apply eqv'.injective
        rw [map_nsmul, eqv'.apply_symm_apply]
        exact Prod.ext hu ht
      · rintro ⟨b, rfl⟩
        have h := map_nsmul eqv'.toAddEquiv 2 b
        exact ⟨⟨(eqv' b).1, (Prod.ext_iff.mp h).1.symm⟩, ⟨(eqv' b).2, (Prod.ext_iff.mp h).2.symm⟩⟩
    exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
  have htors_equiv : (nsmulAddMonoidHom (α := A) 2).ker ≃ {x : T // (2 : ℕ) • x = 0} :=
    { toFun := fun ⟨a, ha⟩ => ⟨(eqv' a).2, by
        have ha' : (2 : ℕ) • a = 0 := ha
        have h := map_nsmul eqv'.toAddEquiv 2 a
        rw [ha', map_zero] at h
        exact (Prod.ext_iff.mp h.symm).2⟩
      invFun := fun ⟨t, ht⟩ => ⟨eqv'.symm (0, t), by
        change (2 : ℕ) • eqv'.symm (0, t) = 0
        apply eqv'.injective
        rw [map_nsmul, eqv'.apply_symm_apply, map_zero]
        exact Prod.ext (by simp) ht⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        apply eqv'.injective
        rw [eqv'.apply_symm_apply]
        have ha' : (2 : ℕ) • a = 0 := ha
        have h := map_nsmul eqv'.toAddEquiv 2 a
        rw [ha', map_zero] at h
        have h0 : (eqv' a).1 = 0 := by
          ext i
          have hi : (2 : ℕ) • (eqv' a).1 i = 0 := congrFun (Prod.ext_iff.mp h.symm).1 i
          simp only [two_smul] at hi
          change (eqv' a).1 i = 0
          omega
        exact Prod.ext h0.symm rfl
      right_inv := fun ⟨t, _⟩ => by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr hquot_equiv, Nat.card_prod, card_quot_two_fin_int,
    card_quot_two_eq_card_two_torsion_of_finite, ← Nat.card_congr htors_equiv, hfinrank]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro h1 h2 E hE N hN f hf
  obtain ⟨hMW, ⟨C₁, hC₁pos, hsbd⟩⟩ := @h1 E hE
  obtain ⟨hlow, hne⟩ := @h2 E hE N hN f hf
  have hdesc := two_descent_rank_eq (A := E.Point)
  refine ⟨Module.finrank ℤ E.Point, hlow, hne, C₁, fun K => ⟨K, le_rfl, ?_, ?_⟩⟩
  · rw [hdesc]
    have hsn : Nat.card {x : E.tateShafarevich // (2 ^ K : ℕ) • x = 0} ≤ C₁ := (hsbd K).2
    rw [mul_comm C₁]; exact Nat.mul_le_mul_left _ hsn
  · rw [hdesc]
    have hsn : 1 ≤ Nat.card {x : E.tateShafarevich // (2 ^ K : ℕ) • x = 0} := (hsbd K).1
    have h1 : (2 ^ Module.finrank ℤ E.Point *
        Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker) ^ K ≤
        (2 ^ Module.finrank ℤ E.Point *
        Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker) ^ K *
        Nat.card {x : E.tateShafarevich // (2 ^ K : ℕ) • x = 0} :=
      Nat.le_mul_of_pos_right _ hsn
    exact h1.trans (Nat.le_mul_of_pos_left _ hC₁pos)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1
