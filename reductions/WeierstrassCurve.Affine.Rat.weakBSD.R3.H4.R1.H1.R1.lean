import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1
-- Credit: @meat-daemon-404

/-!
# Binary torsion-annihilating characters from Mordell-Weil finite generation and rank lower bound

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1` (existence of `r` rational points
separated by `r` torsion-annihilating `ZMod 2` characters for elliptic curves over `ℚ` with
analytic rank `r ≥ 2`) to two canonical hypotheses:

1. `H1` (Mordell-Weil finite generation): `E(ℚ)` is finitely generated as a `ℤ`-module.
2. `H2` (Higher-rank BSD lower bound): `r ≤ Module.finrank ℤ E.Point`.

In `main` we decompose `E(ℚ) ≃ₗ[ℤ] (Fin d → ℤ) × T` via the structure theorem for finitely
generated modules over the PID `ℤ` (`Module.equiv_free_prod_directSum`), verify `d = finrank ℤ E(ℚ)`,
and construct the `r` points `v j` and coordinate mod-2 characters `χ i` directly from the first `r`
free coordinates. Because `ℤ` is torsion-free, every coordinate projection vanishes on torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1

/-- Mordell-Weil finite generation of `E(ℚ)` for curves with analytic rank `r ≥ 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    Module.Finite ℤ E.Point

/-- Higher-rank BSD lower bound: algebraic rank is at least analytic order `r ≥ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    r ≤ Module.finrank ℤ E.Point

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

lemma characters_of_finite_and_rank_le {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {r : ℕ} (hrank : r ≤ Module.finrank ℤ A) :
    ∃ v : Fin r → A, ∀ i : Fin r, ∃ χ : A →+ ZMod 2,
      (∀ (P : A) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0 := by
  classical
  obtain ⟨d, ι, hι, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := DirectSum ι (fun i => ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ)) :=
      fun i => finite_int_quot_span (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
      (DFinsupp.equivFunOnFintype).symm
  let eqv' : A ≃ₗ[ℤ] (Fin d → ℤ) × T :=
    eqv.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).prodCongr (LinearEquiv.refl ℤ T))
  have hfinrank : Module.finrank ℤ A = d := by
    rw [eqv'.finrank_eq]
    have hge : d ≤ Module.finrank ℤ ((Fin d → ℤ) × T) := by
      let b : Fin d → (Fin d → ℤ) × T := fun i => (Pi.single i 1, 0)
      have hb : LinearIndependent ℤ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 : (∑ j : Fin d, g j • (Pi.single j (1 : ℤ) : Fin d → ℤ)) i = 0 := by
          have := congrArg Prod.fst hg
          simp only [b, Prod.smul_fst, Prod.fst_sum, Prod.fst_zero] at this
          exact congrFun this i
        simpa [Finset.sum_apply, Pi.single_apply] using h1
      simpa [Fintype.card_fin] using hb.fintype_card_le_finrank
    have hle : Module.finrank ℤ ((Fin d → ℤ) × T) ≤ d := by
      have hcard_le : Module.rank ℤ ((Fin d → ℤ) × T) ≤ (d : Cardinal) := by
        rw [Module.rank_def]
        refine ciSup_le fun ⟨s, hs⟩ => ?_
        have hs' : LinearIndependent ℤ (fun x : s => (x.1).1) := by
          have hs_ind : LinearIndependent ℤ (fun x : s => x.1) := hs
          rw [linearIndependent_iff'] at hs_ind ⊢
          intro t g hg i hi
          let z : (Fin d → ℤ) × T := ∑ j ∈ t, g j • j.1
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
        have hFd : Module.rank ℤ (Fin d → ℤ) = d := by rw [rank_fun', Fintype.card_fin]
        rw [hFd] at hle_rank
        simpa using hle_rank
      have hnat : Module.finrank ℤ ((Fin d → ℤ) × T) =
          Cardinal.toNat (Module.rank ℤ ((Fin d → ℤ) × T)) := rfl
      rw [hnat]
      exact (Cardinal.toNat_le_toNat hcard_le Cardinal.natCast_lt_aleph0).trans_eq
        (Cardinal.toNat_natCast d)
    exact le_antisymm hle hge
  have hrd : r ≤ d := hfinrank ▸ hrank
  let embed : Fin r → Fin d := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hrd⟩
  let v : Fin r → A := fun j => eqv'.symm (Pi.single (embed j) (1 : ℤ), 0)
  refine ⟨v, fun i => ?_⟩
  let g : A →+ ℤ :=
    { toFun := fun P => (eqv' P).1 (embed i)
      map_zero' := by simp
      map_add' := fun P Q => by simp }
  refine ⟨(Int.castAddHom (ZMod 2)).comp g, ?_, ?_⟩
  · intro P k hk hP
    have he : g (k • P) = 0 := by rw [hP, map_zero]
    rw [map_zsmul, zsmul_eq_mul] at he
    have hz : g P = 0 := (mul_eq_zero.mp he).resolve_left hk
    simp [hz]
  · intro j
    change ((g (v j) : ℤ) : ZMod 2) = if j = i then 1 else 0
    have hgv : g (v j) = (Pi.single (embed j) (1 : ℤ) : Fin d → ℤ) (embed i) := by
      simp [g, v]
    rw [hgv]
    by_cases hji : j = i
    · subst j
      simp
    · have hne : embed i ≠ embed j := by
        intro heq
        apply hji
        exact Fin.ext (congrArg Fin.val heq).symm
      simp [hji, Pi.single_eq_of_ne hne]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H1 := by
  intro hmw hlb E _ L r hL hr hord
  have : Module.Finite ℤ E.Point := hmw E L r hL hr hord
  exact characters_of_finite_and_rank_le (hlb E L r hL hr hord)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1
