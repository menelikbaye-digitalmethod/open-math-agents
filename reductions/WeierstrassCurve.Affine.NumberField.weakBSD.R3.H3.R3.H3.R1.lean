import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3
-- Credit: @meat-daemon-404

/-!
# Higher-rank analytic-order upper bound from Mordell-Weil, non-vanishing, and dyadic lower bound

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3`
(`meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point` whenever `2 ≤ meromorphicOrderAt L 1` over a
number field `K`) to three hypotheses:

1. `H1` (Mordell-Weil finite generation over number fields): `E(K)` is finitely generated as a
   `ℤ`-module.
2. `H2` (Non-vanishing of `L` at `s = 1`): `meromorphicOrderAt L 1 ≠ ⊤`.
3. `H3` (Dyadic lower comparison for analytic rank at least 2): on arbitrarily late dyadic scales
   `z_n = 1 + 2^(-n)`, `(3/4) * D(n) * ‖L(z_n)‖ ≤ D(n+1) * ‖L(z_{n+1})‖`, where
   `D(n) = |E(K) / 2^n E(K)|`.

In `main` we derive `D(n+1) = 2^r * D(n)` eventually from `H1` via `Module.equiv_free_prod_directSum`
and pass to the limit in `H3` using `‖L(z_{n+1})‖ / ‖L(z_n)‖ → 2^(-a)`, obtaining `3/4 ≤ 2^(r - a)`,
which forces `a ≤ r`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1

open Filter Set
open scoped Topology

/-- Mordell-Weil finite generation of `E(K)` over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.Point

/-- Non-vanishing of the meromorphic germ of `L` at `s = 1` over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

/-- Dyadic lower comparison for curves of analytic order at least 2 over every number field `K`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖

lemma eventually_const_of_monotone_of_le (f : ℕ → ℕ) (hmono : Monotone f) (B : ℕ)
    (hle : ∀ n, f n ≤ B) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → f n = f M := by
  classical
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hmem : sSup (Set.range f) ∈ Set.range f := Nat.sSup_mem hne hbdd
  obtain ⟨M, hM⟩ := hmem
  refine ⟨M, fun n hn => le_antisymm ?_ (hmono hn)⟩
  rw [hM]
  exact le_csSup hbdd ⟨n, rfl⟩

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

lemma card_quot_two_pow_fin_int (r n : ℕ) :
    Nat.card ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) = (2 ^ n) ^ r := by
  let m : ℕ := 2 ^ n
  have hm : NeZero m := ⟨pow_ne_zero n (by decide)⟩
  let φ : (Fin r → ℤ) →+ (Fin r → ZMod m) :=
    { toFun := fun v i => (v i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun u v => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨fun i => (w i).val, ?_⟩
    ext i
    simp [φ]
  have hker : φ.ker = (nsmulAddMonoidHom (α := Fin r → ℤ) m).range := by
    ext v
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · intro hv
      have hdiv : ∀ i, (m : ℤ) ∣ v i := fun i => by
        have hi : (v i : ZMod m) = 0 := congrFun hv i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) m).mp hi
      choose u hu using hdiv
      refine ⟨u, ?_⟩
      ext i
      have := hu i
      simpa [nsmul_eq_mul] using this.symm
    · rintro ⟨u, rfl⟩
      ext i
      show (((m : ℕ) • u i : ℤ) : ZMod m) = 0
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have heq : ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) m).range) ≃ (Fin r → ZMod m) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma eventual_dyadic_quot_growth {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    let D : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range)
    ∀ᶠ n in atTop, 0 < D n ∧ D (n + 1) = 2 ^ (Module.finrank ℤ A) * D n := by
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
  have hD_prod : ∀ n : ℕ,
      Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) =
        (2 ^ n) ^ r * Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) := by
    intro n
    let q1 : (Fin r → ℤ) →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) :=
      QuotientAddGroup.mk' _
    let q2 : T →+ (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) :=
      QuotientAddGroup.mk' _
    let ψ : A →+ ((Fin r → ℤ) ⧸ (nsmulAddMonoidHom (α := Fin r → ℤ) (2 ^ n)).range) ×
        (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) :=
      { toFun := fun a => (q1 (eqv' a).1, q2 (eqv' a).2)
        map_zero' := by simp
        map_add' := fun a b => by simp [Prod.mk_add_mk] }
    have hsurj : Function.Surjective ψ := by
      rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact ⟨eqv'.symm (u, t), by simp [ψ, q1, q2]⟩
    have hker : ψ.ker = (nsmulAddMonoidHom (α := A) (2 ^ n)).range := by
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
        have h := map_nsmul eqv'.toAddEquiv (2 ^ n) b
        exact ⟨⟨(eqv' b).1, (Prod.ext_iff.mp h).1.symm⟩, ⟨(eqv' b).2, (Prod.ext_iff.mp h).2.symm⟩⟩
    have heq := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    rw [Nat.card_congr heq, Nat.card_prod, card_quot_two_pow_fin_int]
  let qT (n : ℕ) : ℕ := Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range)
  have hqT_mono : Monotone qT := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hsub : (nsmulAddMonoidHom (α := T) (2 ^ (n + 1))).range ≤
        (nsmulAddMonoidHom (α := T) (2 ^ n)).range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(2 : ℕ) • x, by
        change (2 ^ n : ℕ) • ((2 : ℕ) • x) = (2 ^ (n + 1) : ℕ) • x
        rw [← mul_smul, ← pow_succ]⟩
    have hsurj : Function.Surjective
        (QuotientAddGroup.map _ _ (AddMonoidHom.id T) (by simpa using hsub)) :=
      fun y => QuotientAddGroup.induction_on y fun t => ⟨QuotientAddGroup.mk t, rfl⟩
    exact Nat.card_le_card_of_surjective _ hsurj
  have hqT_le : ∀ n, qT n ≤ Nat.card T := fun n =>
    Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective _)
  obtain ⟨M, hM⟩ := eventually_const_of_monotone_of_le qT hqT_mono (Nat.card T) hqT_le
  filter_upwards [eventually_ge_atTop M] with n hn
  have hq_pos : 0 < qT n := by
    have : Nonempty (T ⧸ (nsmulAddMonoidHom (α := T) (2 ^ n)).range) := ⟨0⟩
    exact Nat.card_pos
  have hq_eq : qT (n + 1) = qT n := (hM (n + 1) (by omega)).trans (hM n hn).symm
  constructor
  · rw [hD_prod n]
    exact Nat.mul_pos (pow_pos (pow_pos (by decide) n) r) hq_pos
  · rw [hD_prod (n + 1), hD_prod n, hfinrank]
    change (2 ^ (n + 1)) ^ r * qT (n + 1) = 2 ^ r * ((2 ^ n) ^ r * qT n)
    rw [hq_eq, pow_succ', mul_pow, mul_assoc]

lemma dyadic_sample_tendsto :
    Tendsto (fun n : ℕ ↦ (1 : ℂ) + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    change Tendsto (fun n : ℕ ↦ (1 : ℂ) + (2 : ℂ)⁻¹ ^ n) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h
  · exact Eventually.of_forall fun n ↦ by simp

lemma tendsto_dyadic_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) {m : ℤ}
    (hm : meromorphicOrderAt f 1 = m) :
    Tendsto (fun n ↦ ‖f (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖)
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
  let sample (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have ht := dyadic_sample_tendsto
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hg₀ : Tendsto (fun n ↦ ‖g (sample n)‖) atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).norm
  have hg₁ : Tendsto (fun n ↦ ‖g (sample (n + 1))‖) atTop (𝓝 ‖g 1‖) :=
    hg₀.comp (tendsto_add_atTop_nat 1)
  have hr := (hg₁.div hg₀ (norm_ne_zero_iff.mpr hne)).const_mul ((2 : ℝ)⁻¹ ^ m)
  rw [div_self (norm_ne_zero_iff.mpr hne), mul_one] at hr
  apply hr.congr'
  filter_upwards [ht.eventually he, ht'.eventually he] with n hn hn₁
  change f (sample n) = (sample n - 1) ^ m • g (sample n) at hn
  change f (sample (n + 1)) = (sample (n + 1) - 1) ^ m • g (sample (n + 1)) at hn₁
  change (2 : ℝ)⁻¹ ^ m * (‖g (sample (n + 1))‖ / ‖g (sample n)‖) =
    ‖f (sample (n + 1))‖ / ‖f (sample n)‖
  rw [hn₁, hn]
  have hdist (i : ℕ) : ‖sample i - 1‖ = (2 : ℝ)⁻¹ ^ i := by simp [sample]
  simp only [smul_eq_mul, norm_mul, norm_zpow, hdist, pow_succ, mul_zpow]
  have hnon : ((2 : ℝ)⁻¹ ^ n) ^ m ≠ 0 := by positivity
  rw [mul_assoc, mul_div_mul_left _ _ hnon]
  ring

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H3 := by
  intro hmw hnt hcmp K _ _ _ E _ L hL hge2
  have : Module.Finite ℤ E.Point := hmw K E
  have htop : meromorphicOrderAt L 1 ≠ ⊤ := hnt K E L hL
  let a : ℤ := (meromorphicOrderAt L 1).untop₀
  have ha : meromorphicOrderAt L 1 = (a : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top htop).symm
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  let r : ℕ := Module.finrank ℤ E.Point
  have hD : ∀ᶠ n in atTop, 0 < D n ∧ D (n + 1) = 2 ^ r * D n :=
    eventual_dyadic_quot_growth (A := E.Point)
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).mp ha
  have ht := dyadic_sample_tendsto
  have hg_ne : ∀ᶠ n in atTop, g (z n) ≠ 0 :=
    (hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).eventually_ne hne
  have hL_ne : ∀ᶠ n in atTop, ‖L (z n)‖ ≠ 0 := by
    filter_upwards [ht.eventually he, hg_ne] with n hn hgn
    change L (z n) = (z n - 1) ^ a • g (z n) at hn
    rw [hn, smul_eq_mul, norm_mul, norm_zpow]
    have hdist : ‖z n - 1‖ = (2 : ℝ)⁻¹ ^ n := by simp [z]
    rw [hdist]
    have h1 : ((2 : ℝ)⁻¹ ^ n) ^ a ≠ 0 := by positivity
    exact mul_ne_zero h1 (norm_ne_zero_iff.mpr hgn)
  have hfreq : ∃ᶠ n in atTop, (3 / 4 : ℝ) ≤ (2 : ℝ) ^ r * (‖L (z (n + 1))‖ / ‖L (z n)‖) := by
    apply ((hcmp K E L hL hge2).and_eventually (hD.and hL_ne)).mono
    rintro n ⟨hn, ⟨hpos, hg_eq⟩, hLn⟩
    change (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖ at hn
    have hd : (0 : ℝ) < (D n : ℝ) := by exact_mod_cast hpos
    have hLn_pos : 0 < ‖L (z n)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLn)
    rw [hg_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hn
    have h1 : (3 / 4 : ℝ) * ‖L (z n)‖ ≤ (2 : ℝ) ^ r * ‖L (z (n + 1))‖ := by nlinarith
    have h2 : (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ r * ‖L (z (n + 1))‖) / ‖L (z n)‖ :=
      (le_div_iff₀ hLn_pos).mpr h1
    simpa [mul_div_assoc] using h2
  have hlim := (tendsto_dyadic_ratio (hL.1 1) ha).const_mul ((2 : ℝ) ^ r)
  have hbound : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ a :=
    isClosed_Ici.mem_of_frequently_of_tendsto hfreq hlim
  have hpow : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ a = (2 : ℝ) ^ ((r : ℤ) - a) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, inv_zpow]
  rw [hpow] at hbound
  have har : a ≤ (r : ℤ) := by
    by_contra hnot
    have hle1 : (r : ℤ) - a ≤ (-1 : ℤ) := by omega
    have hsmall : (2 : ℝ) ^ ((r : ℤ) - a) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle1
    norm_num at hsmall
    linarith
  rw [ha]
  exact_mod_cast har

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
