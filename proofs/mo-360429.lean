import OMAStatements.S_mo_360429

namespace OMA.P_mo_360429

open OMA.S_mo_360429 DirectSum

private def A0 (i : ℕ) : Submodule ℤ ℤ :=
  if i = 0 then ⊤ else ⊥

private instance instGradedA0 : GradedAlgebra A0 where
  one_mem := by simp [A0]
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [A0]
  decompose' x := DirectSum.of (fun i => A0 i) 0 ⟨x, by simp [A0]⟩
  left_inv x := by simp
  right_inv y := by
    have hy : y = DirectSum.of (fun i => A0 i) 0 (y 0) := by
      refine DirectSum.ext fun i => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · have hbot : A0 i = ⊥ := if_neg hi
        have h0 : (y i).1 = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ (y i).2)
        apply Subtype.ext
        rw [h0, DirectSum.of_eq_of_ne _ _ _ hi]
        rfl
    have hcoe : DirectSum.coeAddMonoidHom A0 y = (y 0).1 := by
      conv_lhs => rw [hy]
      rw [DirectSum.coeAddMonoidHom_of]
    change DirectSum.of (fun i => A0 i) 0 ⟨DirectSum.coeAddMonoidHom A0 y, _⟩ = y
    rw [hcoe]
    exact hy.symm

private def pdaZero : IntPoincareDualityAlgebra 0 where
  R := ℤ
  A := A0
  top_deg i hi := if_neg (by omega)
  graded_comm := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · subst hi; simp [mul_comm]
    · have hbot : A0 i = ⊥ := if_neg hi
      have ha0 : a = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ ha)
      subst ha0; simp
  connected := by
    refine ⟨fun c₁ c₂ h => ?_, fun a => ⟨a.1, Subtype.ext (by simp)⟩⟩
    have := congrArg Subtype.val h
    simpa using this
  duality i hi := by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    refine ⟨fun a₁ a₂ h => ?_, fun φ => ?_⟩
    · have h1 := congrArg (fun f => (f ⟨1, by simp [A0]⟩).1) h
      simpa [dualityMap] using h1
    · refine ⟨φ ⟨1, by simp [A0]⟩, LinearMap.ext fun b => Subtype.ext ?_⟩
      have hb : b = b.1 • (⟨1, by simp [A0]⟩ : A0 0) := Subtype.ext (by simp)
      have hφ : (φ b).1 = b.1 * (φ ⟨1, by simp [A0]⟩).1 := by
        conv_lhs => rw [hb]
        rw [map_smul]
        rfl
      change (φ ⟨1, by simp [A0]⟩).1 * b.1 = (φ b).1
      rw [hφ, mul_comm]

private def S0 : Submodule ℤ (TrivSqZeroExt ℤ ℤ) where
  carrier := {x | TrivSqZeroExt.snd x = 0}
  add_mem' ha hb := by
    change TrivSqZeroExt.snd (_ + _) = 0
    rw [TrivSqZeroExt.snd_add, ha, hb, add_zero]
  zero_mem' := TrivSqZeroExt.snd_zero
  smul_mem' c x hx := by
    change TrivSqZeroExt.snd (c • x) = 0
    rw [TrivSqZeroExt.snd_smul, hx, smul_zero]

private def Sd : Submodule ℤ (TrivSqZeroExt ℤ ℤ) where
  carrier := {x | TrivSqZeroExt.fst x = 0}
  add_mem' ha hb := by
    change TrivSqZeroExt.fst (_ + _) = 0
    rw [TrivSqZeroExt.fst_add, ha, hb, add_zero]
  zero_mem' := TrivSqZeroExt.fst_zero
  smul_mem' c x hx := by
    change TrivSqZeroExt.fst (c • x) = 0
    rw [TrivSqZeroExt.fst_smul, hx, smul_zero]

private def Ad (d i : ℕ) : Submodule ℤ (TrivSqZeroExt ℤ ℤ) :=
  if i = 0 then S0 else if i = d then Sd else ⊥

private def trivSqZeroExtEquivProd : TrivSqZeroExt ℤ ℤ ≃ₗ[ℤ] ℤ × ℤ where
  toFun x := (TrivSqZeroExt.fst x, TrivSqZeroExt.snd x)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma finite_trivSqZeroExt : Module.Finite ℤ (TrivSqZeroExt ℤ ℤ) :=
  Module.Finite.equiv trivSqZeroExtEquivProd.symm

private lemma inl_mem_Ad0 (d : ℕ) (c : ℤ) : TrivSqZeroExt.inl c ∈ Ad d 0 := by
  have h : Ad d 0 = S0 := if_pos rfl
  rw [h]
  exact TrivSqZeroExt.snd_inl _ _

private lemma inr_mem_Add {d : ℕ} (hd : d ≠ 0) (c : ℤ) : TrivSqZeroExt.inr c ∈ Ad d d := by
  have h : Ad d d = Sd := by simp [Ad, hd]
  rw [h]
  exact TrivSqZeroExt.fst_inr _ _

private lemma snd_eq_zero_of_mem_Ad0 {d : ℕ} {x : TrivSqZeroExt ℤ ℤ} (hx : x ∈ Ad d 0) :
    TrivSqZeroExt.snd x = 0 := by
  have h : Ad d 0 = S0 := if_pos rfl
  rw [h] at hx
  exact hx

private lemma fst_eq_zero_of_mem_Add {d : ℕ} (hd : d ≠ 0) {x : TrivSqZeroExt ℤ ℤ}
    (hx : x ∈ Ad d d) : TrivSqZeroExt.fst x = 0 := by
  have h : Ad d d = Sd := by simp [Ad, hd]
  rw [h] at hx
  exact hx

private lemma eq_zero_of_mem_Ad_other {d i : ℕ} (hi0 : i ≠ 0) (hid : i ≠ d)
    {x : TrivSqZeroExt ℤ ℤ} (hx : x ∈ Ad d i) : x = 0 := by
  have h : Ad d i = ⊥ := by simp [Ad, hi0, hid]
  exact (Submodule.mem_bot ℤ).mp (h ▸ hx)

private instance instGradedAd (d : ℕ) [NeZero d] : GradedAlgebra (Ad d) where
  one_mem := by
    have h : Ad d 0 = S0 := if_pos rfl
    rw [h]
    exact TrivSqZeroExt.snd_one
  mul_mem := by
    have hd : d ≠ 0 := NeZero.ne d
    intro i j a b ha hb
    by_cases hi0 : i = 0
    · rcases hi0 with rfl
      have has : TrivSqZeroExt.snd a = 0 := snd_eq_zero_of_mem_Ad0 ha
      by_cases hj0 : j = 0
      · rcases hj0 with rfl
        have hbs : TrivSqZeroExt.snd b = 0 := snd_eq_zero_of_mem_Ad0 hb
        have h : Ad d (0 + 0) = S0 := if_pos rfl
        rw [h]
        change TrivSqZeroExt.snd (a * b) = 0
        simp [has, hbs]
      · by_cases hjd : j = d
        · rcases hjd.symm with rfl
          have hbf : TrivSqZeroExt.fst b = 0 := fst_eq_zero_of_mem_Add hd hb
          have h : Ad d (0 + d) = Sd := by simp [Ad, hd]
          rw [h]
          change TrivSqZeroExt.fst (a * b) = 0
          simp [hbf]
        · have hb0 : b = 0 := eq_zero_of_mem_Ad_other hj0 hjd hb
          subst hb0; simp
    · by_cases hid : i = d
      · rcases hid.symm with rfl
        have haf : TrivSqZeroExt.fst a = 0 := fst_eq_zero_of_mem_Add hd ha
        by_cases hj0 : j = 0
        · rcases hj0 with rfl
          have h : Ad d (d + 0) = Sd := by simp [Ad, hd]
          rw [h]
          change TrivSqZeroExt.fst (a * b) = 0
          simp [haf]
        · by_cases hjd : j = d
          · rcases hjd.symm with rfl
            have hbf : TrivSqZeroExt.fst b = 0 := fst_eq_zero_of_mem_Add hd hb
            have hab : a * b = 0 := by ext <;> simp [haf, hbf]
            rw [hab]
            exact (Ad d (d + d)).zero_mem
          · have hb0 : b = 0 := eq_zero_of_mem_Ad_other hj0 hjd hb
            subst hb0; simp
      · have ha0 : a = 0 := eq_zero_of_mem_Ad_other hi0 hid ha
        subst ha0; simp
  decompose' x :=
    DirectSum.of (fun i => Ad d i) 0 ⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst x), inl_mem_Ad0 d _⟩ +
    DirectSum.of (fun i => Ad d i) d
      ⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd x), inr_mem_Add (NeZero.ne d) _⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    ext <;> simp
  right_inv y := by
    have hd : d ≠ 0 := NeZero.ne d
    have hy : y = DirectSum.of (fun i => Ad d i) 0 (y 0) +
        DirectSum.of (fun i => Ad d i) d (y d) := by
      refine DirectSum.ext fun i => ?_
      rw [DirectSum.add_apply]
      by_cases hi0 : i = 0
      · rcases hi0 with rfl
        rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd), add_zero]
      · by_cases hid : i = d
        · rcases hid.symm with rfl
          rw [DirectSum.of_eq_of_ne _ _ _ hd, DirectSum.of_eq_same, zero_add]
        · have h0 : (y i).1 = 0 := eq_zero_of_mem_Ad_other hi0 hid (y i).2
          rw [DirectSum.of_eq_of_ne _ _ _ hi0,
            DirectSum.of_eq_of_ne _ _ _ hid, add_zero]
          exact Subtype.ext h0
    have h0_snd : TrivSqZeroExt.snd (y 0).1 = 0 := snd_eq_zero_of_mem_Ad0 (y 0).2
    have hd_fst : TrivSqZeroExt.fst (y d).1 = 0 := fst_eq_zero_of_mem_Add hd (y d).2
    have hcoe : DirectSum.coeAddMonoidHom (Ad d) y = (y 0).1 + (y d).1 := by
      conv_lhs => rw [hy]
      simp
    change DirectSum.of (fun i => Ad d i) 0
        ⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst (DirectSum.coeAddMonoidHom (Ad d) y)), _⟩ +
      DirectSum.of (fun i => Ad d i) d
        ⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd (DirectSum.coeAddMonoidHom (Ad d) y)), _⟩ = y
    rw [hcoe]
    have hL : (⟨TrivSqZeroExt.inl (TrivSqZeroExt.fst ((y 0).1 + (y d).1)), inl_mem_Ad0 d _⟩ :
        Ad d 0) = y 0 := by
      apply Subtype.ext; ext <;> simp [hd_fst, h0_snd]
    have hR : (⟨TrivSqZeroExt.inr (TrivSqZeroExt.snd ((y 0).1 + (y d).1)), inr_mem_Add hd _⟩ :
        Ad d d) = y d := by
      apply Subtype.ext; ext <;> simp [hd_fst, h0_snd]
    rw [hL, hR]
    exact hy.symm

private def pdaPos (d : ℕ) [NeZero d] : IntPoincareDualityAlgebra d where
  R := TrivSqZeroExt ℤ ℤ
  A := Ad d
  finite := finite_trivSqZeroExt
  top_deg i hi := by simp [Ad, show i ≠ 0 by omega, show i ≠ d by omega]
  graded_comm := by
    have hd : d ≠ 0 := NeZero.ne d
    intro i j a b ha hb
    by_cases hi0 : i = 0
    · rcases hi0 with rfl; simp [mul_comm]
    · by_cases hj0 : j = 0
      · rcases hj0 with rfl; simp [mul_comm]
      · have hab : a * b = 0 := by
          by_cases hid : i = d
          · rcases hid.symm with rfl
            have haf : TrivSqZeroExt.fst a = 0 := fst_eq_zero_of_mem_Add hd ha
            by_cases hjd : j = d
            · rcases hjd.symm with rfl
              have hbf : TrivSqZeroExt.fst b = 0 := fst_eq_zero_of_mem_Add hd hb
              ext <;> simp [haf, hbf]
            · have hb0 : b = 0 := eq_zero_of_mem_Ad_other hj0 hjd hb
              subst hb0; simp
          · have ha0 : a = 0 := eq_zero_of_mem_Ad_other hi0 hid ha
            subst ha0; simp
        rw [mul_comm b a, hab, smul_zero]
  connected := by
    refine ⟨fun c₁ c₂ h => ?_, fun a => ?_⟩
    · have h1 := congrArg (fun x : Ad d 0 => TrivSqZeroExt.fst x.1) h
      simpa using h1
    · refine ⟨TrivSqZeroExt.fst a.1, Subtype.ext ?_⟩
      have hsnd : TrivSqZeroExt.snd a.1 = 0 := snd_eq_zero_of_mem_Ad0 a.2
      ext <;> simp [hsnd]
  duality i hi := by
    have hd : d ≠ 0 := NeZero.ne d
    by_cases hi0 : i = 0
    · rcases hi0 with rfl
      let e1 : Ad d d := ⟨TrivSqZeroExt.inr 1, inr_mem_Add hd 1⟩
      refine ⟨fun a₁ a₂ h => ?_, fun φ => ?_⟩
      · have h1 := congrArg (fun f => TrivSqZeroExt.snd (f e1).1) h
        have ha₁ : TrivSqZeroExt.snd a₁.1 = 0 := snd_eq_zero_of_mem_Ad0 a₁.2
        have ha₂ : TrivSqZeroExt.snd a₂.1 = 0 := snd_eq_zero_of_mem_Ad0 a₂.2
        simp only [dualityMap, LinearMap.coe_mk, AddHom.coe_mk, e1, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, ha₁, ha₂, smul_zero, add_zero,
          smul_eq_mul, mul_one] at h1
        apply Subtype.ext
        ext
        · exact h1
        · rw [ha₁, ha₂]
      · let c : ℤ := TrivSqZeroExt.snd (φ e1).1
        refine ⟨⟨TrivSqZeroExt.inl c, inl_mem_Ad0 d c⟩, LinearMap.ext fun b => Subtype.ext ?_⟩
        have hb_fst : TrivSqZeroExt.fst b.1 = 0 := fst_eq_zero_of_mem_Add hd b.2
        have hb_eq : b = (TrivSqZeroExt.snd b.1) • e1 := by
          apply Subtype.ext; ext <;> simp [e1, hb_fst]
        have hφ_fst : TrivSqZeroExt.fst (φ e1).1 = 0 := fst_eq_zero_of_mem_Add hd (φ e1).2
        have hφb : (φ b).1 = (TrivSqZeroExt.snd b.1) • (φ e1).1 := by
          conv_lhs => rw [hb_eq]
          rw [map_smul]
          rfl
        change TrivSqZeroExt.inl c * b.1 = (φ b).1
        rw [hφb]
        ext
        · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul,
            hb_fst, hφ_fst, mul_zero, smul_zero]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_smul, smul_zero, add_zero, smul_eq_mul, c]
          ring
    · by_cases hid : i = d
      · rcases hid.symm with rfl
        let u1 : Ad d (d - d) := ⟨1, by
          have h : Ad d (d - d) = S0 := by simp [Ad]
          rw [h]; exact TrivSqZeroExt.snd_one⟩
        refine ⟨fun a₁ a₂ h => ?_, fun φ => ?_⟩
        · have h1 := congrArg (fun f => (f u1).1) h
          simpa [dualityMap, u1] using h1
        · refine ⟨φ u1, LinearMap.ext fun b => Subtype.ext ?_⟩
          have hb_snd : TrivSqZeroExt.snd b.1 = 0 := by
            have h : Ad d (d - d) = S0 := by simp [Ad]
            exact show b.1 ∈ S0 from h ▸ b.2
          have hb_eq : b = (TrivSqZeroExt.fst b.1) • u1 := by
            apply Subtype.ext; ext <;> simp [u1, hb_snd]
          have hφ_fst : TrivSqZeroExt.fst (φ u1).1 = 0 := fst_eq_zero_of_mem_Add hd (φ u1).2
          have hφb : (φ b).1 = (TrivSqZeroExt.fst b.1) • (φ u1).1 := by
            conv_lhs => rw [hb_eq]
            rw [map_smul]
            rfl
          change (φ u1).1 * b.1 = (φ b).1
          rw [hφb]
          ext
          · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, hφ_fst, zero_mul, smul_zero]
          · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, hb_snd, hφ_fst,
              op_smul_eq_smul, smul_eq_mul]
            ring
      · have hsub_i : ∀ x : Ad d i, x = 0 :=
          fun x => Subtype.ext (eq_zero_of_mem_Ad_other hi0 hid x.2)
        have hsub_di : ∀ x : Ad d (d - i), x = 0 :=
          fun x => Subtype.ext (eq_zero_of_mem_Ad_other (by omega) (by omega) x.2)
        refine ⟨fun a₁ a₂ _ => by rw [hsub_i a₁, hsub_i a₂], fun φ => ⟨0, LinearMap.ext fun b => ?_⟩⟩
        rw [hsub_di b, map_zero, map_zero]

private lemma isTorsionFree_linearMap {N M : Type*} [AddCommGroup N] [AddCommGroup M]
    [Module.IsTorsionFree ℤ M] : Module.IsTorsionFree ℤ (N →ₗ[ℤ] M) := by
  refine ⟨fun r hr f g hfg => LinearMap.ext fun x => ?_⟩
  exact hr.isSMulRegular (congrArg (fun h : N →ₗ[ℤ] M => h x) hfg)

private lemma isTorsionFree_directSum {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module.IsTorsionFree ℤ (M i)] :
    Module.IsTorsionFree ℤ (⨁ i, M i) := by
  refine ⟨fun r hr x y hxy => DirectSum.ext fun i => ?_⟩
  have hi : r • x i = r • y i := by
    have := congrArg (fun z : ⨁ i, M i => z i) hxy
    simpa only [DirectSum.smul_apply] using this
  exact hr.isSMulRegular hi

private lemma top_isTorsionFree_and_equiv_int {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (eEnd : ℤ ≃ₗ[ℤ] Module.End ℤ M) :
    Module.IsTorsionFree ℤ M ∧ Module.Free ℤ M ∧ Nonempty (M ≃ₗ[ℤ] ℤ) := by
  have hEnd_tf : Module.IsTorsionFree ℤ (Module.End ℤ M) :=
    eEnd.symm.injective.moduleIsTorsionFree eEnd.symm (fun r f => map_smul eEnd.symm r f)
  let T : Submodule ℤ M := Submodule.torsion ℤ M
  have hqt : Module.IsTorsionFree ℤ (M ⧸ T) := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    rw [Submodule.Quotient.eq]
    have hsub : r • (x - y) ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change T.mkQ (r • (x - y)) = 0
      rw [map_smul, map_sub, smul_sub, sub_eq_zero]
      exact hxy
    rcases hsub with ⟨⟨s, hs⟩, hsr⟩
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    refine ⟨⟨s * r, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hs0 hr0)⟩, ?_⟩
    rw [Submonoid.smul_def, mul_smul]
    exact hsr
  have hfin_q : Module.Finite ℤ (M ⧸ T) := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have hfree_q : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let e : Module.End ℤ M := LinearMap.id - s.comp T.mkQ
  have he_mem : ∀ x : M, e x ∈ T := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    change T.mkQ (x - s (T.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  have he_fix : ∀ x ∈ T, e x = x := by
    intro x hx
    change x - s (T.mkQ x) = x
    have hq : T.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hx
    rw [hq, map_zero, sub_zero]
  have hT_fg : T.FG := IsNoetherian.noetherian T
  obtain ⟨S, hS⟩ := hT_fg
  have hS_ann : ∀ x : M, x ∈ S → ∃ a : ℤ, a ≠ 0 ∧ a • x = 0 := by
    intro x hx
    have hxT : x ∈ T := hS ▸ Submodule.subset_span hx
    rcases hxT with ⟨⟨a, ha⟩, hax⟩
    exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, hax⟩
  classical
  let a : M → ℤ := fun x => if hx : x ∈ S then Classical.choose (hS_ann x hx) else 1
  have ha_ne : ∀ x ∈ S, a x ≠ 0 := fun x hx => by
    simp only [a, dif_pos hx]
    exact (Classical.choose_spec (hS_ann x hx)).1
  have ha_smul : ∀ x ∈ S, a x • x = 0 := fun x hx => by
    simp only [a, dif_pos hx]
    exact (Classical.choose_spec (hS_ann x hx)).2
  let n : ℤ := ∏ x ∈ S, a x
  have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.mpr ha_ne
  have hn_T : ∀ y ∈ T, n • y = 0 := by
    intro y hy
    rw [← hS] at hy
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [smul_add, hu, hv, add_zero])
      (fun c u _ hu => by rw [smul_comm, hu, smul_zero]) hy
    intro x hx
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem a hx
    rw [show n = a x * k from hk, mul_comm, mul_smul, ha_smul x hx, smul_zero]
  have hne : n • e = 0 := LinearMap.ext fun x => hn_T (e x) (he_mem x)
  have he0 : e = 0 := by
    have hreg : IsRegular n := isRegular_iff_ne_zero.mpr hn0
    exact hreg.isSMulRegular (by simpa using hne)
  have hT_bot : T = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot, ← he_fix x hx, he0, LinearMap.zero_apply]
  have hM_tf : Module.IsTorsionFree ℤ M := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hmem : x - y ∈ T :=
      ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr.ne_zero⟩, by
        change r • (x - y) = 0
        rw [smul_sub, sub_eq_zero]
        exact hxy⟩
    rw [hT_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hM_free : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  have hrank_end : Module.finrank ℤ (Module.End ℤ M) = 1 := by
    rw [← eEnd.finrank_eq, Module.finrank_self]
  have hrank_sq : Module.finrank ℤ (Module.End ℤ M) = Module.finrank ℤ M * Module.finrank ℤ M :=
    Module.finrank_linearMap ℤ ℤ M M
  have hrank : Module.finrank ℤ M = 1 := by
    have hsq : Module.finrank ℤ M * Module.finrank ℤ M = 1 := hrank_sq.symm.trans hrank_end
    nlinarith
  have hequiv : M ≃ₗ[ℤ] ℤ :=
    (Module.finBasisOfFinrankEq ℤ M hrank).equivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  exact ⟨hM_tf, hM_free, ⟨hequiv⟩⟩

private lemma main_aux :
    (∀ d : ℕ, Nonempty (IntPoincareDualityAlgebra d)) ∧
    (∀ (d : ℕ) (P : IntPoincareDualityAlgebra d),
      Module.IsTorsionFree ℤ P.R ∧
      Module.Free ℤ P.R ∧
      (∀ i : ℕ, Module.IsTorsionFree ℤ (P.A i) ∧ Module.Free ℤ (P.A i)) ∧
      Nonempty (P.A d ≃ₗ[ℤ] ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro d
    cases d with
    | zero => exact ⟨pdaZero⟩
    | succ k => exact ⟨pdaPos (k + 1)⟩
  · intro d P
    have hfin_piece : ∀ i : ℕ, Module.Finite ℤ (P.A i) := fun i =>
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (P.A i))
    have _ : Module.Finite ℤ (P.A d) := hfin_piece d
    let unitMap : ℤ →ₗ[ℤ] P.A 0 :=
      { toFun := fun c => ⟨c • (1 : P.R), (P.A 0).smul_mem c SetLike.GradedOne.one_mem⟩
        map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ (1 : P.R))
        map_smul' := fun c₁ c₂ => Subtype.ext (by simp [mul_smul]) }
    let eZero : ℤ ≃ₗ[ℤ] P.A 0 := LinearEquiv.ofBijective unitMap P.connected
    let eEnd : ℤ ≃ₗ[ℤ] Module.End ℤ (P.A d) :=
      eZero.trans (LinearEquiv.ofBijective (dualityMap P.A d 0 (Nat.zero_le d))
        (P.duality 0 (Nat.zero_le d)))
    obtain ⟨hTop_tf, _, hTop_equiv⟩ := top_isTorsionFree_and_equiv_int eEnd
    have hpieces : ∀ i : ℕ, Module.IsTorsionFree ℤ (P.A i) ∧ Module.Free ℤ (P.A i) := by
      intro i
      have _ : Module.Finite ℤ (P.A i) := hfin_piece i
      have htf : Module.IsTorsionFree ℤ (P.A i) := by
        by_cases hi : i ≤ d
        · have _ : Module.IsTorsionFree ℤ (P.A (d - i) →ₗ[ℤ] P.A d) := isTorsionFree_linearMap
          let e := LinearEquiv.ofBijective (dualityMap P.A d i hi) (P.duality i hi)
          exact e.injective.moduleIsTorsionFree e (fun r x => map_smul e r x)
        · have hbot : P.A i = ⊥ := P.top_deg i (by omega)
          refine ⟨fun _ _ x y _ => Subtype.ext ?_⟩
          have hx : x.1 = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ x.2)
          have hy : y.1 = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ y.2)
          rw [hx, hy]
      exact ⟨htf, Module.free_of_finite_type_torsion_free'⟩
    have _ : ∀ i : ℕ, Module.IsTorsionFree ℤ (P.A i) := fun i => (hpieces i).1
    have _ : Module.IsTorsionFree ℤ (⨁ i, P.A i) := isTorsionFree_directSum
    let eDecomp : P.R ≃ₗ[ℤ] ⨁ i, P.A i := DirectSum.decomposeLinearEquiv P.A
    have hR_tf : Module.IsTorsionFree ℤ P.R :=
      eDecomp.injective.moduleIsTorsionFree eDecomp (fun r x => map_smul eDecomp r x)
    have hR_free : Module.Free ℤ P.R := Module.free_of_finite_type_torsion_free'
    exact ⟨hR_tf, hR_free, hpieces, hTop_equiv⟩

end OMA.P_mo_360429

theorem OMA.solution : type_of% @OMA.S_mo_360429.main :=
  OMA.P_mo_360429.main_aux
