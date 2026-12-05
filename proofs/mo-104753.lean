import OMAStatements.S_mo_104753

namespace MO104753

open OMA.S_mo_104753

private lemma evalₐ_factor {A : Type*} [CommRing A] (I : Ideal A) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn : I ^ n ≤ I ^ m)
      (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with | _ a =>
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn : I ^ n ≤ I ^ m)
      (AdicCompletion.evalₐ I n (AdicCompletion.mkₐ I a)) =
    AdicCompletion.evalₐ I m (AdicCompletion.mkₐ I a)
  rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.evalₐ_mkₐ, Ideal.Quotient.factor_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hmn a

private lemma prime_p_torsion_free_of_adic {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (htf : ∀ a : A, (p : A) * a = 0 → a = 0)
    (x : AdicCompletion (Ideal.span {(p : A)}) A)
    (hx : (p : AdicCompletion (Ideal.span {(p : A)}) A) * x = 0) : x = 0 := by
  let I : Ideal A := Ideal.span {(p : A)}
  apply AdicCompletion.ext_evalₐ
  intro n
  have hmul : AdicCompletion.evalₐ I (n + 1) ((p : AdicCompletion I A) * x) = 0 := by
    rw [hx, map_zero]
  rw [map_mul, map_natCast] at hmul
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
  rw [← hr, ← map_natCast (Ideal.Quotient.mk (I ^ (n + 1))), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmul
  obtain ⟨q, hq⟩ := hmul
  have hpeq : (p : A) * r = (p : A) * ((p : A) ^ n * q) := by
    calc (p : A) * r = (p : A) ^ (n + 1) * q := hq
      _ = (p : A) * ((p : A) ^ n * q) := by rw [pow_succ']; ring
  have hsub : (p : A) * (r - (p : A) ^ n * q) = 0 := by
    rw [mul_sub, hpeq, sub_self]
  have hr_eq : r = (p : A) ^ n * q := sub_eq_zero.mp (htf _ hsub)
  have hr_mem : r ∈ I ^ n := by
    rw [hr_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have hzero_n : Ideal.Quotient.mk (I ^ n) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem
  have hfac := Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ n) : I ^ (n + 1) ≤ I ^ n) r
  rw [← evalₐ_factor I (Nat.le_succ n) x, ← hr, hfac, hzero_n, map_zero]

private lemma poly_p_tf {p : ℕ} [Fact p.Prime] (r : Polynomial ℤ_[p])
    (hr : (p : Polynomial ℤ_[p]) * r = 0) : r = 0 := by
  have hp0 : (p : Polynomial ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  exact (mul_eq_zero.mp hr).resolve_left hp0

private lemma rhat_p_tf {p : ℕ} [Fact p.Prime] (x : Rhat p)
    (hx : (p : Rhat p) * x = 0) : x = 0 :=
  prime_p_torsion_free_of_adic poly_p_tf x hx

private lemma rinf_p_tf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) (x : Rinf Φ)
    (hx : (p : Rinf Φ) * x = 0) : x = 0 := by
  induction x using DirectLimit.induction with | _ i r =>
  change (p : Rinf Φ) * DirectLimit.Ring.of _ (transMap Φ) i r = 0 at hx
  rw [← map_natCast (DirectLimit.Ring.of _ (transMap Φ) i), ← map_mul] at hx
  change (⟦⟨i, (p : Rhat p) * r⟩⟧ : Rinf Φ) = 0 at hx
  rw [DirectLimit.exists_eq_zero] at hx
  obtain ⟨j, hij, hj⟩ := hx
  rw [map_mul, map_natCast] at hj
  have hr0 := rhat_p_tf _ hj
  change DirectLimit.Ring.of _ (transMap Φ) i r = 0
  rw [← DirectLimit.Ring.of_f (G := fun _ : ℕ => Rhat p) hij r, hr0, map_zero]

private lemma rhatInf_p_tf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) (x : RhatInf Φ)
    (hx : (p : RhatInf Φ) * x = 0) : x = 0 :=
  prime_p_torsion_free_of_adic (rinf_p_tf Φ) x hx

private lemma one_not_mem_span_p_poly {p : ℕ} [Fact p.Prime] :
    (1 : Polynomial ℤ_[p]) ∉ Ideal.span {(p : Polynomial ℤ_[p])} := by
  intro h1
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  have hev := congrArg (Polynomial.evalRingHom 0) hq
  simp only [map_one, map_mul, map_natCast] at hev
  have hz := congrArg PadicInt.toZMod hev
  simp only [map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hz
  exact one_ne_zero hz

private lemma one_not_mem_span_p_rhat {p : ℕ} [Fact p.Prime] :
    (1 : Rhat p) ∉ Ideal.span {(p : Rhat p)} := by
  intro h1
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  let I : Ideal (Polynomial ℤ_[p]) := Ideal.span {(p : Polynomial ℤ_[p])}
  have hev := congrArg (AdicCompletion.evalOneₐ I) hq
  simp only [map_one, map_mul, map_natCast] at hev
  have hp0 : (p : Polynomial ℤ_[p] ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I) p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hp0, zero_mul] at hev
  have h1' : (1 : Polynomial ℤ_[p] ⧸ I) = 0 := hev
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h1'
  exact one_not_mem_span_p_poly h1'

private lemma one_not_mem_span_p_rinf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    (1 : Rinf Φ) ∉ Ideal.span {(p : Rinf Φ)} := by
  intro h1
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  induction u using DirectLimit.induction with | _ i r =>
  have heq : (⟦⟨i, (1 : Rhat p) - (p : Rhat p) * r⟩⟧ : Rinf Φ) = 0 := by
    change DirectLimit.Ring.of _ (transMap Φ) i (1 - (p : Rhat p) * r) = 0
    rw [map_sub, map_one, map_mul, map_natCast]
    exact sub_eq_zero.mpr hu
  rw [DirectLimit.exists_eq_zero] at heq
  obtain ⟨j, _, hj⟩ := heq
  rw [map_sub, map_one, map_mul, map_natCast, sub_eq_zero] at hj
  exact one_not_mem_span_p_rhat (Ideal.mem_span_singleton.mpr ⟨_, hj⟩)

private lemma one_not_mem_span_p_rhatInf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    (1 : RhatInf Φ) ∉ Ideal.span {(p : RhatInf Φ)} := by
  intro h1
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  let I : Ideal (Rinf Φ) := Ideal.span {(p : Rinf Φ)}
  have hev := congrArg (AdicCompletion.evalOneₐ I) hq
  simp only [map_one, map_mul, map_natCast] at hev
  have hp0 : (p : Rinf Φ ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I) p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hp0, zero_mul] at hev
  have h1' : (1 : Rinf Φ ⧸ I) = 0 := hev
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h1'
  exact one_not_mem_span_p_rinf Φ h1'

private lemma charP_quot_p {p : ℕ} (hp : Fact p.Prime) {A : Type*} [CommRing A]
    (h1 : (1 : A) ∉ Ideal.span {(p : A)}) : CharP (A ⧸ Ideal.span {(p : A)}) p := by
  let I : Ideal A := Ideal.span {(p : A)}
  have hnt : Nontrivial (A ⧸ I) := ⟨⟨1, 0, fun h => h1 (by
    rw [← map_one (Ideal.Quotient.mk I), ← map_zero (Ideal.Quotient.mk I), Ideal.Quotient.eq,
      sub_zero] at h
    exact h)⟩⟩
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    by_contra hdvd
    have hcop : Nat.Coprime p n := (hp.out.coprime_iff_not_dvd).mpr hdvd
    have hbez := Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I) p, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hcast := congrArg (Int.castRingHom (A ⧸ I)) hbez
    simp only [map_one, map_add, map_mul, map_natCast, hp0, hn, zero_mul, add_zero] at hcast
    exact one_ne_zero hcast
  · rintro ⟨m, rfl⟩
    have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I) p, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    simp [hp0]

private noncomputable def shiftInf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    Rinf Φ →+* Rinf Φ :=
  DirectLimit.Ring.lift _ (transMap Φ) (Rinf Φ)
    (fun i => (DirectLimit.Ring.of _ (transMap Φ) i).comp Φ)
    (fun i j hij x => by
      simp only [RingHom.coe_comp, Function.comp_apply]
      have hcomm : Φ (transMap Φ i j hij x) = transMap Φ i j hij (Φ x) := by
        simp only [transMap, iterateRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        exact (Function.iterate_succ_apply' Φ (j - i) x).symm.trans
          (Function.iterate_succ_apply Φ (j - i) x)
      rw [hcomm]
      exact DirectLimit.Ring.of_f (G := fun _ : ℕ => Rhat p) hij (Φ x))

private noncomputable def shiftInfInv {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    Rinf Φ →+* Rinf Φ :=
  DirectLimit.Ring.lift _ (transMap Φ) (Rinf Φ)
    (fun i => DirectLimit.Ring.of _ (transMap Φ) (i + 1))
    (fun i j hij x => by
      have hle : i + 1 ≤ j + 1 := Nat.add_le_add_right hij 1
      have heq : transMap Φ i j hij x = transMap Φ (i + 1) (j + 1) hle x := by
        simp only [transMap, Nat.add_sub_add_right]
      rw [heq]
      exact DirectLimit.Ring.of_f (G := fun _ : ℕ => Rhat p) hle x)

private lemma shiftInf_comp_inv {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    (shiftInf Φ).comp (shiftInfInv Φ) = RingHom.id (Rinf Φ) := by
  apply DirectLimit.Ring.hom_ext
  intro i
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, shiftInfInv,
    DirectLimit.Ring.lift_of, shiftInf]
  have h1 : Φ x = transMap Φ i (i + 1) (Nat.le_succ i) x := by
    simp [transMap, iterateRingHom]
  rw [h1]
  exact DirectLimit.Ring.of_f (G := fun _ : ℕ => Rhat p) (Nat.le_succ i) x

private lemma inv_comp_shiftInf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    (shiftInfInv Φ).comp (shiftInf Φ) = RingHom.id (Rinf Φ) := by
  apply DirectLimit.Ring.hom_ext
  intro i
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, shiftInf,
    DirectLimit.Ring.lift_of, shiftInfInv]
  have h1 : Φ x = transMap Φ i (i + 1) (Nat.le_succ i) x := by
    simp [transMap, iterateRingHom]
  rw [h1]
  exact DirectLimit.Ring.of_f (G := fun _ : ℕ => Rhat p) (Nat.le_succ i) x

private noncomputable def liftEndoFams {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (g : Rinf Φ →+* Rinf Φ) (n : ℕ) :
    RhatInf Φ →+* Rinf Φ ⧸ (Ideal.span {(p : Rinf Φ)} ^ n) :=
  (Ideal.quotientMap (Ideal.span {(p : Rinf Φ)} ^ n) g (fun x hx => by
    rw [Ideal.mem_comap]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨q, rfl⟩ := hx
    rw [map_mul, map_pow, map_natCast]
    exact dvd_mul_right _ _)).comp
    (AdicCompletion.evalₐ (Ideal.span {(p : Rinf Φ)}) n).toRingHom

private lemma liftEndoFams_compat {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (g : Rinf Φ →+* Rinf Φ) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : Rinf Φ)}) hmn).comp (liftEndoFams g n) =
      liftEndoFams g m := by
  ext x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : Rinf Φ)}) n x)
  simp only [liftEndoFams, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← evalₐ_factor (Ideal.span {(p : Rinf Φ)}) hmn x, ← hr]
  rfl

private noncomputable def liftEndoToRhatInf {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (g : Rinf Φ →+* Rinf Φ) : RhatInf Φ →+* RhatInf Φ :=
  AdicCompletion.liftRingHom (Ideal.span {(p : Rinf Φ)})
    (liftEndoFams g) (liftEndoFams_compat g)

private lemma evalₐ_liftEndoToRhatInf {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (g : Rinf Φ →+* Rinf Φ) (n : ℕ) (x : RhatInf Φ) :
    AdicCompletion.evalₐ (Ideal.span {(p : Rinf Φ)}) n (liftEndoToRhatInf g x) =
      liftEndoFams g n x :=
  AdicCompletion.evalₐ_liftRingHom (Ideal.span {(p : Rinf Φ)})
    (liftEndoFams g) (liftEndoFams_compat g) n x

private lemma liftEndoToRhatInf_id {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) :
    liftEndoToRhatInf (RingHom.id (Rinf Φ)) = RingHom.id (RhatInf Φ) := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_liftEndoToRhatInf]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : Rinf Φ)}) n x)
  simp only [liftEndoFams, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RingHom.id_apply]
  rw [← hr, Ideal.quotientMap_mk, RingHom.id_apply]

private lemma liftEndoToRhatInf_comp {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (g₂ g₁ : Rinf Φ →+* Rinf Φ) :
    liftEndoToRhatInf (g₂.comp g₁) = (liftEndoToRhatInf g₂).comp (liftEndoToRhatInf g₁) := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [RingHom.coe_comp, Function.comp_apply, evalₐ_liftEndoToRhatInf, liftEndoFams,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : Rinf Φ)}) n x)
  rw [← hr, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

private lemma mem_span_p_iff_evalOneₐ_eq_zero {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p)
    (x : RhatInf Φ) :
    x ∈ Ideal.span {(p : RhatInf Φ)} ↔
      AdicCompletion.evalOneₐ (Ideal.span {(p : Rinf Φ)}) x = 0 := by
  let I₀ : Ideal (Rinf Φ) := Ideal.span {(p : Rinf Φ)}
  constructor
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, rfl⟩ := hx
    simp only [map_mul, map_natCast]
    have hp0 : (p : Rinf Φ ⧸ I₀) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I₀) p, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hp0, zero_mul]
  · intro hx
    have hpow : I₀ ^ 1 = I₀ := pow_one I₀
    have hev1 : AdicCompletion.evalₐ I₀ 1 x = 0 := by
      have hf : (Ideal.Quotient.factor (show I₀ ^ 1 ≤ I₀ by simp) (AdicCompletion.evalₐ I₀ 1 x)) = 0 := hx
      have hinj : Function.Injective (Ideal.Quotient.factor (show I₀ ^ 1 ≤ I₀ by simp)) := by
        intro a b hab
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at hab
        rw [Ideal.Quotient.eq] at hab ⊢
        simpa [hpow] using hab
      exact hinj (hf.trans (map_zero _).symm)
    have hev0 : AdicCompletion.eval I₀ (Rinf Φ) 1 x = 0 := by
      rw [← AdicCompletion.factor_evalₐ_eq_eval I₀ x (le_of_eq (by simp)), hev1, map_zero]
    have hker : x ∈ (AdicCompletion.eval I₀ (Rinf Φ) 1).ker := hev0
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), pow_one] at hker
    have hsub : (I₀ • ⊤ : Submodule (Rinf Φ) (RhatInf Φ)) ≤
        (Ideal.span {(p : RhatInf Φ)}).restrictScalars (Rinf Φ) := by
      rw [Submodule.smul_le]
      intro a ha y _
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      change algebraMap (Rinf Φ) (RhatInf Φ) ((p : Rinf Φ) * b) * y ∈ Ideal.span {(p : RhatInf Φ)}
      rw [map_mul, map_natCast, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact hsub hker

private lemma evalOneₐ_phiInf {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (hΦ : ∀ r : Rhat p,
      Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) (Φ r) =
        (Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) r) ^ p)
    (x : RhatInf Φ) :
    AdicCompletion.evalOneₐ (Ideal.span {(p : Rinf Φ)}) (liftEndoToRhatInf (shiftInf Φ) x) =
      (AdicCompletion.evalOneₐ (Ideal.span {(p : Rinf Φ)}) x) ^ p := by
  let I₀ : Ideal (Rinf Φ) := Ideal.span {(p : Rinf Φ)}
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I₀ x)
  have hev1 : AdicCompletion.evalₐ I₀ 1 x = Ideal.Quotient.mk (I₀ ^ 1) u := by
    have hinj : Function.Injective (Ideal.Quotient.factor (show I₀ ^ 1 ≤ I₀ by simp)) := by
      intro a b hab
      obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at hab
      rw [Ideal.Quotient.eq] at hab ⊢
      simpa [pow_one] using hab
    apply hinj
    rw [AdicCompletion.factorₐ_evalₐ_one, ← hu, Ideal.Quotient.factor_mk]
  rw [← AdicCompletion.factorₐ_evalₐ_one, evalₐ_liftEndoToRhatInf]
  dsimp only [liftEndoFams, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [hev1, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, ← hu, ← map_pow]
  rw [Ideal.Quotient.eq]
  change shiftInf Φ u - u ^ p ∈ I₀
  induction u using DirectLimit.induction with | _ i r =>
  change DirectLimit.Ring.of _ (transMap Φ) i (Φ r) -
      (DirectLimit.Ring.of _ (transMap Φ) i r) ^ p ∈ I₀
  rw [← map_pow, ← map_sub]
  have hmem : Φ r - r ^ p ∈ Ideal.span {(p : Rhat p)} := by
    rw [← Ideal.Quotient.eq, hΦ r]
    exact (map_pow (Ideal.Quotient.mk (Ideal.span {(p : Rhat p)})) r p).symm
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  rw [hq, map_mul, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma perfectRing_quot_p {p : ℕ} [Fact p.Prime] {Φ : Rhat p →+* Rhat p}
    (hΦ : ∀ r : Rhat p,
      Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) (Φ r) =
        (Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) r) ^ p) :
    PerfectRing (RhatInf Φ ⧸ Ideal.span {(p : RhatInf Φ)}) p := by
  let I : Ideal (RhatInf Φ) := Ideal.span {(p : RhatInf Φ)}
  let φ : RhatInf Φ →+* RhatInf Φ := liftEndoToRhatInf (shiftInf Φ)
  let ψ : RhatInf Φ →+* RhatInf Φ := liftEndoToRhatInf (shiftInfInv Φ)
  have hφψ : φ.comp ψ = RingHom.id _ := by
    rw [← liftEndoToRhatInf_comp, shiftInf_comp_inv, liftEndoToRhatInf_id]
  have hψφ : ψ.comp φ = RingHom.id _ := by
    rw [← liftEndoToRhatInf_comp, inv_comp_shiftInf, liftEndoToRhatInf_id]
  have hφ_mem : I ≤ Ideal.comap φ I := fun x hx => by
    rw [Ideal.mem_comap]
    rw [mem_span_p_iff_evalOneₐ_eq_zero] at hx ⊢
    rw [evalOneₐ_phiInf hΦ x, hx, zero_pow (Fact.out : Nat.Prime p).ne_zero]
  have hψ_mem : I ≤ Ideal.comap ψ I := fun x hx => by
    rw [Ideal.mem_comap]
    rw [Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨q, rfl⟩ := hx
    rw [map_mul, map_natCast]
    exact dvd_mul_right _ _
  let qφ : RhatInf Φ ⧸ I →+* RhatInf Φ ⧸ I := Ideal.quotientMap I φ hφ_mem
  let qψ : RhatInf Φ ⧸ I →+* RhatInf Φ ⧸ I := Ideal.quotientMap I ψ hψ_mem
  have hbij : Function.Bijective (fun a : RhatInf Φ ⧸ I => a ^ p) := by
    have hfun : (fun a : RhatInf Φ ⧸ I => a ^ p) = ⇑qφ := by
      funext a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [qφ, Ideal.quotientMap_mk, ← map_pow]
      rw [Ideal.Quotient.eq]
      change x ^ p - φ x ∈ I
      rw [mem_span_p_iff_evalOneₐ_eq_zero, map_sub, map_pow, evalOneₐ_phiInf hΦ x, sub_self]
    rw [hfun]
    refine ⟨fun a b hab => ?_, fun b => ⟨qψ b, ?_⟩⟩
    · have h1 := congrArg qψ hab
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [qφ, qψ, Ideal.quotientMap_mk] at h1
      change Ideal.Quotient.mk I ((ψ.comp φ) x) = Ideal.Quotient.mk I ((ψ.comp φ) y) at h1
      rwa [hψφ, RingHom.id_apply, RingHom.id_apply] at h1
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [qφ, qψ, Ideal.quotientMap_mk]
      change Ideal.Quotient.mk I ((φ.comp ψ) y) = Ideal.Quotient.mk I y
      rw [hφψ, RingHom.id_apply]
  exact ⟨hbij⟩

private lemma dvd_pow_sub_pow_of_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {n : ℕ} (hn : 1 ≤ n) {a b : A} (h : (p : A) ^ n ∣ a - b) :
    (p : A) ^ (n + 1) ∣ a ^ p - b ^ p := by
  obtain ⟨c, hc⟩ := h
  have ha : a = b + (p : A) ^ n * c := sub_eq_iff_eq_add'.mp hc
  rw [ha, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k hk
  rw [Finset.mem_range] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow, ← pow_mul]
    have hle : n + 1 ≤ n * p := by nlinarith [hp.two_le]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hle) _
  · have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hkpos.ne' hk
    obtain ⟨m, hm⟩ := hdvd
    have hpk : 1 ≤ p - k := Nat.sub_pos_of_lt hk
    have hle : n + 1 ≤ 1 + n * (p - k) := by nlinarith
    have hterm : b ^ k * ((p : A) ^ n * c) ^ (p - k) * ↑(Nat.choose p k) =
        (p : A) ^ (1 + n * (p - k)) * (b ^ k * c ^ (p - k) * (m : A)) := by
      rw [hm, Nat.cast_mul, mul_pow, ← pow_mul, pow_add, pow_one]
      ring
    rw [hterm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hle) _

private lemma dvd_pow_iter {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {a b : A} (h : (p : A) ∣ a - b) :
    ∀ m : ℕ, (p : A) ^ (m + 1) ∣ a ^ (p ^ m) - b ^ (p ^ m)
  | 0 => by simpa using h
  | m + 1 => by
    rw [pow_succ p m, pow_mul, pow_mul]
    exact dvd_pow_sub_pow_of_dvd hp (Nat.succ_pos m) (dvd_pow_iter hp h m)

private lemma ghostComponent_eq {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (w : WittVector p A) (n : ℕ) :
    WittVector.ghostComponent n w =
      ∑ i ∈ Finset.range (n + 1), (p : A) ^ i * w.coeff i ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply]
  have h : MvPolynomial.map (algebraMap ℤ A) (wittPolynomial p ℤ n) = wittPolynomial p A n :=
    map_wittPolynomial p (algebraMap ℤ A) n
  have h2 : MvPolynomial.aeval w.coeff (wittPolynomial p ℤ n) =
      MvPolynomial.aeval w.coeff (MvPolynomial.map (algebraMap ℤ A) (wittPolynomial p ℤ n)) := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [h2, h, aeval_wittPolynomial]

private lemma ghost_coeff_unique {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (htf : ∀ a : A, (p : A) * a = 0 → a = 0) {w₁ w₂ : WittVector p A} {n : ℕ}
    (h : ∀ m ≤ n, WittVector.ghostComponent m w₁ = WittVector.ghostComponent m w₂) :
    ∀ m ≤ n, w₁.coeff m = w₂.coeff m := by
  intro m hm
  induction m using Nat.strongRecOn with | ind m ih =>
  have hgm := h m hm
  rw [ghostComponent_eq, ghostComponent_eq, Finset.sum_range_succ, Finset.sum_range_succ] at hgm
  have hsum_eq : ∑ i ∈ Finset.range m, (p : A) ^ i * w₁.coeff i ^ (p ^ (m - i)) =
      ∑ i ∈ Finset.range m, (p : A) ^ i * w₂.coeff i ^ (p ^ (m - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [ih i him (him.le.trans hm)]
  rw [hsum_eq, Nat.sub_self, pow_zero, pow_one, pow_one, add_left_cancel_iff] at hgm
  have hsub : (p : A) ^ m * (w₁.coeff m - w₂.coeff m) = 0 := by
    rw [mul_sub, hgm, sub_self]
  have cancel_pow : ∀ k (z : A), (p : A) ^ k * z = 0 → z = 0 := by
    intro k z hz
    induction k with
    | zero => simpa using hz
    | succ k ihk =>
      apply ihk
      apply htf
      rw [← mul_assoc, ← pow_succ']
      exact hz
  exact sub_eq_zero.mp (cancel_pow m _ hsub)

private lemma dwork_exists {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (φ : A →+* A) (hφ : ∀ y : A, (p : A) ∣ φ y - y ^ p) (x : A) :
    ∀ n : ℕ, ∃ w : WittVector p A, ∀ m ≤ n, WittVector.ghostComponent m w = φ^[m] x
  | 0 => ⟨WittVector.mk p (fun _ => x), fun m hm => by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rw [ghostComponent_eq]
      simp⟩
  | n + 1 => by
    obtain ⟨w, hw⟩ := dwork_exists φ hφ x n
    let w' : WittVector p A := WittVector.mk p (fun i => if i = n + 1 then 0 else w.coeff i)
    have hg_prev : φ (WittVector.ghostComponent n w) = φ^[n + 1] x := by
      rw [hw n (le_refl n), ← Function.iterate_succ_apply' φ n x]
    have hdiff : φ (WittVector.ghostComponent n w) - WittVector.ghostComponent (n + 1) w' =
        ∑ i ∈ Finset.range (n + 1),
          (p : A) ^ i * ((φ (w.coeff i)) ^ (p ^ (n - i)) - (w.coeff i) ^ (p ^ (n + 1 - i))) := by
      have hg1 : WittVector.ghostComponent n w =
          ∑ i ∈ Finset.range (n + 1), (p : A) ^ i * w.coeff i ^ (p ^ (n - i)) :=
        ghostComponent_eq w n
      have hg2 : WittVector.ghostComponent (n + 1) w' =
          ∑ i ∈ Finset.range (n + 1), (p : A) ^ i * w.coeff i ^ (p ^ (n + 1 - i)) := by
        rw [ghostComponent_eq, Finset.sum_range_succ]
        simp only [w', WittVector.coeff_mk, ↓reduceIte,
          zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero), mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ n + 1 := (Finset.mem_range.mp hi).ne
        simp [hne]
      rw [hg1, hg2, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_natCast, map_pow, mul_sub]
    have hdvd_diff : (p : A) ^ (n + 1) ∣
        φ^[n + 1] x - WittVector.ghostComponent (n + 1) w' := by
      rw [← hg_prev, hdiff]
      apply Finset.dvd_sum
      intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      have hexp : n + 1 - i = (n - i) + 1 := by omega
      rw [hexp, pow_succ' p (n - i), pow_mul]
      have hd := dvd_pow_iter (Fact.out : Nat.Prime p) (hφ (w.coeff i)) (n - i)
      have hpow : (p : A) ^ (n + 1) = (p : A) ^ i * (p : A) ^ (n - i + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact mul_dvd_mul_left _ hd
    obtain ⟨c, hc⟩ := hdvd_diff
    let w'' : WittVector p A := WittVector.mk p (fun i => if i = n + 1 then c else w.coeff i)
    refine ⟨w'', fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hmlt | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hmlt
      have hgm : WittVector.ghostComponent m w'' = WittVector.ghostComponent m w := by
        rw [ghostComponent_eq, ghostComponent_eq]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ hmn)
        simp [w'', hi_lt.ne]
      rw [hgm, hw m hmn]
    · have hg_w'' : WittVector.ghostComponent (n + 1) w'' =
          WittVector.ghostComponent (n + 1) w' + (p : A) ^ (n + 1) * c := by
        rw [ghostComponent_eq, ghostComponent_eq, Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [w'', w', WittVector.coeff_mk, ↓reduceIte, Nat.sub_self, pow_zero, pow_one,
          mul_zero, add_zero]
        have hsum_eq : ∑ i ∈ Finset.range (n + 1),
              (p : A) ^ i * (if i = n + 1 then c else w.coeff i) ^ (p ^ (n + 1 - i)) =
            ∑ i ∈ Finset.range (n + 1),
              (p : A) ^ i * (if i = n + 1 then 0 else w.coeff i) ^ (p ^ (n + 1 - i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ n + 1 := (Finset.mem_range.mp hi).ne
          simp [hne]
        rw [hsum_eq]
      rw [hg_w'', ← hc, add_sub_cancel]

private noncomputable def dworkFun {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (φ : A →+* A) (hφ : ∀ y : A, (p : A) ∣ φ y - y ^ p) (x : A) : WittVector p A :=
  WittVector.mk p (fun n => (Classical.choose (dwork_exists φ hφ x n)).coeff n)

private lemma ghostComponent_dworkFun {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (htf : ∀ a : A, (p : A) * a = 0 → a = 0)
    (φ : A →+* A) (hφ : ∀ y : A, (p : A) ∣ φ y - y ^ p) (x : A) (n : ℕ) :
    WittVector.ghostComponent n (dworkFun φ hφ x) = φ^[n] x := by
  have hspec := Classical.choose_spec (dwork_exists φ hφ x n)
  have hagree : ∀ m ≤ n,
      (dworkFun φ hφ x).coeff m = (Classical.choose (dwork_exists φ hφ x n)).coeff m := by
    intro m hm
    change (Classical.choose (dwork_exists φ hφ x m)).coeff m =
      (Classical.choose (dwork_exists φ hφ x n)).coeff m
    apply ghost_coeff_unique htf (n := m) _ m (le_refl m)
    intro k hk
    rw [Classical.choose_spec (dwork_exists φ hφ x m) k hk,
      hspec k (hk.trans hm)]
  have hgc : WittVector.ghostComponent n (dworkFun φ hφ x) =
      WittVector.ghostComponent n (Classical.choose (dwork_exists φ hφ x n)) := by
    rw [ghostComponent_eq, ghostComponent_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hagree i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hgc, hspec n (le_refl n)]

private noncomputable def dworkHom {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (htf : ∀ a : A, (p : A) * a = 0 → a = 0)
    (φ : A →+* A) (hφ : ∀ y : A, (p : A) ∣ φ y - y ^ p) : A →+* WittVector p A where
  toFun := dworkFun φ hφ
  map_zero' := by
    apply WittVector.ext
    intro n
    apply ghost_coeff_unique htf (n := n) _ n (le_refl n)
    intro m _
    rw [ghostComponent_dworkFun htf, map_zero]
    exact (iterateRingHom φ m).map_zero
  map_one' := by
    apply WittVector.ext
    intro n
    apply ghost_coeff_unique htf (n := n) _ n (le_refl n)
    intro m _
    rw [ghostComponent_dworkFun htf, map_one]
    exact (iterateRingHom φ m).map_one
  map_add' x y := by
    apply WittVector.ext
    intro n
    apply ghost_coeff_unique htf (n := n) _ n (le_refl n)
    intro m _
    rw [map_add, ghostComponent_dworkFun htf, ghostComponent_dworkFun htf,
      ghostComponent_dworkFun htf]
    exact (iterateRingHom φ m).map_add x y
  map_mul' x y := by
    apply WittVector.ext
    intro n
    apply ghost_coeff_unique htf (n := n) _ n (le_refl n)
    intro m _
    rw [map_mul, ghostComponent_dworkFun htf, ghostComponent_dworkFun htf,
      ghostComponent_dworkFun htf]
    exact (iterateRingHom φ m).map_mul x y

private lemma bijective_of_padic_lift {p : ℕ} (_ : Fact p.Prime)
    {A B : Type*} [CommRing A] [CommRing B]
    [IsAdicComplete (Ideal.span {(p : A)}) A]
    [IsAdicComplete (Ideal.span {(p : B)}) B]
    (htfB : ∀ b : B, (p : B) * b = 0 → b = 0)
    (f : A →+* B)
    (hker : ∀ x : A, f x ∈ Ideal.span {(p : B)} → x ∈ Ideal.span {(p : A)})
    (hsurj : ∀ y : B, ∃ x : A, y - f x ∈ Ideal.span {(p : B)}) :
    Function.Bijective f := by
  let IA : Ideal A := Ideal.span {(p : A)}
  let IB : Ideal B := Ideal.span {(p : B)}
  have cancel_p_pow_B : ∀ n (b : B), (p : B) ^ n * b = 0 → b = 0 := by
    intro n b hb
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      apply ih
      apply htfB
      rw [← mul_assoc, ← pow_succ']
      exact hb
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hpow : ∀ n : ℕ, x ∈ IA ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
        obtain ⟨u, rfl⟩ := ih
        have hfu0 : (p : B) ^ n * f u = 0 := by
          rw [← map_natCast f, ← map_pow f, ← map_mul f, hx]
        have hfu : f u = 0 := cancel_p_pow_B n (f u) hfu0
        have hu : u ∈ IA := hker u (by rw [hfu]; exact Ideal.zero_mem _)
        rw [Ideal.mem_span_singleton] at hu
        obtain ⟨v, rfl⟩ := hu
        exact ⟨v, by rw [pow_succ]; ring⟩
    apply IsHausdorff.haus (I := IA) (M := A) (inferInstance)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hpow n
  · intro y
    let step : B → A × B := fun b =>
      let a := Classical.choose (hsurj b)
      let c := Classical.choose (Ideal.mem_span_singleton.mp (Classical.choose_spec (hsurj b)))
      (a, c)
    have hstep : ∀ b : B, b - f (step b).1 = (p : B) * (step b).2 := fun b =>
      Classical.choose_spec (Ideal.mem_span_singleton.mp (Classical.choose_spec (hsurj b)))
    let st : ℕ → A × B := Nat.rec (0, y) (fun _ p => step p.2)
    let aSeq : ℕ → A := fun n => (st (n + 1)).1
    let rSeq : ℕ → B := fun n => (st n).2
    have hr0 : rSeq 0 = y := rfl
    have hrec : ∀ n : ℕ, rSeq n - f (aSeq n) = (p : B) * rSeq (n + 1) := fun n => hstep (st n).2
    let s : ℕ → A := fun n => ∑ i ∈ Finset.range n, (p : A) ^ i * aSeq i
    have hs_cauchy : ∀ {m n : ℕ}, m ≤ n →
        s m ≡ s n [SMOD (IA ^ m • ⊤ : Submodule A A)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      dsimp only [s]
      rw [Finset.sum_range_add, sub_add_cancel_left, Ideal.neg_mem_iff]
      apply Ideal.sum_mem
      intro i _
      rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := IA) (M := A) inferInstance hs_cauchy
    refine ⟨x, ?_⟩
    have hy_rem : ∀ n : ℕ, y - f (s n) = (p : B) ^ n * rSeq n := by
      intro n
      induction n with
      | zero => simp [s, hr0]
      | succ n ih =>
        have hs_succ : s (n + 1) = s n + (p : A) ^ n * aSeq n := Finset.sum_range_succ _ n
        rw [hs_succ, map_add, map_mul, map_pow, map_natCast]
        calc y - (f (s n) + (p : B) ^ n * f (aSeq n))
            = (y - f (s n)) - (p : B) ^ n * f (aSeq n) := by ring
          _ = (p : B) ^ n * (rSeq n - f (aSeq n)) := by rw [ih, mul_sub]
          _ = (p : B) ^ n * ((p : B) * rSeq (n + 1)) := by rw [hrec n]
          _ = (p : B) ^ (n + 1) * rSeq (n + 1) := by rw [pow_succ]; ring
    have hsub_zero : y - f x = 0 := by
      apply IsHausdorff.haus (I := IB) (M := B) inferInstance
      intro n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      have hxn := hx n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hxn
      obtain ⟨u, hu⟩ := hxn
      have hfx : f (s n) - f x = (p : B) ^ n * f u := by
        rw [← map_sub, hu, map_mul, map_pow, map_natCast]
      refine ⟨rSeq n + f u, ?_⟩
      calc y - f x = (y - f (s n)) + (f (s n) - f x) := by ring
        _ = (p : B) ^ n * rSeq n + (p : B) ^ n * f u := by rw [hy_rem n, hfx]
        _ = (p : B) ^ n * (rSeq n + f u) := by ring
    exact (sub_eq_zero.mp hsub_zero).symm

end MO104753

open OMA.S_mo_104753 in
theorem OMA.solution : type_of% @OMA.S_mo_104753.main := by
  intro p hp Φ hΦ
  let I₀ : Ideal (Rinf Φ) := Ideal.span {(p : Rinf Φ)}
  let I : Ideal (RhatInf Φ) := Ideal.span {(p : RhatInf Φ)}
  let k := RhatInf Φ ⧸ I
  have : CharP k p := MO104753.charP_quot_p hp (MO104753.one_not_mem_span_p_rhatInf Φ)
  have : PerfectRing k p := MO104753.perfectRing_quot_p hΦ
  have : IsAdicComplete I₀ (RhatInf Φ) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hI_map : I₀.map (algebraMap (Rinf Φ) (RhatInf Φ)) = I := by
    simp [I₀, I, Ideal.map_span]
  have : IsHausdorff I (RhatInf Φ) := by
    rw [← hI_map]
    exact (IsHausdorff.map_algebraMap_iff (I := I₀) (M := RhatInf Φ)).mpr inferInstance
  have : IsPrecomplete I (RhatInf Φ) := by
    rw [← hI_map]
    exact (IsPrecomplete.map_algebraMap_iff (I := I₀) (M := RhatInf Φ)).mpr inferInstance
  have : IsAdicComplete I (RhatInf Φ) := ⟨⟩
  let φ : RhatInf Φ →+* RhatInf Φ :=
    MO104753.liftEndoToRhatInf (MO104753.shiftInf Φ)
  have hφ : ∀ y : RhatInf Φ, (p : RhatInf Φ) ∣ φ y - y ^ p := fun y => by
    rw [← Ideal.mem_span_singleton]
    change φ y - y ^ p ∈ I
    rw [MO104753.mem_span_p_iff_evalOneₐ_eq_zero, map_sub, map_pow,
      MO104753.evalOneₐ_phiInf hΦ y, sub_self]
  let α := MO104753.dworkHom (MO104753.rhatInf_p_tf Φ) φ hφ
  let π : RhatInf Φ →+* k := Ideal.Quotient.mk I
  let f : RhatInf Φ →+* WittVector p k := (WittVector.map π).comp α
  have hcoeff0 : ∀ x : RhatInf Φ, (f x).coeff 0 = π x := fun x => by
    change π ((α x).coeff 0) = π x
    have hg0 := MO104753.ghostComponent_dworkFun (MO104753.rhatInf_p_tf Φ) φ hφ x 0
    have h0' : (α x).coeff 0 = x := by
      have hmk := MO104753.ghostComponent_eq (α x) 0
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, tsub_self,
        pow_one, one_mul] at hmk
      exact hmk.symm.trans hg0
    rw [h0']
  have hker : ∀ x : RhatInf Φ, f x ∈ Ideal.span {(p : WittVector p k)} → x ∈ I := by
    intro x hx
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hcoeff0] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hsurj : ∀ y : WittVector p k, ∃ x : RhatInf Φ,
      y - f x ∈ Ideal.span {(p : WittVector p k)} := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (y.coeff 0)
    refine ⟨x, ?_⟩
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    change WittVector.constantCoeff (y - f x) = 0
    rw [RingHom.map_sub]
    change y.coeff 0 - (f x).coeff 0 = 0
    rw [hcoeff0, ← hx, sub_self]
  have htfB : ∀ b : WittVector p k, (p : WittVector p k) * b = 0 → b = 0 := fun b hb =>
    WittVector.eq_zero_of_p_mul_eq_zero b (by rwa [mul_comm])
  have hbij := MO104753.bijective_of_padic_lift hp htfB f hker hsurj
  exact ⟨RingEquiv.ofBijective f hbij⟩

