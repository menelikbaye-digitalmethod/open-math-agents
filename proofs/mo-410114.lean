import OMAStatements.S_mo_410114

open TensorProduct

noncomputable section

private def idealX2 (p : ℕ) : Ideal (Polynomial (ZMod p)) :=
  Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}

private abbrev R (p : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ idealX2 p

private def mkR (p : ℕ) : Polynomial (ZMod p) →ₐ[ZMod p] R p :=
  Ideal.Quotient.mkₐ (ZMod p) (idealX2 p)

private def eps (p : ℕ) : R p :=
  mkR p Polynomial.X

private def piR (p : ℕ) : R p →ₐ[ZMod p] ZMod p :=
  Ideal.Quotient.liftₐ (idealX2 p) (Polynomial.aeval (0 : ZMod p)) <| by
    have hle : idealX2 p ≤ RingHom.ker (Polynomial.aeval (0 : ZMod p)).toRingHom := by
      rw [idealX2, Ideal.span_le]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      simp [RingHom.mem_ker]
    exact fun a ha => hle ha

private lemma eps_sq (p : ℕ) : eps p ^ 2 = 0 := by
  dsimp [eps]
  rw [← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)

private lemma eps_pow_of_two_le (p n : ℕ) (hn : 2 ≤ n) : eps p ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, eps_sq, mul_zero]

private lemma algebraMap_injective (p : ℕ) :
    Function.Injective (algebraMap (ZMod p) (R p)) := by
  intro a b hab
  have h := congr_arg (piR p) hab
  simpa using h

private lemma R_charP (p : ℕ) [Fact p.Prime] : CharP (R p) p :=
  charP_of_injective_algebraMap (algebraMap_injective p) p

private lemma R_decomp (p : ℕ) (r : R p) :
    ∃ a b : ZMod p, r = algebraMap (ZMod p) (R p) a + algebraMap (ZMod p) (R p) b * eps p := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  change ∃ a b : ZMod p, mkR p q = _
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨a, 0, ?_⟩
    rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
    simp
  | add q1 q2 h1 h2 =>
    obtain ⟨a1, b1, hq1⟩ := h1
    obtain ⟨a2, b2, hq2⟩ := h2
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [map_add, hq1, hq2, map_add, map_add]
    ring
  | monomial n a =>
    rcases n with _ | n
    · refine ⟨0, a, ?_⟩
      rw [zero_add, pow_one, map_mul, ← Polynomial.algebraMap_eq, AlgHom.commutes]
      simp [eps]
    · refine ⟨0, 0, ?_⟩
      simp only [map_mul, map_pow, show mkR p Polynomial.X = eps p from rfl]
      rw [eps_pow_of_two_le p (n + 1 + 1) (by omega), mul_zero]
      simp

private lemma coeff1_vanish (p : ℕ) (q : Polynomial (ZMod p)) (hq : q ∈ idealX2 p) :
    q.coeff 1 = 0 := by
  rw [idealX2, Ideal.mem_span_singleton] at hq
  obtain ⟨g, rfl⟩ := hq
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : i = 2
  · subst hi; simp at hij; omega
  · rw [Polynomial.coeff_X_pow, if_neg hi, zero_mul]

private def L1 (p : ℕ) : R p →ₗ[ZMod p] ZMod p where
  toFun := Quotient.lift (fun q : Polynomial (ZMod p) => q.coeff 1) fun q1 q2 hab => by
    have hmk : Ideal.Quotient.mk (idealX2 p) q1 = Ideal.Quotient.mk (idealX2 p) q2 :=
      Quotient.sound hab
    rw [Ideal.Quotient.eq] at hmk
    have h0 := coeff1_vanish p (q1 - q2) hmk
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
  map_add' x y := by
    obtain ⟨q1, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q2, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Polynomial.coeff_add q1 q2 1
  map_smul' c x := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (c • q).coeff 1 = c * q.coeff 1
    exact Polynomial.coeff_smul c q 1

private lemma L1_mkR (p : ℕ) (q : Polynomial (ZMod p)) : L1 p (mkR p q) = q.coeff 1 := rfl

private lemma L1_one (p : ℕ) : L1 p 1 = 0 := by
  change L1 p (mkR p 1) = 0
  rw [L1_mkR, Polynomial.coeff_one, if_neg (by omega)]

private lemma L1_eps (p : ℕ) : L1 p (eps p) = 1 := by
  change L1 p (mkR p Polynomial.X) = 1
  rw [L1_mkR, Polynomial.coeff_X_one]

private lemma R_eq_pi_add_L1 (p : ℕ) (r : R p) :
    r = algebraMap (ZMod p) (R p) (piR p r) + algebraMap (ZMod p) (R p) (L1 p r) * eps p := by
  obtain ⟨a, b, rfl⟩ := R_decomp p r
  have hpi : piR p (algebraMap (ZMod p) (R p) a + algebraMap (ZMod p) (R p) b * eps p) = a := by
    have he : piR p (eps p) = 0 := by
      change Polynomial.aeval (0 : ZMod p) Polynomial.X = 0
      simp
    simp [map_add, map_mul, he]
  have hl1 : L1 p (algebraMap (ZMod p) (R p) a + algebraMap (ZMod p) (R p) b * eps p) = b := by
    have hsmul : ∀ (c : ZMod p) (x : R p), algebraMap (ZMod p) (R p) c * x = c • x :=
      fun c x => (Algebra.smul_def c x).symm
    rw [← mul_one (algebraMap (ZMod p) (R p) a), hsmul a 1,
      hsmul b (eps p), map_add, map_smul, map_smul, L1_one, L1_eps, smul_zero, zero_add,
      smul_eq_mul, mul_one]
  rw [hpi, hl1]

private lemma frob_apply (p : ℕ) [hp : Fact p.Prime] [CharP (R p) p] (r : R p) :
    frobenius (R p) p r = algebraMap (ZMod p) (R p) (piR p r) := by
  obtain ⟨a, b, rfl⟩ := R_decomp p r
  rw [map_add, map_mul, frobenius_def, frobenius_def, frobenius_def, ← map_pow, ← map_pow,
    eps_pow_of_two_le p p hp.out.two_le, mul_zero, add_zero]
  have ha : a ^ p = a := by
    rw [← frobenius_def (R := ZMod p), ← ZMod.natCast_zmod_val a, map_natCast,
      ZMod.natCast_zmod_val]
  have hpi : piR p (algebraMap (ZMod p) (R p) a + algebraMap (ZMod p) (R p) b * eps p) = a := by
    have he : piR p (eps p) = 0 := by
      change Polynomial.aeval (0 : ZMod p) Polynomial.X = 0
      simp
    simp [map_add, map_mul, he]
  rw [ha, hpi]

private lemma R_flat_over_range (p : ℕ) [hp : Fact p.Prime] [CharP (R p) p] :
    Module.Flat (frobenius (R p) p).range (R p) := by
  let S := (frobenius (R p) p).range
  let e : ZMod p ≃+* S :=
    { toFun := fun a => ⟨algebraMap (ZMod p) (R p) a, algebraMap (ZMod p) (R p) a, by
        rw [frob_apply, AlgHom.commutes]
        simp⟩
      invFun := fun s => piR p s.1
      left_inv := fun a => by dsimp; rw [AlgHom.commutes]; simp
      right_inv := fun s => by
        obtain ⟨r, hr⟩ := s.2
        ext
        dsimp
        rw [← hr, frob_apply, AlgHom.commutes]
        simp
      map_mul' := fun a b => by ext; simp [map_mul]
      map_add' := fun a b => by ext; simp [map_add] }
  let eMod : (S × S) ≃ₗ[S] R p :=
    { toFun := fun st => (st.1 : R p) + (st.2 : R p) * eps p
      invFun := fun r => (e (piR p r), e (L1 p r))
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Subring.coe_add]
        ring
      map_smul' := fun s x => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
          Subring.coe_mul]
        change (s : R p) * (x.1 : R p) + (s : R p) * (x.2 : R p) * eps p =
          (s : R p) * ((x.1 : R p) + (x.2 : R p) * eps p)
        ring
      left_inv := fun st => by
        rcases st with ⟨s1, s2⟩
        have hpi_alg : ∀ x : ZMod p, piR p (algebraMap (ZMod p) (R p) x) = x :=
          fun x => by rw [AlgHom.commutes]; simp
        have hs1 : (s1 : R p) = algebraMap (ZMod p) (R p) (piR p s1.1) := by
          obtain ⟨r, hr⟩ := s1.2
          simp_rw [← hr, frob_apply, hpi_alg]
        have hs2 : (s2 : R p) = algebraMap (ZMod p) (R p) (piR p s2.1) := by
          obtain ⟨r, hr⟩ := s2.2
          simp_rw [← hr, frob_apply, hpi_alg]
        have heps : piR p (eps p) = 0 := by
          change Polynomial.aeval (0 : ZMod p) Polynomial.X = 0
          simp
        have hpi : piR p ((s1 : R p) + (s2 : R p) * eps p) = piR p s1.1 := by
          simp [map_add, map_mul, heps]
        have hl1 : L1 p ((s1 : R p) + (s2 : R p) * eps p) = piR p s2.1 := by
          rw [hs1, hs2, hpi_alg]
          have hsmul : ∀ (c : ZMod p) (x : R p), algebraMap (ZMod p) (R p) c * x = c • x :=
            fun c x => (Algebra.smul_def c x).symm
          rw [← mul_one (algebraMap (ZMod p) (R p) (piR p s1.1)), hsmul _ 1,
            hsmul _ (eps p), map_add, map_smul, map_smul, L1_one, L1_eps, smul_zero, zero_add,
            smul_eq_mul, mul_one]
        refine Prod.ext ?_ ?_
        · dsimp; rw [hpi]; exact e.right_inv s1
        · dsimp; rw [hl1]; exact e.right_inv s2
      right_inv := fun r => by
        dsimp [e]
        exact (R_eq_pi_add_L1 p r).symm }
  have : Module.Free S (S × S) := inferInstance
  exact Module.Flat.of_linearEquiv eMod.symm

private def FrobMod (p : ℕ) : Type := R p

private instance (p : ℕ) : AddCommGroup (FrobMod p) :=
  inferInstanceAs (AddCommGroup (R p))

private instance (p : ℕ) [Fact p.Prime] [CharP (R p) p] : Module (R p) (FrobMod p) :=
  (frobenius (R p) p).toAlgebra.toModule

private def ZModMod (p : ℕ) : Type := ZMod p

private instance (p : ℕ) : AddCommGroup (ZModMod p) :=
  inferInstanceAs (AddCommGroup (ZMod p))

private instance (p : ℕ) : Module (R p) (ZModMod p) :=
  (piR p).toRingHom.toAlgebra.toModule

private lemma flat_of_addEquiv {A M₁ M₂ : Type*} [CommRing A] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module A M₁] (m₂ : Module A M₂) (h : @Module.Flat A M₂ _ _ m₂)
    (f : M₁ →+ M₂) (g : M₂ →+ M₁) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f)
    (hsmul : ∀ (a : A) (x : M₁), f (a • x) = @SMul.smul A M₂ m₂.toSMul a (f x)) :
    Module.Flat A M₁ := by
  let := m₂
  let e : M₁ ≃ₗ[A] M₂ :=
    { __ := f, map_smul' := hsmul, invFun := g, left_inv := hl, right_inv := hr }
  exact Module.Flat.of_linearEquiv e

private def frobVal (p : ℕ) : FrobMod p →+ R p := AddMonoidHom.id (R p)
private def zmodMk (p : ℕ) : ZMod p →+ ZModMod p := AddMonoidHom.id (ZMod p)

private lemma R_frob_not_flat (p : ℕ) [hp : Fact p.Prime] [CharP (R p) p] :
    ¬ RingHom.Flat (frobenius (R p) p) := by
  intro hflat
  dsimp only [RingHom.Flat] at hflat
  have hmod : Module.Flat (R p) (FrobMod p) :=
    flat_of_addEquiv (frobenius (R p) p).toAlgebra.toModule hflat
      (AddMonoidHom.id (R p)) (AddMonoidHom.id (R p))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  let Ieps : Ideal (R p) := Ideal.span {eps p}
  have hinj : Function.Injective (Ieps.subtype.rTensor (FrobMod p)) :=
    (Module.Flat.iff_rTensor_injectiveₛ.mp hmod) Ieps
  let oneF : FrobMod p := (1 : R p)
  let z : Ieps ⊗[R p] FrobMod p :=
    (⟨eps p, Ideal.subset_span rfl⟩ : Ieps) ⊗ₜ[R p] oneF
  have hmap0 : Ieps.subtype.rTensor (FrobMod p) z = 0 := by
    change (eps p) ⊗ₜ[R p] oneF = 0
    have h1 : (eps p) ⊗ₜ[R p] oneF = (eps p • (1 : R p)) ⊗ₜ[R p] oneF := by
      simp
    rw [h1]
    have hsm := TensorProduct.smul_tmul (R := R p) (R' := R p) (eps p) (1 : R p) oneF
    have hact : eps p • oneF = 0 := by
      change frobenius (R p) p (eps p) * (1 : R p) = 0
      rw [frobenius_def, eps_pow_of_two_le p p hp.out.two_le, zero_mul]
    rw [hsm, hact, TensorProduct.tmul_zero]
  have hz0 : z = 0 := hinj (by simpa using hmap0)
  have hmem_pi : ∀ u : Ieps, piR p u.1 = 0 := by
    intro u
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp u.2
    have heps : piR p (eps p) = 0 := by
      change Polynomial.aeval (0 : ZMod p) Polynomial.X = 0
      simp
    rw [hr, map_mul, heps, zero_mul]
  have hmem_L1 : ∀ (r : R p) (u : Ieps), L1 p (r * u.1) = piR p r * L1 p u.1 := by
    intro r u
    have hu : u.1 = algebraMap (ZMod p) (R p) (L1 p u.1) * eps p := by
      have := R_eq_pi_add_L1 p u.1
      rwa [hmem_pi u, map_zero, zero_add] at this
    have hr_eq := R_eq_pi_add_L1 p r
    have hmul : r * u.1 = algebraMap (ZMod p) (R p) (piR p r * L1 p u.1) * eps p := by
      have he2 : eps p * (algebraMap (ZMod p) (R p) (L1 p u.1) * eps p) = 0 := by
        calc eps p * (algebraMap (ZMod p) (R p) (L1 p u.1) * eps p)
            = algebraMap (ZMod p) (R p) (L1 p u.1) * (eps p ^ 2) := by ring
          _ = 0 := by rw [eps_sq, mul_zero]
      conv_lhs => rw [hr_eq, hu]
      rw [add_mul, mul_assoc (algebraMap (ZMod p) (R p) (L1 p r)) (eps p), he2, mul_zero,
        add_zero, ← mul_assoc, ← map_mul]
    rw [hmul, show algebraMap (ZMod p) (R p) (piR p r * L1 p u.1) * eps p =
        (piR p r * L1 p u.1) • eps p from (Algebra.smul_def _ _).symm,
      map_smul, L1_eps, smul_eq_mul, mul_one]
  let B : Ieps →ₗ[R p] (FrobMod p →ₗ[R p] ZModMod p) :=
    { toFun := fun u =>
        { toFun := fun v => zmodMk p (L1 p u.1 * piR p (frobVal p v))
          map_add' := fun v1 v2 => by
            rw [map_add, map_add, mul_add, map_add]
          map_smul' := fun r v => by
            change zmodMk p (L1 p u.1 * piR p (frobenius (R p) p r * frobVal p v)) =
              zmodMk p (piR p r * (L1 p u.1 * piR p (frobVal p v)))
            rw [map_mul (piR p), frob_apply, AlgHom.commutes]
            simp [mul_left_comm] }
      map_add' := fun u1 u2 => by
        ext v
        change L1 p (u1.1 + u2.1) * piR p (frobVal p v) =
          L1 p u1.1 * piR p (frobVal p v) + L1 p u2.1 * piR p (frobVal p v)
        simp [map_add, add_mul]
      map_smul' := fun r u => by
        ext v
        change L1 p (r * u.1) * piR p (frobVal p v) = piR p r * (L1 p u.1 * piR p (frobVal p v))
        rw [hmem_L1 r u]
        ring }
  have h10 : (TensorProduct.lift B z : ZMod p) = 0 := by
    rw [hz0, map_zero]
  change L1 p (eps p) * piR p 1 = 0 at h10
  simp [L1_eps] at h10

theorem OMA.solution : type_of% @OMA.S_mo_410114.main := by
  intro p hp
  have : CharP (R p) p := R_charP p
  exact ⟨R p, inferInstance, inferInstance, R_frob_not_flat p, R_flat_over_range p⟩
