import OMAStatements.S_mo_392112

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

namespace MO392112Proof

abbrev L := Localization.Away (2 : ℤ)
abbrev B := Polynomial ℤ
abbrev C := B × L

noncomputable def inv2 : L := IsLocalization.Away.invSelf (2 : ℤ)

lemma two_mul_inv2 : (2 : L) * inv2 = 1 := by
  simpa [inv2] using IsLocalization.Away.mul_invSelf (S := L) (2 : ℤ)

lemma algebraMap_int_L_injective : Function.Injective (algebraMap ℤ L) := by
  apply IsLocalization.injective (M := Submonoid.powers (2 : ℤ)) L
  intro x hx
  rcases hx with ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (by positivity)

noncomputable def phiAlg : B →ₐ[ℤ] L := Polynomial.aeval inv2

noncomputable local instance instAlgebraBL : Algebra B L := phiAlg.toRingHom.toAlgebra

lemma isScalarTower_int_B_C : IsScalarTower ℤ B C := by
  constructor
  intro a b c
  ext
  · simp [zsmul_eq_mul, mul_assoc]
  · change phiAlg (a • b) * c.2 = a • (phiAlg b * c.2)
    rw [map_zsmul, smul_mul_assoc]

lemma phiAlg_surjective : Function.Surjective phiAlg := by
  intro x
  rcases IsLocalization.mk'_surjective (Submonoid.powers (2 : ℤ)) x with ⟨⟨a, s⟩, rfl⟩
  rcases s.2 with ⟨k, hk⟩
  refine ⟨Polynomial.C a * Polynomial.X ^ k, ?_⟩
  have hmk : IsLocalization.mk' L a s * algebraMap ℤ L (s : ℤ) = algebraMap ℤ L a :=
    IsLocalization.mk'_spec L a s
  have hs : algebraMap ℤ L (s : ℤ) = (2 : L) ^ k := by
    rw [← hk]
    simp
  rw [hs] at hmk
  calc phiAlg (Polynomial.C a * Polynomial.X ^ k)
      = algebraMap ℤ L a * inv2 ^ k := by simp [phiAlg]
    _ = IsLocalization.mk' L a s * (2 : L) ^ k * inv2 ^ k := by rw [hmk]
    _ = IsLocalization.mk' L a s * ((2 : L) * inv2) ^ k := by rw [mul_assoc, mul_pow]
    _ = IsLocalization.mk' L a s := by rw [two_mul_inv2, one_pow, mul_one]

lemma phiAlg_two_X_sub_one : phiAlg (2 * X - 1) = 0 := by
  rw [map_sub, map_mul, map_ofNat, map_one]
  simp [phiAlg, two_mul_inv2]

lemma dvd_of_phiAlg_eq_zero : ∀ n : ℕ, ∀ f : B, f.natDegree ≤ n → phiAlg f = 0 →
    (2 * X - 1) ∣ f
  | 0, f, hdeg, hphi => by
      have hf : f = Polynomial.C (f.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [hf] at hphi ⊢
      have hc : algebraMap ℤ L (f.coeff 0) = 0 := by simpa [phiAlg] using hphi
      have hc0 : f.coeff 0 = 0 := algebraMap_int_L_injective (by simpa using hc)
      simp [hc0]
  | n + 1, f, hdeg, hphi => by
      by_cases hle : f.natDegree ≤ n
      · exact dvd_of_phiAlg_eq_zero n f hle hphi
      · have h2dvd : (2 : ℤ) ∣ f.coeff (n + 1) := by
          have hsum : phiAlg f = ∑ i ∈ Finset.range (n + 2),
              algebraMap ℤ L (f.coeff i) * inv2 ^ i := by
            simpa [phiAlg, Polynomial.aeval_def] using
              Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ L) (x := inv2) (p := f)
                (n := n + 2) (Nat.lt_succ_of_le hdeg)
          have hmul : (2 : L) ^ (n + 1) * phiAlg f = 0 := by rw [hphi, mul_zero]
          rw [hsum, Finset.mul_sum] at hmul
          have hterm : ∀ i ∈ Finset.range (n + 2),
              (2 : L) ^ (n + 1) * (algebraMap ℤ L (f.coeff i) * inv2 ^ i) =
                algebraMap ℤ L (f.coeff i * 2 ^ (n + 1 - i)) := by
            intro i hi
            have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : (2 : L) ^ (n + 1) * inv2 ^ i = (2 : L) ^ (n + 1 - i) := by
              calc (2 : L) ^ (n + 1) * inv2 ^ i
                  = (2 : L) ^ (n + 1 - i + i) * inv2 ^ i := by rw [Nat.sub_add_cancel hi']
                _ = (2 : L) ^ (n + 1 - i) * ((2 : L) * inv2) ^ i := by
                    rw [pow_add, mul_assoc, mul_pow]
                _ = (2 : L) ^ (n + 1 - i) := by rw [two_mul_inv2, one_pow, mul_one]
            calc (2 : L) ^ (n + 1) * (algebraMap ℤ L (f.coeff i) * inv2 ^ i)
                = algebraMap ℤ L (f.coeff i) * ((2 : L) ^ (n + 1) * inv2 ^ i) := by ring
              _ = algebraMap ℤ L (f.coeff i) * (2 : L) ^ (n + 1 - i) := by rw [hpow]
              _ = algebraMap ℤ L (f.coeff i * 2 ^ (n + 1 - i)) := by simp
          rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul
          have hint : ∑ i ∈ Finset.range (n + 2), f.coeff i * 2 ^ (n + 1 - i) = 0 :=
            algebraMap_int_L_injective (by simpa using hmul)
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hint
          have hdiv_sum : (2 : ℤ) ∣ ∑ i ∈ Finset.range (n + 1), f.coeff i * 2 ^ (n + 1 - i) := by
            refine Finset.dvd_sum fun i hi => ?_
            have hpos : 0 < n + 1 - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
            exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) hpos.ne') _
          have heq : f.coeff (n + 1) =
              -(∑ i ∈ Finset.range (n + 1), f.coeff i * 2 ^ (n + 1 - i)) := by
            linarith
          rw [heq]
          exact dvd_neg.mpr hdiv_sum
        rcases h2dvd with ⟨c, hc⟩
        let g : B := f - Polynomial.C c * X ^ n * (2 * X - 1)
        have hphig : phiAlg g = 0 := by
          simp [g, hphi, phiAlg_two_X_sub_one]
        have hg_deg : g.natDegree ≤ n := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          have hg_eq : g = f - Polynomial.C (2 * c) * X ^ (n + 1) + Polynomial.C c * X ^ n := by
            simp only [g, map_mul, map_ofNat]
            ring
          rw [hg_eq, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
          have hne_n : k ≠ n := ne_of_gt hk
          by_cases hkn1 : k = n + 1
          · subst hkn1
            simp [hc]
          · have hgt : n + 1 < k := lt_of_le_of_ne hk (Ne.symm hkn1)
            have hf0 : f.coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
            simp [hf0, hkn1, hne_n]
        rcases dvd_of_phiAlg_eq_zero n g hg_deg hphig with ⟨q, hq⟩
        refine ⟨q + Polynomial.C c * X ^ n, ?_⟩
        have : f = g + Polynomial.C c * X ^ n * (2 * X - 1) := by simp [g]
        rw [this, hq]
        ring

lemma finitePresentation_B_L : Module.FinitePresentation B L := by
  let f : B →ₗ[B] L := Algebra.linearMap B L
  have hf_surj : Function.Surjective f := phiAlg_surjective
  have hf_ker : LinearMap.ker f = Ideal.span {(2 * X - 1 : B)} := by
    ext p
    simp only [LinearMap.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hp
      exact dvd_of_phiAlg_eq_zero p.natDegree p le_rfl hp
    · rintro ⟨q, rfl⟩
      change phiAlg ((2 * X - 1) * q) = 0
      rw [map_mul, phiAlg_two_X_sub_one, zero_mul]
  have hfg : (LinearMap.ker f).FG := by
    rw [hf_ker]
    exact Submodule.fg_span_singleton _
  exact Module.finitePresentation_of_surjective f hf_surj hfg

lemma finitePresentation_B_C : Module.FinitePresentation B C := by
  have := finitePresentation_B_L
  exact Module.FinitePresentation.prod B L

abbrev BoolFam (M N : Type) : Bool → Type
  | true => M
  | false => N

local instance instAddCommMonoidBoolFam {M N : Type} [AddCommMonoid M] [AddCommMonoid N] :
    ∀ b, AddCommMonoid (BoolFam M N b)
  | true => inferInstance
  | false => inferInstance

local instance instModuleBoolFam {R M N : Type} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] :
    ∀ b, Module R (BoolFam M N b)
  | true => inferInstance
  | false => inferInstance

local instance instFlatBoolFam {R M N : Type} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module.Flat R M] [Module.Flat R N] :
    ∀ b, Module.Flat R (BoolFam M N b)
  | true => inferInstance
  | false => inferInstance

lemma flat_prod {R M N : Type} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  have : Module.Flat R (DirectSum Bool (BoolFam M N)) := Module.Flat.directSum
  let e : (M × N) ≃ₗ[R] DirectSum Bool (BoolFam M N) :=
    { toFun := fun p => DirectSum.lof R Bool (BoolFam M N) true p.1 +
        DirectSum.lof R Bool (BoolFam M N) false p.2
      invFun := fun d => (d true, d false)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
      left_inv := fun p => by
        ext <;> simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
      right_inv := fun d => by
        ext b
        cases b <;> simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne] }
  exact Module.Flat.of_linearEquiv e

lemma flat_of_module_eq {R M : Type} [hR : CommSemiring R]
    {hA₁ hA₂ : AddCommMonoid M} {hM₁ : @Module R M hR.toSemiring hA₁}
    {hM₂ : @Module R M hR.toSemiring hA₂}
    (hadd : ∀ x y : M, @HAdd.hAdd M M M (@instHAdd M hA₁.toAdd) x y =
      @HAdd.hAdd M M M (@instHAdd M hA₂.toAdd) x y)
    (hsmul : ∀ (r : R) (x : M), @HSMul.hSMul R M M (@instHSMul R M hM₁.toSMul) r x =
      @HSMul.hSMul R M M (@instHSMul R M hM₂.toSMul) r x)
    (h : @Module.Flat R M hR hA₁ hM₁) : @Module.Flat R M hR hA₂ hM₂ :=
  @Module.Flat.of_linearEquiv R M M hR hA₁ hM₁ hA₂ hM₂ h
    (@LinearEquiv.mk R R hR.toSemiring hR.toSemiring (RingHom.id R) (RingHom.id R) _ _ M M
      hA₂ hA₁ hM₂ hM₁
      (@LinearMap.mk R R hR.toSemiring hR.toSemiring (RingHom.id R) M M hA₂ hA₁ hM₂ hM₁
        (@AddHom.mk M M hA₂.toAdd hA₁.toAdd id (fun x y => (hadd x y).symm))
        (fun r x => (hsmul r x).symm))
      id (fun _ => rfl) (fun _ => rfl))

lemma flat_int_C :
    @Module.Flat ℤ C CommRing.toCommSemiring CommRing.toCommSemiring.toAddCommMonoid
      Algebra.toModule := by
  have hB : @Module.Flat ℤ B CommRing.toCommSemiring
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule := by
    have : Module.Free ℤ B := Module.Free.of_basis (Polynomial.basisMonomials ℤ)
    have hflatB : Module.Flat ℤ B := inferInstance
    exact flat_of_module_eq (fun _ _ => rfl)
      (fun r x => by simp [Algebra.smul_def]) hflatB
  have hL : @Module.Flat ℤ L CommRing.toCommSemiring
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule :=
    IsLocalization.flat L (Submonoid.powers (2 : ℤ))
  have hprod : @Module.Flat ℤ C CommRing.toCommSemiring
      (@Prod.instAddCommMonoid B L CommRing.toCommSemiring.toAddCommMonoid
        CommRing.toCommSemiring.toAddCommMonoid)
      (@Prod.instModule ℤ B L CommRing.toCommSemiring.toSemiring
        CommRing.toCommSemiring.toAddCommMonoid CommRing.toCommSemiring.toAddCommMonoid
        Algebra.toModule Algebra.toModule) :=
    @flat_prod ℤ B L CommRing.toCommSemiring
      CommRing.toCommSemiring.toAddCommMonoid CommRing.toCommSemiring.toAddCommMonoid
      Algebra.toModule Algebra.toModule hB hL
  exact flat_of_module_eq (fun _ _ => rfl) (fun _ _ => rfl) hprod

lemma lifting_of_projective {R M N P : Type} [Semiring R]
    [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P]
    [Module.Projective R P]
    (f : M →ₗ[R] N) (g : P →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ h : P →ₗ[R] M, f.comp h = g :=
  Module.projective_lifting_property f g hf

lemma not_projective_int_C :
    ¬ @Module.Projective ℤ CommRing.toCommSemiring.toSemiring C
        CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule := by
  intro hproj
  let p : @LinearMap ℤ ℤ CommRing.toCommSemiring.toSemiring CommRing.toCommSemiring.toSemiring
      (RingHom.id ℤ) (C →₀ ℤ) C _ CommRing.toCommSemiring.toAddCommMonoid _ Algebra.toModule :=
    @Finsupp.linearCombination C C ℤ CommRing.toCommSemiring.toSemiring
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule id
  have hp_surj : Function.Surjective p := by
    intro c
    exact ⟨Finsupp.single c 1, by
      change @Finsupp.linearCombination C C ℤ CommRing.toCommSemiring.toSemiring
        CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule id (Finsupp.single c 1) = c
      simp [Algebra.smul_def]⟩
  obtain ⟨s, hs⟩ := @lifting_of_projective ℤ (C →₀ ℤ) C C CommRing.toCommSemiring.toSemiring
    _ _ CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule
    CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule hproj p
    (@LinearMap.id ℤ C CommRing.toCommSemiring.toSemiring
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule) hp_surj
  let x : C := (0, 1)
  have hx_ne : x ≠ 0 := by
    intro h0
    have h10 : (1 : L) = 0 := congrArg Prod.snd h0
    have : (1 : ℤ) = 0 := algebraMap_int_L_injective (by simpa using h10)
    omega
  have hsx_ne : s x ≠ 0 := by
    intro h0
    apply hx_ne
    have hpx : p (s x) = x := congrArg (fun f => f x) hs
    rw [h0, map_zero] at hpx
    exact hpx.symm
  obtain ⟨i, hi⟩ : ∃ i : C, s x i ≠ 0 := by
    by_contra hall
    apply hsx_ne
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  have hdvd : ∀ n : ℕ, (2 ^ n : ℤ) ∣ s x i := by
    intro n
    let y : C := (0, inv2 ^ n)
    have hxy : @HSMul.hSMul ℤ C C (@instHSMul ℤ C Algebra.toModule.toSMul) (2 ^ n : ℤ) y = x := by
      rw [@Algebra.smul_def ℤ C CommRing.toCommSemiring _ _ (2 ^ n : ℤ) y]
      apply Prod.ext
      · change algebraMap ℤ B (2 ^ n : ℤ) * 0 = 0
        simp
      · change algebraMap ℤ L (2 ^ n : ℤ) * inv2 ^ n = 1
        rw [map_pow, map_ofNat, ← mul_pow, two_mul_inv2, one_pow]
    have hsxy : s x = (2 ^ n : ℤ) • s y := by
      rw [← hxy]
      exact @LinearMap.map_smul' ℤ ℤ CommRing.toCommSemiring.toSemiring
        CommRing.toCommSemiring.toSemiring (RingHom.id ℤ) C (C →₀ ℤ)
        CommRing.toCommSemiring.toAddCommMonoid _ Algebra.toModule _ s (2 ^ n : ℤ) y
    refine ⟨s y i, ?_⟩
    have := congrArg (fun f : C →₀ ℤ => f i) hsxy
    simpa using this
  let m : ℕ := (s x i).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hi
  have h2m_dvd : 2 ^ m ∣ m := by
    have h1 : ((2 ^ m : ℕ) : ℤ) ∣ s x i := by simpa using hdvd m
    exact Int.natCast_dvd.mp h1
  have hle : 2 ^ m ≤ m := Nat.le_of_dvd hm_pos h2m_dvd
  have hlt : m < 2 ^ m := Nat.lt_two_pow_self
  omega

lemma projective_int_B :
    @Module.Projective ℤ CommRing.toCommSemiring.toSemiring B
      CommRing.toCommSemiring.toAddCommMonoid Algebra.toModule := by
  have hB : Module.Projective ℤ B := Module.Projective.of_basis (Polynomial.basisMonomials ℤ)
  convert hB

end MO392112Proof

theorem OMA.solution : type_of% @OMA.S_mo_392112.main := by
  intro hall
  let := MO392112Proof.instAlgebraBL
  have := MO392112Proof.isScalarTower_int_B_C
  have hAB : Function.Injective (algebraMap ℤ MO392112Proof.B) := Polynomial.C_injective
  have hBC : Function.Injective (algebraMap MO392112Proof.B MO392112Proof.C) := by
    intro x y h
    exact congrArg Prod.fst h
  have hprojB := MO392112Proof.projective_int_B
  have hfpBC : Module.FinitePresentation MO392112Proof.B MO392112Proof.C :=
    MO392112Proof.finitePresentation_B_C
  have hflatAC := MO392112Proof.flat_int_C
  exact MO392112Proof.not_projective_int_C
    (hall ℤ MO392112Proof.B MO392112Proof.C hAB hBC hprojB hfpBC hflatAC)
