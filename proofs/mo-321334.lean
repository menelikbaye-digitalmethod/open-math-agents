import OMAStatements.S_mo_321334
import Mathlib

namespace MO321334Disproof

/-! ### Part 1: Ambient polynomial ring `ℂ[u, v]` and primitive cube root of unity `ω` -/

private abbrev R : Type := MvPolynomial (Fin 2) ℂ

private noncomputable def u : R := MvPolynomial.X 0

private noncomputable def v : R := MvPolynomial.X 1

private noncomputable def ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma ω_sq : ω ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, sq]
    nlinarith
  · simp [ω, sq]
    ring

private lemma ω_cube : ω ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpow : ω ^ 3 = ω ^ 2 * ω := by ring
  rw [hpow, ω_sq]
  apply Complex.ext
  · simp [ω]
    nlinarith
  · simp [ω]
    ring

private lemma ω_ne_one : ω ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [ω] at this
  norm_num at this

private lemma ω_sq_ne_one : ω ^ 2 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [ω_sq] at this
  simp at this
  norm_num at this

private lemma ω_pow_eq_one_iff (n : ℕ) : ω ^ n = 1 ↔ 3 ∣ n := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hpow : ω ^ n = ω ^ (n % 3) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, ω_cube, one_pow, one_mul]
  rw [hpow, Nat.dvd_iff_mod_eq_zero]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 3
  · simp
  · simpa using ω_ne_one
  · simpa using ω_sq_ne_one

/-! ### Part 2: Degree-mod-3 automorphism `σ : ℂ[u, v] →ₐ[ℂ] ℂ[u, v]` -/

private noncomputable def σ : R →ₐ[ℂ] R :=
  MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C ω * MvPolynomial.X i)

private lemma σ_u : σ u = MvPolynomial.C ω * u := by
  simp [σ, u]

private lemma σ_v : σ v = MvPolynomial.C ω * v := by
  simp [σ, v]

private lemma σ_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    σ (MvPolynomial.monomial d c) = MvPolynomial.monomial d (ω ^ (d 0 + d 1) * c) := by
  have hprod : ∀ (g : Fin 2 → R), (d.prod fun i k => g i ^ k) = g 0 ^ d 0 * g 1 ^ d 1 := by
    intro g
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (g i)), Fin.prod_univ_two]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.monomial_eq, hprod]
  simp only [σ, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.aeval_X]
  rw [mul_pow, mul_pow]
  ring

private lemma σ_coeff (f : R) (d : Fin 2 →₀ ℕ) :
    (σ f).coeff d = ω ^ (d 0 + d 1) * f.coeff d := by
  refine MvPolynomial.induction_on' f (fun e c => ?_) (fun p q hp hq => ?_)
  · rw [σ_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

private lemma σ_eq_self_iff (f : R) :
    σ f = f ↔ ∀ d : Fin 2 →₀ ℕ, f.coeff d ≠ 0 → 3 ∣ (d 0 + d 1) := by
  constructor
  · intro hf d hd
    have h := congrArg (fun p : R => p.coeff d) hf
    rw [σ_coeff] at h
    have h1 : ω ^ (d 0 + d 1) = 1 := mul_right_cancel₀ hd (by simpa using h)
    exact (ω_pow_eq_one_iff _).mp h1
  · intro h
    ext d
    rw [σ_coeff]
    by_cases hd : f.coeff d = 0
    · simp [hd]
    · rw [(ω_pow_eq_one_iff _).mpr (h d hd), one_mul]

/-! ### Part 3: The domain `A = ℂ[u^3, v^3, u^2 v]` and the 3rd Veronese subring `B` -/

private noncomputable def ASub : Subalgebra ℂ R :=
  Algebra.adjoin ℂ ({u ^ 3, v ^ 3, u ^ 2 * v} : Set R)

private def A : Type := ↥ASub

private noncomputable instance instCommRingA : CommRing A :=
  inferInstanceAs (CommRing ↥ASub)

private instance instIsDomainA : IsDomain A :=
  inferInstanceAs (IsDomain ↥ASub)

private noncomputable instance instAlgebraA : Algebra ℂ A :=
  inferInstanceAs (Algebra ℂ ↥ASub)

private noncomputable def valA : A →ₐ[ℂ] R := ASub.val

private def mkA (x : R) (hx : x ∈ ASub) : A := ⟨x, hx⟩

private lemma valA_mkA (x : R) (hx : x ∈ ASub) : valA (mkA x hx) = x := rfl

private lemma valA_mem (a : A) : valA a ∈ ASub := a.2

private lemma valA_injective : Function.Injective valA := Subtype.val_injective

private noncomputable def BSub : Subalgebra ℂ R where
  carrier := {f : R | σ f = f}
  mul_mem' {a b} ha hb := by change σ (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one σ
  add_mem' {a b} ha hb := by change σ (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  algebraMap_mem' c := by change σ (algebraMap ℂ R c) = algebraMap ℂ R c; exact AlgHom.commutes σ c

private def B : Type := ↥BSub

private noncomputable instance instCommRingB : CommRing B :=
  inferInstanceAs (CommRing ↥BSub)

private noncomputable instance instAlgebraB : Algebra ℂ B :=
  inferInstanceAs (Algebra ℂ ↥BSub)

private noncomputable def valB : B →ₐ[ℂ] R := BSub.val

private def mkB (x : R) (hx : σ x = x) : B := ⟨x, hx⟩

private lemma valB_mkB (x : R) (hx : σ x = x) : valB (mkB x hx) = x := rfl

private lemma valB_σ (b : B) : σ (valB b) = valB b := b.2

private lemma valB_injective : Function.Injective valB := Subtype.val_injective

private lemma u3_mem_A : u ^ 3 ∈ ASub := Algebra.subset_adjoin (by simp)
private lemma v3_mem_A : v ^ 3 ∈ ASub := Algebra.subset_adjoin (by simp)
private lemma u2v_mem_A : u ^ 2 * v ∈ ASub := Algebra.subset_adjoin (by simp)

private lemma σ_u3 : σ (u ^ 3) = u ^ 3 := by
  rw [map_pow, σ_u, mul_pow, ← map_pow, ω_cube, map_one, one_mul]

private lemma σ_v3 : σ (v ^ 3) = v ^ 3 := by
  rw [map_pow, σ_v, mul_pow, ← map_pow, ω_cube, map_one, one_mul]

private lemma σ_u2v : σ (u ^ 2 * v) = u ^ 2 * v := by
  rw [map_mul, map_pow, σ_u, σ_v, mul_pow, ← map_pow]
  calc
    MvPolynomial.C (ω ^ 2) * u ^ 2 * (MvPolynomial.C ω * v)
        = MvPolynomial.C (ω ^ 3) * (u ^ 2 * v) := by
          rw [show ω ^ 3 = ω ^ 2 * ω by ring, map_mul]; ring
    _ = u ^ 2 * v := by rw [ω_cube, map_one, one_mul]

private lemma σ_uv2 : σ (u * v ^ 2) = u * v ^ 2 := by
  rw [map_mul, map_pow, σ_u, σ_v, mul_pow, ← map_pow]
  calc
    MvPolynomial.C ω * u * (MvPolynomial.C (ω ^ 2) * v ^ 2)
        = MvPolynomial.C (ω ^ 3) * (u * v ^ 2) := by
          rw [show ω ^ 3 = ω * ω ^ 2 by ring, map_mul]; ring
    _ = u * v ^ 2 := by rw [ω_cube, map_one, one_mul]

private lemma A_le_B : ASub ≤ BSub := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl)
  · exact σ_u3
  · exact σ_v3
  · exact σ_u2v

private noncomputable def ιAB : A →ₐ[ℂ] B := Subalgebra.inclusion A_le_B

private lemma valB_ιAB (a : A) : valB (ιAB a) = valA a := rfl

private lemma finiteTypeA : Algebra.FiniteType ℂ A := by
  have h : Algebra.FiniteType ℂ ASub :=
    Algebra.FiniteType.adjoin_of_finite (Set.toFinite ({u ^ 3, v ^ 3, u ^ 2 * v} : Set R))
  exact h

/-! ### Part 4: Decomposition of `B` over `A` and identification with `integralClosure A (FractionRing A)` -/

private lemma monomial_eq_pow_uv (d : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c = MvPolynomial.C c * u ^ d 0 * v ^ d 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp [u, v, mul_assoc]

private lemma monomial_decompose (d : Fin 2 →₀ ℕ) (c : ℂ) (hd : 3 ∣ (d 0 + d 1)) :
    ∃ a₁ a₂ : A, MvPolynomial.monomial d c = valA a₁ + valA a₂ * (u * v ^ 2) := by
  rw [monomial_eq_pow_uv]
  set k : ℕ := d 0 / 3
  set l : ℕ := d 1 / 3
  have h0 : d 0 = 3 * k + d 0 % 3 := (Nat.div_add_mod (d 0) 3).symm
  have h1 : d 1 = 3 * l + d 1 % 3 := (Nat.div_add_mod (d 1) 3).symm
  have hmod : d 0 % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h1lt : d 1 % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hsum : (d 0 % 3 + d 1 % 3) % 3 = 0 := by omega
  have hpA : MvPolynomial.C c * (u ^ 3) ^ k * (v ^ 3) ^ l ∈ ASub :=
    ASub.mul_mem (ASub.mul_mem (ASub.algebraMap_mem c) (ASub.pow_mem u3_mem_A k))
      (ASub.pow_mem v3_mem_A l)
  interval_cases hm0 : d 0 % 3
  · have hm1 : d 1 % 3 = 0 := by omega
    refine ⟨mkA (MvPolynomial.C c * (u ^ 3) ^ k * (v ^ 3) ^ l) hpA, 0, ?_⟩
    rw [valA_mkA, map_zero valA, zero_mul, add_zero, h0, h1, hm1]
    simp only [add_zero, pow_mul]
  · have hm1 : d 1 % 3 = 2 := by omega
    refine ⟨0, mkA (MvPolynomial.C c * (u ^ 3) ^ k * (v ^ 3) ^ l) hpA, ?_⟩
    rw [valA_mkA, map_zero valA, zero_add, h0, h1, hm1]
    simp only [pow_add, pow_one, pow_mul]
    ring
  · have hm1 : d 1 % 3 = 1 := by omega
    have hmem : MvPolynomial.C c * (u ^ 3) ^ k * (v ^ 3) ^ l * (u ^ 2 * v) ∈ ASub :=
      ASub.mul_mem hpA u2v_mem_A
    refine ⟨mkA _ hmem, 0, ?_⟩
    rw [valA_mkA, map_zero valA, zero_mul, add_zero, h0, h1, hm1]
    simp only [pow_add, pow_one, pow_mul]
    ring

private lemma B_decompose (b : B) : ∃ a₁ a₂ : A, valB b = valA a₁ + valA a₂ * (u * v ^ 2) := by
  classical
  have hdvd : ∀ d ∈ (valB b).support, 3 ∣ (d 0 + d 1) := by
    intro d hd
    exact (σ_eq_self_iff (valB b)).mp (valB_σ b) d (MvPolynomial.mem_support_iff.mp hd)
  have hsum : valB b = ∑ d ∈ (valB b).support, MvPolynomial.monomial d ((valB b).coeff d) :=
    (valB b).as_sum
  suffices ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, 3 ∣ (d 0 + d 1)) →
      ∃ a₁ a₂ : A,
        (∑ d ∈ s, MvPolynomial.monomial d ((valB b).coeff d)) = valA a₁ + valA a₂ * (u * v ^ 2) by
    rcases this (valB b).support hdvd with ⟨a₁, a₂, h⟩
    exact ⟨a₁, a₂, hsum.trans h⟩
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨0, 0, by simp⟩
  · intro d s hds ih hs
    rw [Finset.sum_insert hds]
    rcases monomial_decompose d ((valB b).coeff d) (hs d (Finset.mem_insert_self d s)) with
      ⟨x₁, x₂, hx⟩
    rcases ih (fun e he => hs e (Finset.mem_insert_of_mem he)) with ⟨y₁, y₂, hy⟩
    refine ⟨x₁ + y₁, x₂ + y₂, ?_⟩
    rw [hx, hy, map_add, map_add]
    ring

private lemma u2v_mul_mem_A (b : B) : (u ^ 2 * v) * valB b ∈ ASub := by
  rcases B_decompose b with ⟨a₁, a₂, hb⟩
  rw [hb]
  have h1 : (u ^ 2 * v) * (valA a₁ + valA a₂ * (u * v ^ 2)) =
      (u ^ 2 * v) * valA a₁ + valA a₂ * (u ^ 3 * v ^ 3) := by ring
  rw [h1]
  exact ASub.add_mem (ASub.mul_mem u2v_mem_A (valA_mem a₁))
    (ASub.mul_mem (valA_mem a₂) (ASub.mul_mem u3_mem_A v3_mem_A))

private noncomputable def u3A : A := mkA (u ^ 3) u3_mem_A
private noncomputable def v3A : A := mkA (v ^ 3) v3_mem_A
private noncomputable def u2vA : A := mkA (u ^ 2 * v) u2v_mem_A
private noncomputable def uv2B : B := mkB (u * v ^ 2) σ_uv2

private lemma u2vA_ne_zero : u2vA ≠ 0 := by
  intro h
  have h0 : u ^ 2 * v = 0 := by simpa [u2vA, valA_mkA] using congrArg valA h
  have hu : u ≠ 0 := MvPolynomial.X_ne_zero 0
  have hv : v ≠ 0 := MvPolynomial.X_ne_zero 1
  exact mul_ne_zero (pow_ne_zero 2 hu) hv h0

private noncomputable def fAR : A →ₐ[ℂ] FractionRing R :=
  (IsScalarTower.toAlgHom ℂ R (FractionRing R)).comp valA

private noncomputable def jFrac : FractionRing A →ₐ[ℂ] FractionRing R :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors A) (S := FractionRing A) (f := fAR) (by
    intro s
    refine isUnit_iff_ne_zero.mpr ?_
    have hs : (s : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    have hs' : valA (s : A) ≠ 0 := fun h => hs (valA_injective (by simpa using h))
    intro h0
    have h1 : algebraMap R (FractionRing R) (valA (s : A)) = 0 := by simpa [fAR] using h0
    exact hs' (IsFractionRing.injective R (FractionRing R) (by simpa using h1)))

private lemma jFrac_algebraMap (a : A) :
    jFrac (algebraMap A (FractionRing A) a) = algebraMap R (FractionRing R) (valA a) := by
  simp [jFrac, fAR]

private lemma jFrac_injective : Function.Injective jFrac :=
  jFrac.toRingHom.injective

private noncomputable def ψFun (b : B) : FractionRing A :=
  algebraMap A (FractionRing A) (mkA ((u ^ 2 * v) * valB b) (u2v_mul_mem_A b)) /
    algebraMap A (FractionRing A) u2vA

private lemma jFrac_ψFun (b : B) :
    jFrac (ψFun b) = algebraMap R (FractionRing R) (valB b) := by
  have hu2v : algebraMap R (FractionRing R) (u ^ 2 * v) ≠ 0 := by
    intro h
    have h0 : u ^ 2 * v = 0 := IsFractionRing.injective R (FractionRing R) (by simpa using h)
    exact u2vA_ne_zero (valA_injective (by rw [u2vA, valA_mkA, map_zero]; exact h0))
  rw [ψFun, map_div₀, jFrac_algebraMap, jFrac_algebraMap, valA_mkA, u2vA, valA_mkA, map_mul]
  exact mul_div_cancel_left₀ _ hu2v

private noncomputable def ψ : B →ₐ[ℂ] FractionRing A where
  toFun := ψFun
  map_one' := jFrac_injective (by rw [jFrac_ψFun, map_one, map_one, map_one])
  map_mul' x y := jFrac_injective (by
    rw [jFrac_ψFun, map_mul, map_mul, map_mul, jFrac_ψFun, jFrac_ψFun])
  map_zero' := jFrac_injective (by rw [jFrac_ψFun, map_zero, map_zero, map_zero])
  map_add' x y := jFrac_injective (by
    rw [jFrac_ψFun, map_add, map_add, map_add, jFrac_ψFun, jFrac_ψFun])
  commutes' c := jFrac_injective (by
    rw [jFrac_ψFun, AlgHom.commutes, AlgHom.commutes]
    rfl)

private lemma ψ_ιAB (a : A) : ψ (ιAB a) = algebraMap A (FractionRing A) a :=
  jFrac_injective (by rw [show ψ (ιAB a) = ψFun (ιAB a) from rfl, jFrac_ψFun, jFrac_algebraMap, valB_ιAB])

private lemma ψ_uv2_integral : IsIntegral A (ψ uv2B) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (u2vA * v3A), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    apply jFrac_injective
    rw [map_sub, map_pow, map_zero, show ψ uv2B = ψFun uv2B from rfl,
      jFrac_ψFun, jFrac_algebraMap, uv2B, valB_mkB, map_mul valA, u2vA, v3A, valA_mkA, valA_mkA,
      ← map_pow, ← map_sub]
    have h0 : (u * v ^ 2) ^ 2 - (u ^ 2 * v) * v ^ 3 = 0 := by ring
    rw [h0, map_zero]

private lemma ψ_mem_integralClosure (b : B) :
    ψ b ∈ integralClosure A (FractionRing A) := by
  rcases B_decompose b with ⟨a₁, a₂, hb⟩
  have hψ : ψ b = algebraMap A (FractionRing A) a₁ +
      algebraMap A (FractionRing A) a₂ * ψ uv2B := by
    apply jFrac_injective
    rw [map_add, map_mul, show ψ b = ψFun b from rfl, jFrac_ψFun,
      show ψ uv2B = ψFun uv2B from rfl, jFrac_ψFun, uv2B, valB_mkB,
      jFrac_algebraMap, jFrac_algebraMap, hb, map_add, map_mul]
  rw [hψ]
  exact IsIntegral.add isIntegral_algebraMap (IsIntegral.mul isIntegral_algebraMap ψ_uv2_integral)

private lemma ψ_surjective_integralClosure :
    ∀ x : integralClosure A (FractionRing A), ∃ b : B, ψ b = x.1 := by
  intro ⟨x, hx⟩
  have hjx : IsIntegral R (jFrac x) := by
    rcases hx with ⟨p, hpm, hp0⟩
    refine ⟨p.map valA.toRingHom, hpm.map valA.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap R (FractionRing R)).comp valA.toRingHom =
        jFrac.toRingHom.comp (algebraMap A (FractionRing A)) := by
      ext a
      exact (jFrac_algebraMap a).symm
    have hev := Polynomial.hom_eval₂ p (algebraMap A (FractionRing A)) jFrac.toRingHom x
    rw [hp0, map_zero] at hev
    rw [hcomp]
    exact hev.symm
  rcases IsIntegrallyClosed.isIntegral_iff.mp hjx with ⟨f, hf⟩
  rcases IsFractionRing.div_surjective (A := A) x with ⟨p, q, hq0, hpq⟩
  have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq0
  have hmul_frac : algebraMap R (FractionRing R) (f * valA q) =
      algebraMap R (FractionRing R) (valA p) := by
    rw [map_mul, hf, ← jFrac_algebraMap q, ← map_mul, ← hpq]
    have hq_unit : algebraMap A (FractionRing A) q ≠ 0 := by
      intro h0
      exact hq_ne (IsFractionRing.injective A (FractionRing A) (by simpa using h0))
    rw [div_mul_cancel₀ _ hq_unit, jFrac_algebraMap]
  have hmul : f * valA q = valA p := IsFractionRing.injective R (FractionRing R) hmul_frac
  have hσq : σ (valA q) = valA q := A_le_B (valA_mem q)
  have hσp : σ (valA p) = valA p := A_le_B (valA_mem p)
  have hσmul : σ f * valA q = f * valA q := by
    calc
      σ f * valA q = σ f * σ (valA q) := by rw [hσq]
      _ = σ (f * valA q) := (map_mul σ f (valA q)).symm
      _ = σ (valA p) := by rw [hmul]
      _ = valA p := hσp
      _ = f * valA q := hmul.symm
  have hq1_ne : valA q ≠ 0 := fun h => hq_ne (valA_injective (by simpa using h))
  have hfB : σ f = f := mul_right_cancel₀ hq1_ne hσmul
  refine ⟨mkB f hfB, jFrac_injective ?_⟩
  rw [show ψ (mkB f hfB) = ψFun (mkB f hfB) from rfl, jFrac_ψFun, valB_mkB]
  exact hf

private noncomputable def eNorm : B ≃ₐ[ℂ] integralClosure A (FractionRing A) :=
  AlgEquiv.ofBijective
    { toFun := fun b => ⟨ψ b, ψ_mem_integralClosure b⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x y)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y => Subtype.ext (map_add ψ x y)
      commutes' := fun c => Subtype.ext (AlgHom.commutes ψ c) }
    ⟨fun b₁ b₂ h => valB_injective (IsFractionRing.injective R (FractionRing R) (by
        have h' : ψ b₁ = ψ b₂ := congrArg Subtype.val h
        have h'' := congrArg jFrac h'
        simpa [ψ, jFrac_ψFun] using h'')),
     fun x => by
        rcases ψ_surjective_integralClosure x with ⟨b, hb⟩
        exact ⟨b, Subtype.ext hb⟩⟩

private lemma eNorm_ιAB (a : A) :
    eNorm (ιAB a) = algebraMap A (integralClosure A (FractionRing A)) a :=
  Subtype.ext (ψ_ιAB a)

/-! ### Part 5: Maximal ideals `m` of `A` and `m'` of `integralClosure A (FractionRing A)` -/

private noncomputable def eval0 : R →ₐ[ℂ] ℂ := MvPolynomial.aeval (0 : Fin 2 → ℂ)

private lemma eval0_eq_coeff_zero (f : R) : eval0 f = f.coeff 0 := by
  refine MvPolynomial.induction_on' f (fun d c => ?_) (fun p q hp hq => ?_)
  · rw [eval0, MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : d = 0
    · subst hd
      simp
    · rw [if_neg hd]
      have hex : ∃ i : Fin 2, d i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd (Finsupp.ext hall)
      rcases hex with ⟨i, hi⟩
      rw [Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
      simp only [Pi.zero_apply]
      have hzero : (∏ j : Fin 2, (0 : ℂ) ^ d j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hzero, mul_zero]
  · rw [map_add, MvPolynomial.coeff_add, hp, hq]

private noncomputable def φA : A →ₐ[ℂ] ℂ := eval0.comp valA
private noncomputable def φB : B →ₐ[ℂ] ℂ := eval0.comp valB
private noncomputable def φN : integralClosure A (FractionRing A) →ₐ[ℂ] ℂ :=
  φB.comp eNorm.symm.toAlgHom

private noncomputable def m : Ideal A := RingHom.ker φA.toRingHom
private noncomputable def mB : Ideal B := RingHom.ker φB.toRingHom
private noncomputable def m' : Ideal (integralClosure A (FractionRing A)) :=
  RingHom.ker φN.toRingHom

private lemma φA_surjective : Function.Surjective φA :=
  fun c => ⟨algebraMap ℂ A c, AlgHom.commutes φA c⟩

private lemma φN_surjective : Function.Surjective φN :=
  fun c => ⟨algebraMap ℂ _ c, AlgHom.commutes φN c⟩

private lemma maximal_m : m.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φA.toRingHom φA_surjective

private lemma maximal_m' : m'.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φN.toRingHom φN_surjective

private lemma liesOver_m' : m'.LiesOver m := by
  refine ⟨?_⟩
  ext a
  change φA a = 0 ↔ φN (algebraMap A (integralClosure A (FractionRing A)) a) = 0
  rw [← eNorm_ιAB a]
  change φA a = 0 ↔ φB (eNorm.symm (eNorm (ιAB a))) = 0
  rw [eNorm.symm_apply_apply]
  change eval0 (valA a) = 0 ↔ eval0 (valB (ιAB a)) = 0
  rw [valB_ιAB]

/-! ### Part 6: Upper bound `Module.finrank ℂ m.Cotangent ≤ 3` -/

private lemma sub_algebraMap_mem_m (a : A) : a - algebraMap ℂ A (φA a) ∈ m := by
  change φA (a - algebraMap ℂ A (φA a)) = 0
  simp [map_sub, AlgHom.commutes]

private lemma φA_u3 : φA u3A = 0 := by
  change eval0 (valA u3A) = 0
  rw [u3A, valA_mkA]
  simp [eval0, u]

private lemma φA_v3 : φA v3A = 0 := by
  change eval0 (valA v3A) = 0
  rw [v3A, valA_mkA]
  simp [eval0, v]

private lemma φA_u2v : φA u2vA = 0 := by
  change eval0 (valA u2vA) = 0
  rw [u2vA, valA_mkA]
  simp [eval0, u, v]

private noncomputable def g0 : m := ⟨u3A, φA_u3⟩
private noncomputable def g1 : m := ⟨v3A, φA_v3⟩
private noncomputable def g2 : m := ⟨u2vA, φA_u2v⟩

private noncomputable def spanMap : (Fin 3 → ℂ) →ₗ[ℂ] m.Cotangent where
  toFun c :=
    c 0 • m.toCotangent g0 + c 1 • m.toCotangent g1 + c 2 • m.toCotangent g2
  map_add' c d := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private lemma spanMap_surjective : Function.Surjective spanMap := by
  have hmain : ∀ (x : R) (hx : x ∈ ASub),
      m.toCotangent ⟨mkA x hx - algebraMap ℂ A (φA (mkA x hx)),
        sub_algebraMap_mem_m (mkA x hx)⟩ ∈ LinearMap.range spanMap := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · refine ⟨Pi.single 0 1, ?_⟩
        simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          one_smul, zero_smul, add_zero]
        congr 1
        apply Subtype.ext
        change u3A = u3A - algebraMap ℂ A (φA u3A)
        rw [φA_u3, map_zero, sub_zero]
      · refine ⟨Pi.single 1 1, ?_⟩
        simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          one_smul, zero_smul, zero_add, add_zero]
        congr 1
        apply Subtype.ext
        change v3A = v3A - algebraMap ℂ A (φA v3A)
        rw [φA_v3, map_zero, sub_zero]
      · refine ⟨Pi.single 2 1, ?_⟩
        simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          one_smul, zero_smul, zero_add]
        congr 1
        apply Subtype.ext
        change u2vA = u2vA - algebraMap ℂ A (φA u2vA)
        rw [φA_u2v, map_zero, sub_zero]
    · intro c
      have heqC : mkA (algebraMap ℂ R c) (ASub.algebraMap_mem c) = algebraMap ℂ A c :=
        valA_injective (by rw [valA_mkA, AlgHom.commutes])
      have h0 : mkA (algebraMap ℂ R c) (ASub.algebraMap_mem c) -
          algebraMap ℂ A (φA (mkA (algebraMap ℂ R c) (ASub.algebraMap_mem c))) = 0 := by
        rw [heqC, AlgHom.commutes]
        simp
      have hm0 : (⟨mkA (algebraMap ℂ R c) (ASub.algebraMap_mem c) -
          algebraMap ℂ A (φA (mkA (algebraMap ℂ R c) (ASub.algebraMap_mem c))),
          sub_algebraMap_mem_m _⟩ : m) = 0 := Subtype.ext h0
      rw [hm0, map_zero]
      exact Submodule.zero_mem _
    · intro y z hy hz ihy ihz
      set a : A := mkA y hy
      set b : A := mkA z hz
      have hadd_eq : mkA (y + z) (ASub.add_mem hy hz) = a + b :=
        valA_injective (by rw [valA_mkA, map_add]; rfl)
      have hsub : (⟨a + b - algebraMap ℂ A (φA (a + b)), sub_algebraMap_mem_m (a + b)⟩ : m) =
        ⟨a - algebraMap ℂ A (φA a), sub_algebraMap_mem_m a⟩ +
        ⟨b - algebraMap ℂ A (φA b), sub_algebraMap_mem_m b⟩ := by
        apply Subtype.ext
        change a + b - algebraMap ℂ A (φA (a + b)) =
          (a - algebraMap ℂ A (φA a)) + (b - algebraMap ℂ A (φA b))
        rw [map_add, map_add]
        ring
      have hsub' : (⟨mkA (y + z) (ASub.add_mem hy hz) -
          algebraMap ℂ A (φA (mkA (y + z) (ASub.add_mem hy hz))),
          sub_algebraMap_mem_m _⟩ : m) =
        ⟨a + b - algebraMap ℂ A (φA (a + b)), sub_algebraMap_mem_m (a + b)⟩ :=
        Subtype.ext (by rw [hadd_eq])
      rw [hsub', hsub, map_add]
      exact Submodule.add_mem _ ihy ihz
    · intro y z hy hz ihy ihz
      set a : A := mkA y hy
      set b : A := mkA z hz
      set ma : m := ⟨a - algebraMap ℂ A (φA a), sub_algebraMap_mem_m a⟩
      set mb : m := ⟨b - algebraMap ℂ A (φA b), sub_algebraMap_mem_m b⟩
      set prod_m : m := ⟨ma.1 * mb.1, m.mul_mem_left ma.1 mb.2⟩
      have hmul_eq : mkA (y * z) (ASub.mul_mem hy hz) = a * b :=
        valA_injective (by rw [valA_mkA, map_mul]; rfl)
      have hprod_zero : m.toCotangent prod_m = 0 := by
        rw [Ideal.toCotangent_eq_zero, sq]
        exact Ideal.mul_mem_mul ma.2 mb.2
      have hid : (⟨a * b - algebraMap ℂ A (φA (a * b)), sub_algebraMap_mem_m (a * b)⟩ : m) =
          prod_m + (φA b) • ma + (φA a) • mb := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
          prod_m, ma, mb]
        ring
      have hid' : (⟨mkA (y * z) (ASub.mul_mem hy hz) -
          algebraMap ℂ A (φA (mkA (y * z) (ASub.mul_mem hy hz))),
          sub_algebraMap_mem_m _⟩ : m) =
        ⟨a * b - algebraMap ℂ A (φA (a * b)), sub_algebraMap_mem_m (a * b)⟩ :=
        Subtype.ext (by rw [hmul_eq])
      rw [hid', hid, map_add, map_add, hprod_zero, zero_add,
        LinearMap.map_smul_of_tower m.toCotangent (φA b) ma,
        LinearMap.map_smul_of_tower m.toCotangent (φA a) mb]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ ihy)
        (Submodule.smul_mem _ _ ihz)
  intro w
  rcases Ideal.toCotangent_surjective m w with ⟨⟨a, ha⟩, rfl⟩
  have hφ : φA a = 0 := ha
  have hmk : mkA (valA a) (valA_mem a) = a := valA_injective rfl
  have heq : (⟨a, ha⟩ : m) =
      ⟨mkA (valA a) (valA_mem a) - algebraMap ℂ A (φA (mkA (valA a) (valA_mem a))),
        sub_algebraMap_mem_m _⟩ := by
    apply Subtype.ext
    change a = mkA (valA a) (valA_mem a) - algebraMap ℂ A (φA (mkA (valA a) (valA_mem a)))
    rw [hmk, hφ, map_zero, sub_zero]
  rw [heq]
  exact hmain (valA a) (valA_mem a)

private lemma finrank_m_le_three : Module.finrank ℂ m.Cotangent ≤ 3 := by
  have h := LinearMap.finrank_le_finrank_of_surjective spanMap_surjective
  simpa [Module.finrank_pi] using h

/-! ### Part 7: Exact computation `Module.finrank ℂ m'.Cotangent = 4` -/

private noncomputable def deg3 (i : Fin 4) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then 3 - i.1 else i.1)

private lemma deg3_apply_zero (i : Fin 4) : deg3 i 0 = 3 - i.1 := by
  simp [deg3]

private lemma deg3_apply_one (i : Fin 4) : deg3 i 1 = i.1 := by
  simp [deg3]

private lemma deg3_sum (i : Fin 4) : deg3 i 0 + deg3 i 1 = 3 := by
  rw [deg3_apply_zero, deg3_apply_one]
  omega

private lemma deg3_injective : Function.Injective deg3 := by
  intro i j h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  rw [deg3_apply_one, deg3_apply_one] at h1
  exact Fin.ext h1

private lemma eq_deg3_of_sum_eq_three (d : Fin 2 →₀ ℕ) (h : d 0 + d 1 = 3) :
    ∃ i : Fin 4, d = deg3 i := by
  refine ⟨⟨d 1, by omega⟩, ?_⟩
  ext j
  fin_cases j
  · simp [deg3]
    omega
  · simp [deg3]

private lemma mB_coeff_zero_eq_zero (b : B) (hb : b ∈ mB) : (valB b).coeff 0 = 0 := by
  rw [← eval0_eq_coeff_zero]
  exact hb

private lemma mB_deg_ge_three (b : B) (hb : b ∈ mB) (d : Fin 2 →₀ ℕ) (hd : (valB b).coeff d ≠ 0) :
    3 ≤ d 0 + d 1 := by
  have hdvd : 3 ∣ (d 0 + d 1) := (σ_eq_self_iff (valB b)).mp (valB_σ b) d hd
  have hne : d ≠ 0 := by
    intro h0
    subst h0
    exact hd (mB_coeff_zero_eq_zero b hb)
  have hpos : 0 < d 0 + d 1 := by
    by_contra hle
    have h0 : d 0 = 0 ∧ d 1 = 0 := by omega
    apply hne
    ext j
    fin_cases j <;> simp [h0]
  omega

private lemma mB_sq_coeff_deg3_eq_zero (z : B) (hz : z ∈ mB ^ 2) (i : Fin 4) :
    (valB z).coeff (deg3 i) = 0 := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [map_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨d₁, d₂⟩ hmem
    have hadd : d₁ + d₂ = deg3 i := by simpa using hmem
    by_cases h1 : (valB x).coeff d₁ = 0
    · simp [h1]
    · by_cases h2 : (valB y).coeff d₂ = 0
      · simp [h2]
      · exfalso
        have hg1 := mB_deg_ge_three x hx d₁ h1
        have hg2 := mB_deg_ge_three y hy d₂ h2
        have hsum : (d₁ + d₂) 0 + (d₁ + d₂) 1 = 3 := by rw [hadd]; exact deg3_sum i
        simp only [Finsupp.add_apply] at hsum
        omega
  · intro x y hx hy
    rw [map_add, MvPolynomial.coeff_add, hx, hy, add_zero]

private lemma monomial_mem_mB_sq (d : Fin 2 →₀ ℕ) (c : ℂ) (hdvd : 3 ∣ (d 0 + d 1))
    (hge : 6 ≤ d 0 + d 1) :
    ∃ z : B, valB z = MvPolynomial.monomial d c ∧ z ∈ mB ^ 2 := by
  let a1 : ℕ := min (d 0) 3
  let b1 : ℕ := 3 - a1
  let d1 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then a1 else b1)
  let d2 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun j => if j = 0 then d 0 - a1 else d 1 - b1)
  have hd1_sum : d1 0 + d1 1 = 3 := by simp [d1, a1, b1]
  have hd2_sum : d2 0 + d2 1 = d 0 + d 1 - 3 := by simp [d2, a1, b1]; omega
  have hd12 : d1 + d2 = d := by
    ext j
    fin_cases j
    · simp [d1, d2, a1]
    · simp [d1, d2, a1, b1]; omega
  have hd1B : σ (MvPolynomial.monomial d1 c) = MvPolynomial.monomial d1 c := by
    rw [σ_monomial, hd1_sum, ω_cube, one_mul]
  have hd2B : σ (MvPolynomial.monomial d2 1) = MvPolynomial.monomial d2 1 := by
    rw [σ_monomial, (ω_pow_eq_one_iff _).mpr (by omega), one_mul]
  have hd1_ne : d1 ≠ 0 := by
    intro h0
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0 + f 1) h0
    simp at this
    omega
  have hd2_ne : d2 ≠ 0 := by
    intro h0
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0 + f 1) h0
    simp at this
    omega
  let x : B := mkB (MvPolynomial.monomial d1 c) hd1B
  let y : B := mkB (MvPolynomial.monomial d2 1) hd2B
  have hx : x ∈ mB := by
    change eval0 (valB x) = 0
    rw [eval0_eq_coeff_zero, valB_mkB, MvPolynomial.coeff_monomial, if_neg hd1_ne]
  have hy : y ∈ mB := by
    change eval0 (valB y) = 0
    rw [eval0_eq_coeff_zero, valB_mkB, MvPolynomial.coeff_monomial, if_neg hd2_ne]
  refine ⟨x * y, ?_, by rw [sq]; exact Ideal.mul_mem_mul hx hy⟩
  rw [map_mul, valB_mkB, valB_mkB, MvPolynomial.monomial_mul, mul_one, hd12]

private lemma mem_mB_sq_of_deg3_zero (z : B) (hz : z ∈ mB)
    (hdeg3 : ∀ i : Fin 4, (valB z).coeff (deg3 i) = 0) : z ∈ mB ^ 2 := by
  classical
  have hsupp : ∀ d ∈ (valB z).support, 3 ∣ (d 0 + d 1) ∧ 6 ≤ d 0 + d 1 := by
    intro d hd
    have hne : (valB z).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdvd : 3 ∣ (d 0 + d 1) := (σ_eq_self_iff (valB z)).mp (valB_σ z) d hne
    have hge3 : 3 ≤ d 0 + d 1 := mB_deg_ge_three z hz d hne
    have hne3 : d 0 + d 1 ≠ 3 := by
      intro h3
      rcases eq_deg3_of_sum_eq_three d h3 with ⟨i, rfl⟩
      exact hne (hdeg3 i)
    exact ⟨hdvd, by omega⟩
  have hsum_mem : ∀ s : Finset (Fin 2 →₀ ℕ),
      (∀ d ∈ s, 3 ∣ (d 0 + d 1) ∧ 6 ≤ d 0 + d 1) →
      ∃ w : B, valB w = ∑ d ∈ s, MvPolynomial.monomial d ((valB z).coeff d) ∧ w ∈ mB ^ 2 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      exact ⟨0, by simp, (mB ^ 2).zero_mem⟩
    · intro d s hds ih hs
      rcases hs d (Finset.mem_insert_self d s) with ⟨hdvd, hge⟩
      rcases monomial_mem_mB_sq d ((valB z).coeff d) hdvd hge with ⟨w₁, hw₁, hw₁m⟩
      rcases ih (fun e he => hs e (Finset.mem_insert_of_mem he)) with ⟨w₂, hw₂, hw₂m⟩
      refine ⟨w₁ + w₂, ?_, (mB ^ 2).add_mem hw₁m hw₂m⟩
      rw [Finset.sum_insert hds, ← hw₁, ← hw₂, map_add]
  rcases hsum_mem (valB z).support hsupp with ⟨w, hw, hwm⟩
  have hzw : z = w := valB_injective ((valB z).as_sum.trans hw.symm)
  rwa [hzw]

private lemma eNorm_symm_mem_mB_iff (x : integralClosure A (FractionRing A)) :
    eNorm.symm x ∈ mB ↔ x ∈ m' := Iff.rfl

private lemma eNorm_symm_mem_mB_sq_iff (x : integralClosure A (FractionRing A)) :
    eNorm.symm x ∈ mB ^ 2 ↔ x ∈ m' ^ 2 := by
  have hmap : Ideal.map eNorm.symm.toRingHom m' = mB := by
    ext b
    constructor
    · intro hb
      rw [Ideal.mem_map_iff_of_surjective eNorm.symm.toRingHom eNorm.symm.surjective] at hb
      rcases hb with ⟨y, hy, rfl⟩
      exact hy
    · intro hb
      rw [Ideal.mem_map_iff_of_surjective eNorm.symm.toRingHom eNorm.symm.surjective]
      refine ⟨eNorm b, ?_, eNorm.symm_apply_apply b⟩
      rw [← eNorm_symm_mem_mB_iff, eNorm.symm_apply_apply]
      exact hb
  have hmap2 : Ideal.map eNorm.symm.toRingHom (m' ^ 2) = mB ^ 2 := by
    rw [Ideal.map_pow, hmap]
  rw [← hmap2, Ideal.mem_map_iff_of_surjective eNorm.symm.toRingHom eNorm.symm.surjective]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hxy : y = x := eNorm.symm.injective heq
    rwa [← hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

private noncomputable def deg3Map : m' →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x i := (valB (eNorm.symm x.1)).coeff (deg3 i)
  map_add' x y := by
    ext i
    simp only [Submodule.coe_add, map_add, MvPolynomial.coeff_add, Pi.add_apply]
  map_smul' c x := by
    ext i
    rw [Submodule.coe_smul_of_tower, map_smul, map_smul, MvPolynomial.coeff_smul]
    rfl

private lemma deg3Map_surjective : Function.Surjective deg3Map := by
  intro c
  let p : R := ∑ i : Fin 4, MvPolynomial.monomial (deg3 i) (c i)
  have hpB : σ p = p := by
    simp only [p, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [σ_monomial, deg3_sum i, ω_cube, one_mul]
  let pB : B := mkB p hpB
  have hpmB : pB ∈ mB := by
    change eval0 (valB pB) = 0
    rw [valB_mkB, eval0_eq_coeff_zero]
    simp only [p, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h0
    have h := congrArg (fun d : Fin 2 →₀ ℕ => d 0 + d 1) h0
    rw [deg3_sum i] at h
    simp at h
  have hpm' : eNorm pB ∈ m' := by
    rw [← eNorm_symm_mem_mB_iff, eNorm.symm_apply_apply]
    exact hpmB
  refine ⟨⟨eNorm pB, hpm'⟩, ?_⟩
  ext i
  change (valB (eNorm.symm (eNorm pB))).coeff (deg3 i) = c i
  rw [eNorm.symm_apply_apply, valB_mkB]
  simp only [p, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_monomial]
  · intro j _ hji
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hji (deg3_injective h))]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma toCotangent_eq_zero_iff_deg3Map (x : m') :
    m'.toCotangent x = 0 ↔ deg3Map x = 0 := by
  rw [Ideal.toCotangent_eq_zero, ← eNorm_symm_mem_mB_sq_iff]
  constructor
  · intro h
    ext i
    exact mB_sq_coeff_deg3_eq_zero (eNorm.symm x.1) h i
  · intro h
    exact mem_mB_sq_of_deg3_zero (eNorm.symm x.1) x.2 (fun i => congrFun h i)

private lemma finrank_m'_eq_four : Module.finrank ℂ m'.Cotangent = 4 := by
  let fFun : m'.Cotangent → (Fin 4 → ℂ) :=
    fun w => deg3Map (Classical.choose (Ideal.toCotangent_surjective m' w))
  have hf_toCot : ∀ x : m', fFun (m'.toCotangent x) = deg3Map x := by
    intro x
    set y : m' := Classical.choose (Ideal.toCotangent_surjective m' (m'.toCotangent x))
    have hy : m'.toCotangent y = m'.toCotangent x :=
      Classical.choose_spec (Ideal.toCotangent_surjective m' (m'.toCotangent x))
    have hsub : m'.toCotangent (y - x) = 0 := by rw [map_sub, hy, sub_self]
    have hdeg : deg3Map (y - x) = 0 := (toCotangent_eq_zero_iff_deg3Map _).mp hsub
    have hyx : y = (y - x) + x := (sub_add_cancel y x).symm
    change deg3Map y = deg3Map x
    rw [hyx, deg3Map.map_add, hdeg, zero_add]
  let f : m'.Cotangent →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fFun
      map_add' := fun w₁ w₂ => by
        rcases Ideal.toCotangent_surjective m' w₁ with ⟨x₁, rfl⟩
        rcases Ideal.toCotangent_surjective m' w₂ with ⟨x₂, rfl⟩
        rw [← map_add, hf_toCot, hf_toCot, hf_toCot, map_add]
      map_smul' := fun c w => by
        rcases Ideal.toCotangent_surjective m' w with ⟨x, rfl⟩
        rw [← LinearMap.map_smul_of_tower m'.toCotangent c x, hf_toCot, hf_toCot, map_smul]
        rfl }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro w₁ w₂ h
      rcases Ideal.toCotangent_surjective m' w₁ with ⟨x₁, rfl⟩
      rcases Ideal.toCotangent_surjective m' w₂ with ⟨x₂, rfl⟩
      change fFun (m'.toCotangent x₁) = fFun (m'.toCotangent x₂) at h
      rw [hf_toCot, hf_toCot] at h
      have hdeg : deg3Map (x₁ - x₂) = 0 := by
        have hx1 : x₁ - x₂ + x₂ = x₁ := sub_add_cancel x₁ x₂
        have h1 : deg3Map (x₁ - x₂) + deg3Map x₂ = deg3Map x₂ := by
          rw [← deg3Map.map_add, hx1, h]
        exact add_right_cancel (h1.trans (zero_add _).symm)
      have hcot : m'.toCotangent (x₁ - x₂) = 0 := (toCotangent_eq_zero_iff_deg3Map _).mpr hdeg
      rw [map_sub, sub_eq_zero] at hcot
      exact hcot
    · intro c
      rcases deg3Map_surjective c with ⟨x, hx⟩
      exact ⟨m'.toCotangent x, by change fFun (m'.toCotangent x) = c; rw [hf_toCot, hx]⟩
  let e : m'.Cotangent ≃ₗ[ℂ] (Fin 4 → ℂ) := LinearEquiv.ofBijective f hf_bij
  rw [LinearEquiv.finrank_eq e]
  simp

end MO321334Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321334.main) := by
  intro hmain
  have : Algebra.FiniteType ℂ MO321334Disproof.A := MO321334Disproof.finiteTypeA
  have : MO321334Disproof.m.IsMaximal := MO321334Disproof.maximal_m
  have : MO321334Disproof.m'.IsMaximal := MO321334Disproof.maximal_m'
  have : MO321334Disproof.m'.LiesOver MO321334Disproof.m := MO321334Disproof.liesOver_m'
  have hle := hmain ℂ MO321334Disproof.A MO321334Disproof.m MO321334Disproof.m'
  have h3 := MO321334Disproof.finrank_m_le_three
  have h4 := MO321334Disproof.finrank_m'_eq_four
  omega
