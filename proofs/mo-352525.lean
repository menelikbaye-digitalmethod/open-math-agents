import OMAStatements.S_mo_352525

/-!
Disproof of MathOverflow 352525 (`OMA.S_mo_352525.main`).
-/

namespace OMA.Disproof352525

open scoped TensorProduct

section CharTwo

private lemma char2_add_self {R : Type*} [NonAssocSemiring R] (h2 : (2 : R) = 0) (x : R) :
    x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

private lemma char2_neg {R : Type*} [Ring R] (h2 : (2 : R) = 0) (x : R) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (char2_add_self h2 x)

private lemma char2_eq_of_add_eq_zero {R : Type*} [AddCommGroup R]
    (hadd : ∀ a : R, a + a = 0) {x y : R} (h : x + y = 0) : x = y := by
  have h1 : x = x + (y + y) := by rw [hadd y, add_zero]
  rw [← add_assoc, h, zero_add] at h1
  exact h1

private lemma char2_add_sq {R : Type*} [Semiring R] (h2 : (2 : R) = 0)
    {x y : R} (hcomm : x * y = y * x) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by
    simp only [sq]
    rw [mul_add, add_mul, add_mul, hcomm]
    abel
  rw [h, char2_add_self h2, add_zero]

private lemma char2_add_pow_four {R : Type*} [Semiring R] (h2 : (2 : R) = 0)
    {x y : R} (hcomm : x * y = y * x) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have h4 : ∀ a : R, a ^ 4 = (a ^ 2) ^ 2 := fun a => pow_mul a 2 2
  rw [h4 (x + y), char2_add_sq h2 hcomm]
  have hcomm2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by
    simp only [sq]
    calc
      x * x * (y * y) = x * (x * y) * y := by simp only [mul_assoc]
      _ = x * (y * x) * y := by rw [hcomm]
      _ = (x * y) * (x * y) := by simp only [mul_assoc]
      _ = (y * x) * (y * x) := by rw [hcomm]
      _ = y * (x * y) * x := by simp only [mul_assoc]
      _ = y * (y * x) * x := by rw [hcomm]
      _ = y * y * (x * x) := by simp only [mul_assoc]
  rw [char2_add_sq h2 hcomm2, ← h4 x, ← h4 y]

end CharTwo

section CounterexampleField

private abbrev R3 : Type := MvPolynomial (Fin 3) (ZMod 2)

private abbrev K : Type := FractionRing R3

private noncomputable def u : K := algebraMap R3 K (MvPolynomial.X 0)

private noncomputable def v : K := algebraMap R3 K (MvPolynomial.X 1)

private noncomputable def y : K := algebraMap R3 K (MvPolynomial.X 2)

private lemma two_K : (2 : K) = 0 := by
  have h2r : (2 : R3) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat MvPolynomial.C 2, this, map_zero]
  rw [← map_ofNat (algebraMap R3 K) 2, h2r, map_zero]

private lemma add_self_K (x : K) : x + x = 0 := char2_add_self two_K x

private noncomputable def swapFin3 : MvPolynomial (Fin 3) (ZMod 2) ≃+*
    Polynomial (MvPolynomial (Fin 2) (ZMod 2)) :=
  (MvPolynomial.renameEquiv (ZMod 2) (Equiv.swap (0 : Fin 3) 2)).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv (ZMod 2) 2).toRingEquiv

private lemma swapFin3_X2 : swapFin3 (MvPolynomial.X 2) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv (ZMod 2) 2)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (MvPolynomial.X 2)) = Polynomial.X
  rw [MvPolynomial.rename_X, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]

private lemma frac_eq_div (z : K) :
    ∃ (p : R3) (q : nonZeroDivisors R3), z = algebraMap R3 K p / algebraMap R3 K q := by
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R3) z
  dsimp only at hpq
  exact ⟨p, q, by rw [← hpq, IsFractionRing.mk'_eq_div]⟩

private lemma not_isSquare_y : ∀ r : K, r ^ 2 ≠ y := by
  intro r hr
  obtain ⟨p, q, hr_eq⟩ := frac_eq_div r
  have hq0 : (q : R3) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hqK : algebraMap R3 K (q : R3) ≠ 0 := by
    intro h0
    apply hq0
    exact IsFractionRing.injective R3 K (h0.trans (map_zero (algebraMap R3 K)).symm)
  have hK : algebraMap R3 K (p ^ 2) = algebraMap R3 K (MvPolynomial.X 2 * (q : R3) ^ 2) := by
    rw [map_pow, map_mul, map_pow]
    have hq2 : (algebraMap R3 K (q : R3)) ^ 2 ≠ 0 := pow_ne_zero 2 hqK
    rw [hr_eq, div_pow] at hr
    calc
      (algebraMap R3 K p) ^ 2 = ((algebraMap R3 K p) ^ 2 / (algebraMap R3 K (q : R3)) ^ 2) *
          (algebraMap R3 K (q : R3)) ^ 2 := (div_mul_cancel₀ _ hq2).symm
      _ = y * (algebraMap R3 K (q : R3)) ^ 2 := by rw [hr]
      _ = algebraMap R3 K (MvPolynomial.X 2) * (algebraMap R3 K (q : R3)) ^ 2 := rfl
  have hR : p ^ 2 = MvPolynomial.X 2 * (q : R3) ^ 2 := IsFractionRing.injective R3 K hK
  let p' := swapFin3 p
  let q' := swapFin3 (q : R3)
  have hpoly : p' ^ 2 = Polynomial.X * q' ^ 2 := by
    have h := congr_arg swapFin3 hR
    simpa only [p', q', map_pow, map_mul, swapFin3_X2] using h
  have hq'0 : q' ≠ 0 := by
    intro h0
    exact hq0 (swapFin3.injective (h0.trans (map_zero swapFin3).symm))
  have hq'2 : q' * q' ≠ 0 := mul_ne_zero hq'0 hq'0
  have hp'0 : p' ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero hq'2 (by simpa [sq] using hpoly.symm)
  have hdeg := congr_arg Polynomial.natDegree hpoly
  rw [sq, sq, Polynomial.natDegree_mul hp'0 hp'0,
    Polynomial.natDegree_mul Polynomial.X_ne_zero hq'2,
    Polynomial.natDegree_X, Polynomial.natDegree_mul hq'0 hq'0] at hdeg
  omega

private noncomputable def k_sub : Subfield K :=
  Subfield.closure {u ^ 4, y, v ^ 2 + y * u ^ 2}

private lemma u4_mem_k : u ^ 4 ∈ k_sub :=
  Subfield.subset_closure (by simp)

private lemma y_mem_k : y ∈ k_sub :=
  Subfield.subset_closure (by simp)

private lemma vy_mem_k : v ^ 2 + y * u ^ 2 ∈ k_sub :=
  Subfield.subset_closure (by simp)

private lemma v4_mem_k : v ^ 4 ∈ k_sub := by
  have h1 : (v ^ 2 + y * u ^ 2) ^ 2 + y ^ 2 * u ^ 4 ∈ k_sub :=
    k_sub.add_mem (k_sub.pow_mem vy_mem_k 2)
      (k_sub.mul_mem (k_sub.pow_mem y_mem_k 2) u4_mem_k)
  have heq : (v ^ 2 + y * u ^ 2) ^ 2 + y ^ 2 * u ^ 4 = v ^ 4 := by
    rw [char2_add_sq two_K (mul_comm _ _)]
    have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
    have hyu : (y * u ^ 2) ^ 2 = y ^ 2 * u ^ 4 := by ring
    rw [h4, hyu, add_assoc, char2_add_self two_K, add_zero]
  rwa [heq] at h1

private lemma algebraMap_pow_four_mem_k (p : R3) : (algebraMap R3 K p) ^ 4 ∈ k_sub := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl
      · rw [map_zero, map_zero, zero_pow (by decide)]
        exact k_sub.zero_mem
      · rw [map_one, map_one, one_pow]
        exact k_sub.one_mem
  | add p q hp hq =>
      rw [map_add, char2_add_pow_four two_K (mul_comm _ _)]
      exact k_sub.add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, mul_pow]
      apply k_sub.mul_mem hp
      fin_cases i
      · exact u4_mem_k
      · exact v4_mem_k
      · exact k_sub.pow_mem y_mem_k 4

private noncomputable def spanFinset : Finset K :=
  Finset.univ.image fun idx : Fin 4 × Fin 2 => u ^ idx.1.val * v ^ idx.2.val

private noncomputable def spanMod : Submodule k_sub K :=
  Submodule.span k_sub (spanFinset : Set K)

private lemma gen_mem_spanMod (i : Fin 4) (j : Fin 2) :
    u ^ i.val * v ^ j.val ∈ spanMod :=
  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))

private lemma u_mul_mem_spanMod {x : K} (hx : x ∈ spanMod) : u * x ∈ spanMod := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨⟨i, j⟩, _, rfl⟩
    by_cases hi : i.val < 3
    · have heq : u * (u ^ i.val * v ^ j.val) = u ^ (⟨i.val + 1, by omega⟩ : Fin 4).val * v ^ j.val := by
        dsimp
        rw [pow_succ']
        ring
      rw [heq]
      exact gen_mem_spanMod ⟨i.val + 1, by omega⟩ j
    · have hi3 : i.val = 3 := by omega
      have heq : u * (u ^ i.val * v ^ j.val) =
          (⟨u ^ 4, u4_mem_k⟩ : k_sub) • (u ^ (0 : Fin 4).val * v ^ j.val) := by
        rw [Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, hi3]
        simp only [Fin.val_zero, pow_zero, one_mul]
        ring
      rw [heq]
      exact spanMod.smul_mem _ (gen_mem_spanMod 0 j)
  · rw [mul_zero]
    exact spanMod.zero_mem
  · intro x y _ _ hx' hy'
    rw [mul_add]
    exact spanMod.add_mem hx' hy'
  · intro c x _ hx'
    rw [Algebra.smul_def, ← mul_assoc, mul_comm u _, mul_assoc, ← Algebra.smul_def]
    exact spanMod.smul_mem c hx'

private lemma v_mul_mem_spanMod {x : K} (hx : x ∈ spanMod) : v * x ∈ spanMod := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨⟨i, j⟩, _, rfl⟩
    fin_cases j
    · have heq : v * (u ^ i.val * v ^ (0 : ℕ)) = u ^ i.val * v ^ (1 : Fin 2).val := by
        dsimp
        ring
      rw [heq]
      exact gen_mem_spanMod i 1
    · have hvy : (⟨v ^ 2 + y * u ^ 2, vy_mem_k⟩ : k_sub) • (u ^ i.val * v ^ (0 : Fin 2).val) +
          (⟨y, y_mem_k⟩ : k_sub) • (u * (u * (u ^ i.val * v ^ (0 : Fin 2).val))) =
          v * (u ^ i.val * v ^ (1 : ℕ)) := by
        simp only [Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype,
          Fin.val_zero, pow_zero, mul_one, pow_one]
        have hstep : (v ^ 2 + y * u ^ 2) * u ^ i.val + y * (u * (u * u ^ i.val)) =
            v ^ 2 * u ^ i.val + (y * u ^ (i.val + 2) + y * u ^ (i.val + 2)) := by
          ring
        rw [hstep, add_self_K, add_zero]
        ring
      rw [← hvy]
      exact spanMod.add_mem (spanMod.smul_mem _ (gen_mem_spanMod i 0))
        (spanMod.smul_mem _ (u_mul_mem_spanMod (u_mul_mem_spanMod (gen_mem_spanMod i 0))))
  · rw [mul_zero]
    exact spanMod.zero_mem
  · intro x y _ _ hx' hy'
    rw [mul_add]
    exact spanMod.add_mem hx' hy'
  · intro c x _ hx'
    rw [Algebra.smul_def, ← mul_assoc, mul_comm v _, mul_assoc, ← Algebra.smul_def]
    exact spanMod.smul_mem c hx'

private lemma y_mul_mem_spanMod {x : K} (hx : x ∈ spanMod) : y * x ∈ spanMod := by
  have heq : y * x = (⟨y, y_mem_k⟩ : k_sub) • x := by
    rw [Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]
  rw [heq]
  exact spanMod.smul_mem _ hx

private lemma algebraMap_mem_spanMod (p : R3) : algebraMap R3 K p ∈ spanMod := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl
      · rw [map_zero, map_zero]
        exact spanMod.zero_mem
      · rw [map_one, map_one]
        simpa using gen_mem_spanMod 0 0
  | add p q hp hq =>
      rw [map_add]
      exact spanMod.add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, mul_comm]
      fin_cases i
      · exact u_mul_mem_spanMod hp
      · exact v_mul_mem_spanMod hp
      · exact y_mul_mem_spanMod hp

private lemma spanMod_eq_top : spanMod = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, hpq⟩ := frac_eq_div z
  have hq0 : (q : R3) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hqK : algebraMap R3 K (q : R3) ≠ 0 := by
    intro h0
    apply hq0
    exact IsFractionRing.injective R3 K (h0.trans (map_zero (algebraMap R3 K)).symm)
  have hz : z = (⟨((algebraMap R3 K (q : R3)) ^ 4)⁻¹,
      k_sub.inv_mem (algebraMap_pow_four_mem_k (q : R3))⟩ : k_sub) •
      algebraMap R3 K (p * (q : R3) ^ 3) := by
    rw [Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype,
      hpq, map_mul, map_pow]
    have hq4 : (algebraMap R3 K (q : R3)) ^ 4 ≠ 0 := pow_ne_zero 4 hqK
    field_simp [hqK, hq4]
  rw [hz]
  exact spanMod.smul_mem _ (algebraMap_mem_spanMod _)

private lemma finiteDimensional_k_K : FiniteDimensional k_sub K := by
  have := Module.Finite.of_fg ⟨spanFinset, spanMod_eq_top⟩
  exact Module.Finite.equiv Submodule.topEquiv

end CounterexampleField

section AlgebraA

private abbrev A : Type := K ⊗[k_sub] K

private noncomputable def inl : K →+* A := Algebra.TensorProduct.includeLeftRingHom

private lemma inl_apply (x : K) : inl x = x ⊗ₜ[k_sub] 1 := rfl

private lemma two_A : (2 : A) = 0 := by
  rw [← map_ofNat inl 2, two_K, map_zero]

private lemma add_self_A (x : A) : x + x = 0 := char2_add_self two_A x

private noncomputable def multMap : A →ₐ[k_sub] K := Algebra.TensorProduct.lmul' k_sub

private lemma nontrivial_A : Nontrivial A := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congr_arg multMap h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

private lemma tmul_pow_four_mem (a b : K) :
    (a ⊗ₜ[k_sub] b) ^ 4 ∈ Set.range inl := by
  have hb : b ^ 4 ∈ k_sub := by
    obtain ⟨p, q, hdiv⟩ := frac_eq_div b
    rw [hdiv, div_pow]
    exact k_sub.div_mem (algebraMap_pow_four_mem_k p) (algebraMap_pow_four_mem_k q)
  refine ⟨a ^ 4 * b ^ 4, ?_⟩
  rw [inl_apply, Algebra.TensorProduct.tmul_pow]
  have hs : b ^ 4 = algebraMap k_sub K ⟨b ^ 4, hb⟩ := rfl
  rw [hs, mul_comm (a ^ 4) _, ← Algebra.smul_def, TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]

private lemma pow_four_mem_range_inl (x : A) : x ^ 4 ∈ Set.range inl := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b => exact tmul_pow_four_mem a b
  | add x₁ x₂ h₁ h₂ =>
      rcases h₁ with ⟨a₁, ha₁⟩
      rcases h₂ with ⟨a₂, ha₂⟩
      refine ⟨a₁ + a₂, ?_⟩
      rw [char2_add_pow_four two_A (mul_comm _ _), ← ha₁, ← ha₂, map_add]

private lemma eq_zero_or_one_of_idempotent {f : A} (hf : f * f = f) : f = 0 ∨ f = 1 := by
  have hsq : f ^ 2 = f := by simpa [sq] using hf
  have hf4 : f ^ 4 = f := by
    have : f ^ 4 = (f ^ 2) ^ 2 := by ring
    rw [this, hsq, hsq]
  obtain ⟨a, ha⟩ := pow_four_mem_range_inl f
  rw [hf4] at ha
  have ha2 : inl (a * a - a) = 0 := by
    rw [map_sub, map_mul, ha, hf, sub_self]
  have hzero : a * a - a = 0 := by
    by_contra hne
    have hinv : inl ((a * a - a)⁻¹) * inl (a * a - a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    rw [ha2, mul_zero] at hinv
    have := nontrivial_A
    exact zero_ne_one hinv
  have hfac : a * (a - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact hzero
  rcases mul_eq_zero.mp hfac with rfl | ha1
  · left
    rw [← ha, map_zero]
  · right
    have : a = 1 := sub_eq_zero.mp ha1
    rw [← ha, this, map_one]

private lemma pow_four_eq_zero_of_not_isUnit {x : A} (hx : ¬ IsUnit x) : x ^ 4 = 0 := by
  obtain ⟨a, ha⟩ := pow_four_mem_range_inl x
  by_cases ha0 : a = 0
  · rw [← ha, ha0, map_zero]
  · exfalso
    apply hx
    have hinv : x ^ 4 * inl a⁻¹ = 1 := by
      rw [← ha, ← map_mul, mul_inv_cancel₀ ha0, map_one]
    exact IsUnit.of_mul_eq_one (x ^ 3 * inl a⁻¹) (by rw [← mul_assoc, ← pow_succ', hinv])

end AlgebraA

section BAlgebra

private structure BAlg : Type where
  a : K
  b : K
  c : K
  d : K

private lemma BAlg.ext {x y : BAlg} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  simp only [BAlg.mk.injEq]
  exact ⟨ha, hb, hc, hd⟩

private noncomputable instance : Zero BAlg := ⟨⟨0, 0, 0, 0⟩⟩
private noncomputable instance : One BAlg := ⟨⟨1, 0, 0, 0⟩⟩
private noncomputable instance : Add BAlg :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private noncomputable instance : Neg BAlg :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private noncomputable instance : Sub BAlg :=
  ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
private noncomputable instance : Mul BAlg :=
  ⟨fun p q =>
    ⟨p.a * q.a,
     p.a * q.b + p.b * q.a,
     p.a * q.c + p.c * q.a,
     p.a * q.d + p.d * q.a + p.b * q.b + y * p.c * q.c⟩⟩

@[simp] private lemma BAlg_zero_a : (0 : BAlg).a = 0 := rfl
@[simp] private lemma BAlg_zero_b : (0 : BAlg).b = 0 := rfl
@[simp] private lemma BAlg_zero_c : (0 : BAlg).c = 0 := rfl
@[simp] private lemma BAlg_zero_d : (0 : BAlg).d = 0 := rfl
@[simp] private lemma BAlg_one_a : (1 : BAlg).a = 1 := rfl
@[simp] private lemma BAlg_one_b : (1 : BAlg).b = 0 := rfl
@[simp] private lemma BAlg_one_c : (1 : BAlg).c = 0 := rfl
@[simp] private lemma BAlg_one_d : (1 : BAlg).d = 0 := rfl
@[simp] private lemma BAlg_add_a (p q : BAlg) : (p + q).a = p.a + q.a := rfl
@[simp] private lemma BAlg_add_b (p q : BAlg) : (p + q).b = p.b + q.b := rfl
@[simp] private lemma BAlg_add_c (p q : BAlg) : (p + q).c = p.c + q.c := rfl
@[simp] private lemma BAlg_add_d (p q : BAlg) : (p + q).d = p.d + q.d := rfl
@[simp] private lemma BAlg_neg_a (p : BAlg) : (-p).a = -p.a := rfl
@[simp] private lemma BAlg_neg_b (p : BAlg) : (-p).b = -p.b := rfl
@[simp] private lemma BAlg_neg_c (p : BAlg) : (-p).c = -p.c := rfl
@[simp] private lemma BAlg_neg_d (p : BAlg) : (-p).d = -p.d := rfl
@[simp] private lemma BAlg_sub_a (p q : BAlg) : (p - q).a = p.a - q.a := rfl
@[simp] private lemma BAlg_sub_b (p q : BAlg) : (p - q).b = p.b - q.b := rfl
@[simp] private lemma BAlg_sub_c (p q : BAlg) : (p - q).c = p.c - q.c := rfl
@[simp] private lemma BAlg_sub_d (p q : BAlg) : (p - q).d = p.d - q.d := rfl
@[simp] private lemma BAlg_mul_a (p q : BAlg) : (p * q).a = p.a * q.a := rfl
@[simp] private lemma BAlg_mul_b (p q : BAlg) : (p * q).b = p.a * q.b + p.b * q.a := rfl
@[simp] private lemma BAlg_mul_c (p q : BAlg) : (p * q).c = p.a * q.c + p.c * q.a := rfl
@[simp] private lemma BAlg_mul_d (p q : BAlg) :
    (p * q).d = p.a * q.d + p.d * q.a + p.b * q.b + y * p.c * q.c := rfl

private noncomputable instance : CommRing BAlg where
  add_assoc p q r := by apply BAlg.ext <;> simp <;> ring
  zero_add p := by apply BAlg.ext <;> simp
  add_zero p := by apply BAlg.ext <;> simp
  neg_add_cancel p := by apply BAlg.ext <;> simp
  add_comm p q := by apply BAlg.ext <;> simp <;> ring
  sub_eq_add_neg p q := by apply BAlg.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib p q r := by apply BAlg.ext <;> simp <;> ring
  right_distrib p q r := by apply BAlg.ext <;> simp <;> ring
  zero_mul p := by apply BAlg.ext <;> simp
  mul_zero p := by apply BAlg.ext <;> simp
  mul_assoc p q r := by apply BAlg.ext <;> simp <;> ring
  one_mul p := by apply BAlg.ext <;> simp
  mul_one p := by apply BAlg.ext <;> simp
  mul_comm p q := by apply BAlg.ext <;> simp <;> ring

private noncomputable def inclB : K →+* BAlg where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' x z := by apply BAlg.ext <;> simp
  map_zero' := rfl
  map_add' x z := by apply BAlg.ext <;> simp

private lemma BAlg_pow_four (z : BAlg) : z ^ 4 = inclB (z.a ^ 4) := by
  have h2K : ∀ w : K, w + w = 0 := add_self_K
  have hz2 : z ^ 2 = ⟨z.a ^ 2, 0, 0, z.b ^ 2 + y * z.c ^ 2⟩ := by
    rw [sq]
    apply BAlg.ext
    · simp [sq]
    · simp; rw [add_comm (z.a * z.b) _, mul_comm z.b z.a, h2K]
    · simp; rw [add_comm (z.a * z.c) _, mul_comm z.c z.a, h2K]
    · simp only [BAlg_mul_d]
      have hm : z.a * z.d + z.d * z.a = 0 := by rw [mul_comm z.d _, h2K]
      calc
        z.a * z.d + z.d * z.a + z.b * z.b + y * z.c * z.c
            = (z.a * z.d + z.d * z.a) + (z.b ^ 2 + y * z.c ^ 2) := by ring
        _ = z.b ^ 2 + y * z.c ^ 2 := by rw [hm, zero_add]
  have h4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
  rw [h4, hz2, sq]
  apply BAlg.ext
  · simp only [BAlg_mul_a, inclB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  · simp [inclB]
  · simp [inclB]
  · simp only [BAlg_mul_d, inclB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hm : z.a ^ 2 * (z.b ^ 2 + y * z.c ^ 2) + (z.b ^ 2 + y * z.c ^ 2) * z.a ^ 2 = 0 := by
      rw [mul_comm _ (z.a ^ 2), h2K]
    calc
      z.a ^ 2 * (z.b ^ 2 + y * z.c ^ 2) + (z.b ^ 2 + y * z.c ^ 2) * z.a ^ 2 + 0 * 0 + y * 0 * 0
          = z.a ^ 2 * (z.b ^ 2 + y * z.c ^ 2) + (z.b ^ 2 + y * z.c ^ 2) * z.a ^ 2 := by ring
      _ = 0 := hm

private lemma BAlg_isUnit_of_a_ne_zero {z : BAlg} (ha : z.a ≠ 0) : IsUnit z := by
  have hinv : z * (z ^ 3 * inclB ((z.a ^ 4)⁻¹)) = 1 := by
    rw [← mul_assoc, ← pow_succ', BAlg_pow_four]
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 4 ha), map_one]
  exact IsUnit.of_mul_eq_one _ hinv

private noncomputable def projA : BAlg →+* K where
  toFun := BAlg.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def z2ToK : ZMod 2 →+* K :=
  (algebraMap R3 K).comp MvPolynomial.C

private noncomputable def mvToB : R3 →+* BAlg :=
  MvPolynomial.eval₂Hom (inclB.comp z2ToK) fun i =>
    match i with
    | 0 => ⟨u, 1, 0, 0⟩
    | 1 => ⟨v, 0, 1, 0⟩
    | 2 => ⟨y, 0, 0, 0⟩

private lemma projA_comp_mvToB : projA.comp mvToB = algebraMap R3 K := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [mvToB, projA, inclB, z2ToK]
  · intro i
    fin_cases i
    · simp [mvToB, projA, u]
    · simp [mvToB, projA, v]
    · simp [mvToB, projA, y]

private noncomputable def rightRing : K →+* BAlg :=
  IsLocalization.lift fun q : nonZeroDivisors R3 => by
    apply BAlg_isUnit_of_a_ne_zero
    have hq0 : (q : R3) ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hproj : (mvToB (q : R3)).a = algebraMap R3 K (q : R3) :=
      DFunLike.congr_fun projA_comp_mvToB (q : R3)
    rw [hproj]
    intro h0
    apply hq0
    exact IsFractionRing.injective R3 K (h0.trans (map_zero (algebraMap R3 K)).symm)

private lemma rightRing_algebraMap (p : R3) : rightRing (algebraMap R3 K p) = mvToB p :=
  IsLocalization.lift_eq _ p

private lemma rightRing_u : rightRing u = ⟨u, 1, 0, 0⟩ := by
  simpa [u, mvToB] using rightRing_algebraMap (MvPolynomial.X 0)

private lemma rightRing_v : rightRing v = ⟨v, 0, 1, 0⟩ := by
  simpa [v, mvToB] using rightRing_algebraMap (MvPolynomial.X 1)

private lemma rightRing_y : rightRing y = ⟨y, 0, 0, 0⟩ := by
  simpa [y, mvToB] using rightRing_algebraMap (MvPolynomial.X 2)

private lemma rightRing_eq_inclB_on_k : ∀ c ∈ k_sub, rightRing c = inclB c := by
  intro c hc
  refine RingHom.eqOn_field_closure ?_ hc
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · rw [map_pow, rightRing_u, BAlg_pow_four]
  · rw [rightRing_y]; rfl
  · rw [map_add, map_pow, map_mul, map_pow, rightRing_v, rightRing_y, rightRing_u]
    have hv2 : (⟨v, 0, 1, 0⟩ : BAlg) ^ 2 = ⟨v ^ 2, 0, 0, y⟩ := by
      rw [sq]
      apply BAlg.ext <;> simp [sq, add_self_K]
    have hu2 : (⟨u, 1, 0, 0⟩ : BAlg) ^ 2 = ⟨u ^ 2, 0, 0, 1⟩ := by
      rw [sq]
      apply BAlg.ext <;> simp [sq, add_self_K]
    rw [hv2, hu2]
    apply BAlg.ext
    · simp [inclB]
    · simp [inclB]
    · simp [inclB]
    · simp [inclB, add_self_K]

private noncomputable instance : Algebra k_sub BAlg :=
  (inclB.comp (algebraMap k_sub K)).toAlgebra

private noncomputable def leftAlg : K →ₐ[k_sub] BAlg where
  __ := inclB
  commutes' _ := rfl

private noncomputable def rightAlg : K →ₐ[k_sub] BAlg where
  __ := rightRing
  commutes' c := by
    change rightRing c.1 = inclB c.1
    exact rightRing_eq_inclB_on_k c.1 c.2

private noncomputable def phi : A →ₐ[k_sub] BAlg :=
  Algebra.TensorProduct.lift leftAlg rightAlg fun _ _ => Commute.all _ _

private lemma phi_inl (x : K) : phi (inl x) = inclB x := by
  simp [phi, inl_apply, leftAlg, rightAlg]

private lemma phi_right (x : K) : phi (1 ⊗ₜ[k_sub] x) = rightRing x := by
  simp [phi, leftAlg, rightAlg]

private lemma BAlg_triple_mul_zero {z₁ z₂ z₃ : BAlg}
    (h1 : z₁.a = 0) (h2 : z₂.a = 0) (h3 : z₃.a = 0) : z₁ * z₂ * z₃ = 0 := by
  apply BAlg.ext <;> simp [h1, h2, h3]

private def InCubedNil (R : Type*) [Ring R] : AddSubgroup R :=
  AddSubgroup.closure {w : R | ∃ x y z : R, x ^ 4 = 0 ∧ y ^ 4 = 0 ∧ z ^ 4 = 0 ∧ w = x * y * z}

private lemma phi_eq_zero_of_mem_InCubedNil {w : A} (hw : w ∈ InCubedNil A) : phi w = 0 := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, y', z, hx, hy', hz, rfl⟩
    have ha0 : ∀ t : A, t ^ 4 = 0 → (phi t).a = 0 := fun t ht => by
      have hp : (phi t).a ^ 4 = 0 := by
        change projA (phi t) ^ 4 = 0
        rw [← map_pow, ← map_pow, ht, map_zero, map_zero]
      exact eq_zero_of_pow_eq_zero hp
    rw [map_mul, map_mul]
    exact BAlg_triple_mul_zero (ha0 x hx) (ha0 y' hy') (ha0 z hz)
  · simp
  · intro _ _ _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro _ _ ha
    rw [map_neg, ha, neg_zero]

private noncomputable def X_A : A := 1 ⊗ₜ[k_sub] u - u ⊗ₜ[k_sub] 1

private noncomputable def Y_A : A := 1 ⊗ₜ[k_sub] v - v ⊗ₜ[k_sub] 1

private noncomputable def w1_A : A := X_A ^ 2

private noncomputable def w2_A : A := Y_A ^ 2

private lemma tmul_mem_k {x : K} (hx : x ∈ k_sub) (b : K) :
    (1 : K) ⊗ₜ[k_sub] (x * b) = x ⊗ₜ[k_sub] b := by
  have hs : x = algebraMap k_sub K ⟨x, hx⟩ := rfl
  rw [hs, ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private lemma X_A_pow_four : X_A ^ 4 = 0 := by
  have hneg : -(u ⊗ₜ[k_sub] (1 : K)) = u ⊗ₜ[k_sub] (1 : K) := char2_neg two_A _
  rw [X_A, sub_eq_add_neg, hneg, char2_add_pow_four two_A (mul_comm _ _),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have hu4 : (1 : K) ⊗ₜ[k_sub] (u ^ 4) = (u ^ 4) ⊗ₜ[k_sub] (1 : K) := by
    simpa using tmul_mem_k u4_mem_k 1
  rw [hu4]
  exact add_self_A _

private lemma Y_A_pow_four : Y_A ^ 4 = 0 := by
  have hneg : -(v ⊗ₜ[k_sub] (1 : K)) = v ⊗ₜ[k_sub] (1 : K) := char2_neg two_A _
  rw [Y_A, sub_eq_add_neg, hneg, char2_add_pow_four two_A (mul_comm _ _),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have hv4 : (1 : K) ⊗ₜ[k_sub] (v ^ 4) = (v ^ 4) ⊗ₜ[k_sub] (1 : K) := by
    simpa using tmul_mem_k v4_mem_k 1
  rw [hv4]
  exact add_self_A _

private lemma inl_y_mul_w1 : inl y * w1_A = w2_A := by
  have hyk : (1 : K) ⊗ₜ[k_sub] (y * u ^ 2) = y ⊗ₜ[k_sub] (u ^ 2) :=
    tmul_mem_k y_mem_k (u ^ 2)
  have hvyk : (1 : K) ⊗ₜ[k_sub] (v ^ 2 + y * u ^ 2) =
      (v ^ 2 + y * u ^ 2) ⊗ₜ[k_sub] (1 : K) := by
    simpa using tmul_mem_k vy_mem_k 1
  have hw1 : w1_A = (1 : K) ⊗ₜ[k_sub] (u ^ 2) + (u ^ 2) ⊗ₜ[k_sub] (1 : K) := by
    rw [w1_A, X_A, sub_eq_add_neg, char2_neg two_A, char2_add_sq two_A (mul_comm _ _),
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have hw2 : w2_A = (1 : K) ⊗ₜ[k_sub] (v ^ 2) + (v ^ 2) ⊗ₜ[k_sub] (1 : K) := by
    rw [w2_A, Y_A, sub_eq_add_neg, char2_neg two_A, char2_add_sq two_A (mul_comm _ _),
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have hyw1 : inl y * w1_A = (1 : K) ⊗ₜ[k_sub] (y * u ^ 2) + (y * u ^ 2) ⊗ₜ[k_sub] (1 : K) := by
    rw [hw1, inl_apply, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, hyk]
  apply char2_eq_of_add_eq_zero add_self_A
  rw [hyw1, hw2]
  have hsum : ((1 : K) ⊗ₜ[k_sub] (y * u ^ 2) + (y * u ^ 2) ⊗ₜ[k_sub] (1 : K)) +
      ((1 : K) ⊗ₜ[k_sub] (v ^ 2) + (v ^ 2) ⊗ₜ[k_sub] (1 : K)) =
      ((1 : K) ⊗ₜ[k_sub] (v ^ 2 + y * u ^ 2) + (v ^ 2 + y * u ^ 2) ⊗ₜ[k_sub] (1 : K)) := by
    rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  rw [hsum, hvyk]
  exact add_self_A _

private lemma phi_X_A : phi X_A = ⟨0, 1, 0, 0⟩ := by
  rw [X_A, map_sub, phi_right, ← inl_apply, phi_inl, rightRing_u]
  apply BAlg.ext <;> simp [inclB]

private lemma phi_Y_A : phi Y_A = ⟨0, 0, 1, 0⟩ := by
  rw [Y_A, map_sub, phi_right, ← inl_apply, phi_inl, rightRing_v]
  apply BAlg.ext <;> simp [inclB]

private lemma phi_w1 : phi w1_A = ⟨0, 0, 0, 1⟩ := by
  rw [w1_A, map_pow, phi_X_A, sq]
  apply BAlg.ext <;> simp

private lemma phi_w2 : phi w2_A = ⟨0, 0, 0, y⟩ := by
  rw [w2_A, map_pow, phi_Y_A, sq]
  apply BAlg.ext <;> simp

private lemma w1_not_mem_InCubedNil : w1_A ∉ InCubedNil A := by
  intro hw
  have h0 := congr_arg BAlg.d (phi_eq_zero_of_mem_InCubedNil hw)
  rw [phi_w1] at h0
  exact one_ne_zero h0

private lemma mul_w1_sub_w2_not_mem_InCubedNil (c : A) :
    c ^ 2 * w1_A - w2_A ∉ InCubedNil A := by
  intro hw
  have h0 := congr_arg BAlg.d (phi_eq_zero_of_mem_InCubedNil hw)
  rw [map_sub, map_mul, map_pow, phi_w1, phi_w2] at h0
  have h2K : ∀ w : K, w + w = 0 := add_self_K
  have hpc : ((phi c) ^ 2 * (⟨0, 0, 0, 1⟩ : BAlg) - (⟨0, 0, 0, y⟩ : BAlg)).d = (phi c).a ^ 2 - y := by
    rw [sq]
    simp only [BAlg_sub_d, BAlg_mul_d, BAlg_mul_a, BAlg_mul_b, BAlg_mul_c]
    have hm1 : (phi c).a * (phi c).b + (phi c).b * (phi c).a = 0 := by
      rw [mul_comm (phi c).b _, h2K]
    have hm2 : (phi c).a * (phi c).c + (phi c).c * (phi c).a = 0 := by
      rw [mul_comm (phi c).c _, h2K]
    rw [hm1, hm2]
    ring
  rw [hpc] at h0
  exact not_isSquare_y (phi c).a (sub_eq_zero.mp h0)

end BAlgebra

section MonoidAlgebraContradiction

private def toField {E : Type} [Field E] (h2E : (2 : E) = 0) : ZMod 2 →+* E where
  toFun c := if c = 0 then 0 else 1
  map_one' := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]
  map_mul' a b := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl <;> simp [h10]
  map_zero' := by simp
  map_add' a b := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl <;>
      simp [h10, h11, char2_add_self h2E]

private lemma toField_is_square {E : Type} [Field E] (h2E : (2 : E) = 0) (c : ZMod 2) :
    toField h2E c = (toField h2E c) ^ 2 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl <;> simp [toField, h10]

private lemma mem_InCubedNil_iff_map {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {x : R} :
    x ∈ InCubedNil R ↔ φ x ∈ InCubedNil S := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
      refine AddSubgroup.subset_closure ⟨φ a, φ b, φ c, ?_, ?_, ?_, ?_⟩
      · rw [← map_pow, ha, map_zero]
      · rw [← map_pow, hb, map_zero]
      · rw [← map_pow, hc, map_zero]
      · rw [map_mul, map_mul]
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact AddSubgroup.add_mem _ hu hv
    · intro u _ hu; rw [map_neg]; exact AddSubgroup.neg_mem _ hu
  · intro hx
    have : x = φ.symm (φ x) := (φ.symm_apply_apply x).symm
    rw [this]
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
      refine AddSubgroup.subset_closure ⟨φ.symm a, φ.symm b, φ.symm c, ?_, ?_, ?_, ?_⟩
      · rw [← map_pow, ha, map_zero]
      · rw [← map_pow, hb, map_zero]
      · rw [← map_pow, hc, map_zero]
      · rw [map_mul, map_mul]
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact AddSubgroup.add_mem _ hu hv
    · intro u _ hu; rw [map_neg]; exact AddSubgroup.neg_mem _ hu

private noncomputable def augEG (E0 G0 : Type) [Field E0] [Group G0] :
    MonoidAlgebra E0 G0 →+* E0 :=
  MonoidAlgebra.liftNCRingHom (RingHom.id E0) (1 : G0 →* E0) fun _ _ => by simp

private lemma augEG_single {E0 G0 : Type} [Field E0] [Group G0] (g : G0) (r : E0) :
    augEG E0 G0 (MonoidAlgebra.single g r) = r := by
  simp [augEG, MonoidAlgebra.liftNCRingHom_single]

private def gensZ2 (G0 : Type) [Group G0] : Set (MonoidAlgebra (ZMod 2) G0) :=
  {u | ∃ g₁ g₂ g₃ : G0,
    u = (MonoidAlgebra.single g₁ 1 - 1) * (MonoidAlgebra.single g₂ 1 - 1) *
      (MonoidAlgebra.single g₃ 1 - 1)}

private noncomputable def V0 (G0 : Type) [Group G0] :
    Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G0) :=
  Submodule.span (ZMod 2) (gensZ2 G0)

private noncomputable def sigmaEG {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0) :
    MonoidAlgebra (ZMod 2) G0 →+* MonoidAlgebra E0 G0 :=
  MonoidAlgebra.liftNCRingHom
    (MonoidAlgebra.singleOneRingHom.comp (toField h2E))
    (MonoidAlgebra.of E0 G0)
    fun c g => by
      rw [RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply, MonoidAlgebra.of_apply]
      exact MonoidAlgebra.single_commute_single (Commute.one_left g) (Commute.all _ _)

private lemma sigmaEG_single {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (g : G0) (c : ZMod 2) :
    sigmaEG h2E (MonoidAlgebra.single g c) = MonoidAlgebra.single g (toField h2E c) := by
  rw [sigmaEG, MonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply, MonoidAlgebra.of_apply]
  change MonoidAlgebra.single (1 : G0) (toField h2E c) * MonoidAlgebra.single g 1 = _
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]

private noncomputable def liftLAdd {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2) : MonoidAlgebra E0 G0 →+ E0 where
  toFun x := x.coeff.sum fun g r => r * toField h2E (l (MonoidAlgebra.single g 1))
  map_zero' := by simp
  map_add' x₁ x₂ := by
    classical
    simp only [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by ring)

private lemma liftLAdd_smul {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2) (r₀ : E0) (x : MonoidAlgebra E0 G0) :
    liftLAdd h2E l (r₀ • x) = r₀ * liftLAdd h2E l x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, map_add, hx₁, hx₂, mul_add]
  | single g r =>
      have hsg : r₀ • MonoidAlgebra.single g r = MonoidAlgebra.single g (r₀ * r) := by
        ext g'
        simp
      rw [hsg]
      change (MonoidAlgebra.single g (r₀ * r)).coeff.sum
          (fun g r => r * toField h2E (l (MonoidAlgebra.single g 1))) =
        r₀ * (MonoidAlgebra.single g r).coeff.sum
          (fun g r => r * toField h2E (l (MonoidAlgebra.single g 1)))
      rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_assoc]

private noncomputable def liftL {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2) : MonoidAlgebra E0 G0 →ₗ[E0] E0 where
  __ := liftLAdd h2E l
  map_smul' r₀ x := liftLAdd_smul h2E l r₀ x

private lemma liftL_single {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2) (g : G0) (r : E0) :
    liftL h2E l (MonoidAlgebra.single g r) = r * toField h2E (l (MonoidAlgebra.single g 1)) := by
  change (MonoidAlgebra.single g r).coeff.sum
      (fun g r => r * toField h2E (l (MonoidAlgebra.single g 1))) = _
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

private lemma liftL_sigmaEG {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2) (u : MonoidAlgebra (ZMod 2) G0) :
    liftL h2E l (sigmaEG h2E u) = toField h2E (l u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, hu₁, hu₂, map_add, map_add]
  | single g c =>
      rw [sigmaEG_single, liftL_single]
      have hcs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ZMod 2) := by
        ext g'
        simp
      rw [hcs, map_smul, smul_eq_mul, map_mul, mul_comm]

private noncomputable def W3 {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0) :
    Submodule E0 (MonoidAlgebra E0 G0) :=
  Submodule.span E0 (sigmaEG h2E '' gensZ2 G0)

private lemma sigmaEG_V0_mem_W3 {E0 G0 : Type} [Field E0] [Group G0] (h2E : (2 : E0) = 0)
    {u : MonoidAlgebra (ZMod 2) G0} (hu : u ∈ V0 G0) : sigmaEG h2E u ∈ W3 h2E := by
  refine Submodule.span_induction (fun t ht => Submodule.subset_span ⟨t, ht, rfl⟩)
    (by rw [map_zero]; exact (W3 h2E).zero_mem)
    (fun a b _ _ ha hb => by rw [map_add]; exact (W3 h2E).add_mem ha hb)
    (fun c a _ ha => by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
      · rw [zero_smul, map_zero]; exact (W3 h2E).zero_mem
      · simpa using ha)
    hu

private lemma W3_le_InCubedNil {E0 G0 : Type} [Field E0] [Group G0]
    (h2E : (2 : E0) = 0)
    (hcomm : ∀ x y : MonoidAlgebra E0 G0, x * y = y * x)
    (hpow4 : ∀ x : MonoidAlgebra E0 G0, augEG E0 G0 x = 0 → x ^ 4 = 0)
    {w : MonoidAlgebra E0 G0} (hw : w ∈ W3 h2E) :
    w ∈ InCubedNil (MonoidAlgebra E0 G0) := by
  have hid : ∀ u w, w ∈ InCubedNil (MonoidAlgebra E0 G0) → u * w ∈ InCubedNil (MonoidAlgebra E0 G0) := by
    intro u w hw
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
      refine AddSubgroup.subset_closure ⟨u * a, b, c, ?_, hb, hc, by simp only [mul_assoc]⟩
      have hcua : Commute u a := hcomm u a
      rw [hcua.mul_pow, ha, mul_zero]
    · rw [mul_zero]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [mul_neg]; exact AddSubgroup.neg_mem _ hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨t, ⟨g₁, g₂, g₃, rfl⟩, rfl⟩
    have hsig : sigmaEG h2E ((MonoidAlgebra.single g₁ (1 : ZMod 2) - 1) *
          (MonoidAlgebra.single g₂ (1 : ZMod 2) - 1) *
          (MonoidAlgebra.single g₃ (1 : ZMod 2) - 1)) =
        (MonoidAlgebra.single g₁ (1 : E0) - 1) * (MonoidAlgebra.single g₂ (1 : E0) - 1) *
          (MonoidAlgebra.single g₃ (1 : E0) - 1) := by
      simp [map_mul, map_sub, map_one, sigmaEG_single]
    rw [hsig]
    refine AddSubgroup.subset_closure ⟨MonoidAlgebra.single g₁ (1 : E0) - 1,
      MonoidAlgebra.single g₂ (1 : E0) - 1, MonoidAlgebra.single g₃ (1 : E0) - 1, ?_, ?_, ?_, rfl⟩
    · exact hpow4 _ (by rw [map_sub, map_one, augEG_single, sub_self])
    · exact hpow4 _ (by rw [map_sub, map_one, augEG_single, sub_self])
    · exact hpow4 _ (by rw [map_sub, map_one, augEG_single, sub_self])
  · exact AddSubgroup.zero_mem _
  · intro x y _ _ hx hy; exact AddSubgroup.add_mem _ hx hy
  · intro r x _ hx
    have hsm : r • x = MonoidAlgebra.single 1 r * x := by
      ext g
      simp
    rw [hsm]
    exact hid _ _ hx

private lemma mem_W3_of_forall_liftL_zero {E0 G0 : Type} [Field E0] [Group G0]
    (h2E : (2 : E0) = 0)
    (b : Module.Basis (Module.Basis.ofVectorSpaceIndex (ZMod 2) (MonoidAlgebra (ZMod 2) G0 ⧸ V0 G0))
      (ZMod 2) (MonoidAlgebra (ZMod 2) G0 ⧸ V0 G0))
    (x : MonoidAlgebra E0 G0)
    (hfx : ∀ i, liftL h2E ((b.coord i).comp (V0 G0).mkQ) x = 0) :
    x ∈ W3 h2E := by
  classical
  let qMap : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] (MonoidAlgebra (ZMod 2) G0 ⧸ V0 G0) :=
    (V0 G0).mkQ
  let f := fun i => (b.coord i).comp qMap
  choose rep hrep using fun i => (V0 G0).mkQ_surjective (b i)
  let S : Finset (Module.Basis.ofVectorSpaceIndex (ZMod 2) (MonoidAlgebra (ZMod 2) G0 ⧸ V0 G0)) :=
    x.coeff.support.biUnion fun g => (b.repr (qMap (MonoidAlgebra.single g 1))).support
  have hdiff : ∀ g ∈ x.coeff.support,
      MonoidAlgebra.single g (1 : ZMod 2) - ∑ i ∈ S, (f i (MonoidAlgebra.single g 1)) • rep i ∈
        V0 G0 := by
    intro g hg
    apply (Submodule.Quotient.mk_eq_zero (V0 G0)).mp
    change qMap (MonoidAlgebra.single g 1 - ∑ i ∈ S, f i (MonoidAlgebra.single g 1) • rep i) = 0
    rw [map_sub, map_sum]
    have hsum_eq : (∑ i ∈ S, qMap (f i (MonoidAlgebra.single g 1) • rep i)) =
        qMap (MonoidAlgebra.single g 1) := by
      have hs1 : (b.repr (qMap (MonoidAlgebra.single g 1))).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun g => (b.repr (qMap (MonoidAlgebra.single g 1))).support) hg
      calc
        ∑ i ∈ S, qMap (f i (MonoidAlgebra.single g 1) • rep i)
            = ∑ i ∈ S, (b.coord i (qMap (MonoidAlgebra.single g 1))) • b i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul, hrep i]
                rfl
        _ = (b.repr (qMap (MonoidAlgebra.single g 1))).sum fun i c => c • b i := by
                rw [Finsupp.sum_of_support_subset (b.repr (qMap (MonoidAlgebra.single g 1))) hs1
                  (fun i c => c • b i) (fun _ _ => zero_smul _ _)]
                rfl
        _ = Finsupp.linearCombination (ZMod 2) b (b.repr (qMap (MonoidAlgebra.single g 1))) :=
                (Finsupp.linearCombination_apply ..).symm
        _ = qMap (MonoidAlgebra.single g 1) := b.linearCombination_repr _
    rw [hsum_eq, sub_self]
  have hx_decomp : x = (∑ g ∈ x.coeff.support, x.coeff g •
      sigmaEG h2E (MonoidAlgebra.single g 1 - ∑ i ∈ S, f i (MonoidAlgebra.single g 1) • rep i)) +
      ∑ i ∈ S, liftL h2E (f i) x • sigmaEG h2E (rep i) := by
    have h1 : x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : E0) := by
      calc
        x = x.coeff.sum MonoidAlgebra.single := (MonoidAlgebra.sum_coeff_single x).symm
        _ = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g 1 := by
            rw [Finsupp.sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            ext g'
            simp [Finsupp.single_apply]
    have hbody : ∀ g : G0,
        x.coeff g • sigmaEG h2E (MonoidAlgebra.single g 1 - ∑ i ∈ S, f i (MonoidAlgebra.single g 1) • rep i) =
          x.coeff g • MonoidAlgebra.single g (1 : E0) -
            ∑ i ∈ S, (x.coeff g * toField h2E (f i (MonoidAlgebra.single g 1))) •
              sigmaEG h2E (rep i) := by
      intro g
      have hsm : sigmaEG h2E (MonoidAlgebra.single g 1 - ∑ i ∈ S, f i (MonoidAlgebra.single g 1) • rep i) =
          MonoidAlgebra.single g (1 : E0) -
            ∑ i ∈ S, toField h2E (f i (MonoidAlgebra.single g 1)) • sigmaEG h2E (rep i) := by
        rw [map_sub, sigmaEG_single, map_one, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcf : f i (MonoidAlgebra.single g 1) • rep i =
            MonoidAlgebra.single 1 (f i (MonoidAlgebra.single g 1)) * rep i := by
          ext g'
          simp
        rw [hcf, map_mul, sigmaEG_single]
        ext g'
        simp
      rw [hsm, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have h2 : ∑ g ∈ x.coeff.support, x.coeff g •
        sigmaEG h2E (MonoidAlgebra.single g 1 - ∑ i ∈ S, f i (MonoidAlgebra.single g 1) • rep i) =
        x - ∑ g ∈ x.coeff.support, ∑ i ∈ S,
          (x.coeff g * toField h2E (f i (MonoidAlgebra.single g 1))) • sigmaEG h2E (rep i) := by
      rw [Finset.sum_congr rfl fun g _ => hbody g, Finset.sum_sub_distrib, ← h1]
    rw [h2, Finset.sum_comm]
    have h3 : (∑ i ∈ S, ∑ g ∈ x.coeff.support,
        (x.coeff g * toField h2E (f i (MonoidAlgebra.single g 1))) • sigmaEG h2E (rep i)) =
        ∑ i ∈ S, liftL h2E (f i) x • sigmaEG h2E (rep i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul]
      rfl
    rw [h3, sub_add_cancel]
  have hsum0 : ∑ i ∈ S, liftL h2E (f i) x • sigmaEG h2E (rep i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hfx i, zero_smul]
  rw [hx_decomp, hsum0, add_zero]
  exact (W3 h2E).sum_mem fun g hg => (W3 h2E).smul_mem _ (sigmaEG_V0_mem_W3 h2E (hdiff g hg))

private lemma liftL_eq_zero_of_mem_InCubedNil {E0 G0 : Type} [Field E0] [Group G0]
    (h2E : (2 : E0) = 0)
    (hcomm : ∀ x y : MonoidAlgebra E0 G0, x * y = y * x)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2)
    (hlV : ∀ u ∈ V0 G0, l u = 0)
    {w : MonoidAlgebra E0 G0} (hw : w ∈ InCubedNil (MonoidAlgebra E0 G0)) :
    liftL h2E l w = 0 := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
    have haug0 : ∀ t : MonoidAlgebra E0 G0, t ^ 4 = 0 → augEG E0 G0 t = 0 := fun t ht => by
      have : augEG E0 G0 t ^ 4 = 0 := by rw [← map_pow, ht, map_zero]
      exact eq_zero_of_pow_eq_zero this
    have decomp_aug : ∀ t : MonoidAlgebra E0 G0, augEG E0 G0 t = 0 →
        t = ∑ g ∈ t.coeff.support, t.coeff g • (MonoidAlgebra.single g 1 - 1) := by
      intro t ht
      have hsum_t : t = ∑ g ∈ t.coeff.support, t.coeff g • MonoidAlgebra.single g (1 : E0) := by
        calc
          t = t.coeff.sum MonoidAlgebra.single := (MonoidAlgebra.sum_coeff_single t).symm
          _ = ∑ g ∈ t.coeff.support, t.coeff g • MonoidAlgebra.single g 1 := by
              rw [Finsupp.sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              ext g'
              simp
      have haug_sum : ∑ g ∈ t.coeff.support, t.coeff g = 0 := by
        have h1 : augEG E0 G0 t = ∑ g ∈ t.coeff.support, t.coeff g := by
          conv_lhs => rw [hsum_t]
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hsc : t.coeff g • MonoidAlgebra.single g (1 : E0) =
              MonoidAlgebra.single g (t.coeff g) := by
            ext g'; simp
          rw [hsc, augEG_single]
        rw [← h1, ht]
      calc
        t = (∑ g ∈ t.coeff.support, t.coeff g • MonoidAlgebra.single g (1 : E0)) -
            (∑ g ∈ t.coeff.support, t.coeff g) • (1 : MonoidAlgebra E0 G0) := by
              rw [← hsum_t, haug_sum, zero_smul, sub_zero]
        _ = ∑ g ∈ t.coeff.support, t.coeff g • (MonoidAlgebra.single g 1 - 1) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun g _ => (smul_sub _ _ _).symm
    rw [decomp_aug a (haug0 a ha), decomp_aug b (haug0 b hb), decomp_aug c (haug0 c hc)]
    rw [Finset.sum_mul (s := a.coeff.support), Finset.sum_mul (s := a.coeff.support), map_sum]
    refine Finset.sum_eq_zero fun g₁ _ => ?_
    rw [mul_assoc, Finset.sum_mul (s := b.coeff.support),
      Finset.mul_sum (s := b.coeff.support), map_sum]
    refine Finset.sum_eq_zero fun g₂ _ => ?_
    rw [Finset.mul_sum (s := c.coeff.support), Finset.mul_sum (s := c.coeff.support), map_sum]
    refine Finset.sum_eq_zero fun g₃ _ => ?_
    rw [← mul_assoc]
    have hsmul_prod : ∀ (r₁ r₂ r₃ : E0) (x₁ x₂ x₃ : MonoidAlgebra E0 G0),
        (r₁ • x₁) * (r₂ • x₂) * (r₃ • x₃) = (r₁ * r₂ * r₃) • (x₁ * x₂ * x₃) := by
      intro r₁ r₂ r₃ x₁ x₂ x₃
      have hs : ∀ (r : E0) (x : MonoidAlgebra E0 G0), r • x = MonoidAlgebra.single 1 r * x :=
        fun r x => by ext g; simp
      rw [hs r₁ x₁, hs r₂ x₂, hs r₃ x₃, hs (r₁ * r₂ * r₃)]
      calc
        MonoidAlgebra.single 1 r₁ * x₁ * (MonoidAlgebra.single 1 r₂ * x₂) *
            (MonoidAlgebra.single 1 r₃ * x₃)
            = (MonoidAlgebra.single 1 r₁ * MonoidAlgebra.single 1 r₂ * MonoidAlgebra.single 1 r₃) *
              (x₁ * x₂ * x₃) := by
              have hc12 : x₁ * MonoidAlgebra.single 1 r₂ = MonoidAlgebra.single 1 r₂ * x₁ := hcomm _ _
              have hc13 : x₁ * x₂ * MonoidAlgebra.single 1 r₃ = MonoidAlgebra.single 1 r₃ * (x₁ * x₂) :=
                hcomm _ _
              rw [← mul_assoc (MonoidAlgebra.single 1 r₁ * x₁),
                mul_assoc (MonoidAlgebra.single 1 r₁) x₁, hc12,
                ← mul_assoc (MonoidAlgebra.single 1 r₁),
                mul_assoc _ x₁ x₂,
                ← mul_assoc _ (MonoidAlgebra.single 1 r₃),
                mul_assoc (MonoidAlgebra.single 1 r₁ * MonoidAlgebra.single 1 r₂) (x₁ * x₂),
                hc13, ← mul_assoc (MonoidAlgebra.single 1 r₁ * MonoidAlgebra.single 1 r₂),
                mul_assoc _ (x₁ * x₂) x₃]
        _ = MonoidAlgebra.single 1 (r₁ * r₂ * r₃) * (x₁ * x₂ * x₃) := by
              simp [MonoidAlgebra.single_mul_single]
    rw [hsmul_prod, map_smul, smul_eq_mul]
    have hsig : ((MonoidAlgebra.single g₁ 1 - 1) * (MonoidAlgebra.single g₂ 1 - 1) *
        (MonoidAlgebra.single g₃ 1 - 1) : MonoidAlgebra E0 G0) =
        sigmaEG h2E ((MonoidAlgebra.single g₁ 1 - 1) * (MonoidAlgebra.single g₂ 1 - 1) *
          (MonoidAlgebra.single g₃ 1 - 1)) := by
      simp [map_mul, map_sub, map_one, sigmaEG_single]
    rw [hsig, liftL_sigmaEG]
    have hmem_V0 : (MonoidAlgebra.single g₁ 1 - 1) * (MonoidAlgebra.single g₂ 1 - 1) *
        (MonoidAlgebra.single g₃ 1 - 1) ∈ V0 G0 :=
      Submodule.subset_span ⟨g₁, g₂, g₃, rfl⟩
    rw [hlV _ hmem_V0, map_zero, mul_zero]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x _ hx; rw [map_neg, hx, neg_zero]

private lemma liftL_sq_is_square {E0 G0 : Type} [Field E0] [Group G0]
    (h2E : (2 : E0) = 0)
    (hcomm : ∀ x y : MonoidAlgebra E0 G0, x * y = y * x)
    (h2EG : (2 : MonoidAlgebra E0 G0) = 0)
    (l : MonoidAlgebra (ZMod 2) G0 →ₗ[ZMod 2] ZMod 2)
    (z : MonoidAlgebra E0 G0) :
    ∃ s : E0, liftL h2E l (z ^ 2) = s ^ 2 := by
  classical
  have hz2 : z ^ 2 = z.coeff.sum fun g r => MonoidAlgebra.single (g * g) (r ^ 2) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ =>
        rw [char2_add_sq h2EG (hcomm z₁ z₂), hz₁, hz₂, MonoidAlgebra.coeff_add]
        rw [Finsupp.sum_add_index (fun _ _ => by simp)
          (fun g _ r₁ r₂ => by
            rw [char2_add_sq h2E (mul_comm r₁ r₂), MonoidAlgebra.single_add])]
    | single g r =>
        simp only [MonoidAlgebra.coeff_single]
        rw [Finsupp.sum_single_index (by simp), sq, sq, MonoidAlgebra.single_mul_single]
  rw [hz2, Finsupp.sum, map_sum]
  refine ⟨∑ g ∈ z.coeff.support, z.coeff g * toField h2E (l (MonoidAlgebra.single (g * g) 1)), ?_⟩
  have hpow2 : ∀ (S : Finset G0) (F : G0 → E0), (∑ g ∈ S, F g) ^ 2 = ∑ g ∈ S, (F g) ^ 2 := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [Finset.sum_insert ha, char2_add_sq h2E (mul_comm _ _), ih, Finset.sum_insert ha]
  rw [hpow2]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [liftL_single, mul_pow]
  congr 1
  exact toField_is_square h2E _

private lemma contradiction_of_single {E0 G0 : Type} [Field E0] [Group G0]
    (φ : A ≃+* MonoidAlgebra E0 G0) : False := by
  classical
  have hcomm_EG : ∀ x y : MonoidAlgebra E0 G0, x * y = y * x := fun x y => by
    have hx := φ.apply_symm_apply x
    have hy := φ.apply_symm_apply y
    rw [← hx, ← hy, ← map_mul, mul_comm (φ.symm x) (φ.symm y), map_mul]
  have h2EG : (2 : MonoidAlgebra E0 G0) = 0 := by
    rw [← map_ofNat φ 2, two_A, map_zero]
  have h2E : (2 : E0) = 0 := by
    rw [← map_ofNat (augEG E0 G0) 2, h2EG, map_zero]
  have hpow4_of_aug : ∀ x : MonoidAlgebra E0 G0, augEG E0 G0 x = 0 → x ^ 4 = 0 := by
    intro x hx
    have hnu : ¬ IsUnit x := by
      rintro ⟨u, rfl⟩
      have h1 : augEG E0 G0 (u : MonoidAlgebra E0 G0) *
          augEG E0 G0 ((u⁻¹ : (MonoidAlgebra E0 G0)ˣ) : MonoidAlgebra E0 G0) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hx, zero_mul] at h1
      exact zero_ne_one h1
    have hnuA : ¬ IsUnit (φ.symm x) := fun hu => hnu (by simpa using hu.map φ.toMonoidHom)
    have h4 := congr_arg φ (pow_four_eq_zero_of_not_isUnit hnuA)
    simpa [map_pow, map_zero] using h4
  let Q := MonoidAlgebra (ZMod 2) G0 ⧸ V0 G0
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  let f := fun i => (b.coord i).comp (V0 G0).mkQ
  have hfV : ∀ i u, u ∈ V0 G0 → f i u = 0 := fun i u hu => by
    change b.coord i ((V0 G0).mkQ u) = 0
    have hq0 : (V0 G0).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero (V0 G0)).mpr hu
    rw [hq0, map_zero]
  let z1 := φ X_A
  let z2 := φ Y_A
  let w1' := φ w1_A
  let w2' := φ w2_A
  let r' := φ (inl y)
  have hw1'_not : w1' ∉ InCubedNil (MonoidAlgebra E0 G0) := by
    rw [← mem_InCubedNil_iff_map φ]
    exact w1_not_mem_InCubedNil
  have hw1'_not_W3 : w1' ∉ W3 h2E := fun h =>
    hw1'_not (W3_le_InCubedNil h2E hcomm_EG hpow4_of_aug h)
  have hi0 : ∃ i0, liftL h2E (f i0) w1' ≠ 0 := by
    by_contra h
    push Not at h
    exact hw1'_not_W3 (mem_W3_of_forall_liftL_zero h2E b w1' h)
  rcases hi0 with ⟨i0, hi0⟩
  have hrw : r' * w1' = w2' := by
    rw [← map_mul, inl_y_mul_w1]
  have hz1_pow4 : z1 ^ 4 = 0 := by
    change (φ X_A) ^ 4 = 0
    rw [← map_pow, X_A_pow_four, map_zero]
  have hw1z : w1' = z1 * z1 := by
    change φ w1_A = φ X_A * φ X_A
    rw [← map_mul, w1_A, sq]
  have haug_r' : augEG E0 G0 r' * liftL h2E (f i0) w1' = liftL h2E (f i0) w2' := by
    have hdiff_aug : augEG E0 G0 (r' - MonoidAlgebra.single 1 (augEG E0 G0 r')) = 0 := by
      rw [map_sub, augEG_single, sub_self]
    have hmem_inc : (r' - MonoidAlgebra.single 1 (augEG E0 G0 r')) * w1' ∈
        InCubedNil (MonoidAlgebra E0 G0) := by
      rw [hw1z, ← mul_assoc]
      exact AddSubgroup.subset_closure ⟨_, z1, z1, hpow4_of_aug _ hdiff_aug, hz1_pow4, hz1_pow4, rfl⟩
    have hsplit : w2' = MonoidAlgebra.single 1 (augEG E0 G0 r') * w1' +
        (r' - MonoidAlgebra.single 1 (augEG E0 G0 r')) * w1' := by
      rw [← hrw, ← add_mul, add_sub_cancel]
    rw [hsplit, map_add,
      liftL_eq_zero_of_mem_InCubedNil h2E hcomm_EG (f i0) (hfV i0) hmem_inc, add_zero]
    have hsm : MonoidAlgebra.single 1 (augEG E0 G0 r') * w1' = augEG E0 G0 r' • w1' := by
      ext g
      simp
    rw [hsm, map_smul, smul_eq_mul]
  obtain ⟨s1, hs1⟩ := liftL_sq_is_square h2E hcomm_EG h2EG (f i0) z1
  obtain ⟨s2, hs2⟩ := liftL_sq_is_square h2E hcomm_EG h2EG (f i0) z2
  have hw1_eq : w1' = z1 ^ 2 := by change φ w1_A = (φ X_A) ^ 2; rw [← map_pow, w1_A]
  have hw2_eq : w2' = z2 ^ 2 := by change φ w2_A = (φ Y_A) ^ 2; rw [← map_pow, w2_A]
  rw [hw1_eq, hs1] at haug_r' hi0
  rw [hw2_eq, hs2] at haug_r'
  have hs10 : s1 ≠ 0 := fun h => hi0 (by simp [h])
  let c0 : E0 := s2 / s1
  have hc0 : c0 ^ 2 = augEG E0 G0 r' := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs10), haug_r']
  let c_EG : MonoidAlgebra E0 G0 := MonoidAlgebra.single 1 c0
  have hc_pow : c_EG ^ 2 = MonoidAlgebra.single 1 (augEG E0 G0 r') := by
    rw [sq, MonoidAlgebra.single_mul_single, one_mul, ← sq, hc0]
  have hcw : c_EG ^ 2 * w1' - w2' ∈ InCubedNil (MonoidAlgebra E0 G0) := by
    rw [hc_pow, ← hrw, ← sub_mul, hw1z, ← mul_assoc]
    have hdiff_aug : augEG E0 G0 (MonoidAlgebra.single 1 (augEG E0 G0 r') - r') = 0 := by
      rw [map_sub, augEG_single, sub_self]
    exact AddSubgroup.subset_closure ⟨_, z1, z1, hpow4_of_aug _ hdiff_aug, hz1_pow4, hz1_pow4, rfl⟩
  rw [mem_InCubedNil_iff_map φ.symm, map_sub, map_mul, map_pow] at hcw
  have hw1s : φ.symm w1' = w1_A := φ.symm_apply_apply w1_A
  have hw2s : φ.symm w2' = w2_A := φ.symm_apply_apply w2_A
  rw [hw1s, hw2s] at hcw
  exact mul_w1_sub_w2_not_mem_InCubedNil (φ.symm c_EG) hcw

private lemma contradiction_of_equiv {ι : Type} {E G : ι → Type}
    [∀ i, Field (E i)] [∀ i, Group (G i)]
    (e : A ≃+* ∀ i : ι, MonoidAlgebra (E i) (G i)) : False := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    have := nontrivial_A
    exact zero_ne_one (e.injective (funext fun i => (h ⟨i⟩).elim))
  let idx0 : ι := Classical.arbitrary ι
  have hsingle_idx : ∀ j : ι, j = idx0 := by
    let p : ∀ i : ι, MonoidAlgebra (E i) (G i) := fun i => if i = idx0 then 1 else 0
    have hp2 : p * p = p := by
      ext i
      by_cases hi : i = idx0 <;> simp [p, hi]
    have hinv : e.symm p * e.symm p = e.symm p := by
      rw [← map_mul, hp2]
    rcases eq_zero_or_one_of_idempotent hinv with h0 | h1
    · exfalso
      have hp0 : p = 0 := by simpa using congr_arg e h0
      have hi0 : (1 : MonoidAlgebra (E idx0) (G idx0)) = 0 := by
        simpa [p] using congr_fun hp0 idx0
      have hc := congr_arg (fun z : MonoidAlgebra (E idx0) (G idx0) => z.coeff 1) hi0
      simp at hc
    · have hp1 : p = 1 := by simpa using congr_arg e h1
      intro j
      by_contra hne_j
      have hj : (0 : MonoidAlgebra (E j) (G j)) = 1 := by
        simpa [p, hne_j] using congr_fun hp1 j
      have hc := congr_arg (fun z : MonoidAlgebra (E j) (G j) => z.coeff 1) hj
      simp at hc
  let proj : (∀ i : ι, MonoidAlgebra (E i) (G i)) ≃+* MonoidAlgebra (E idx0) (G idx0) :=
    { toFun := fun f => f idx0
      invFun := fun x i => cast (by rw [hsingle_idx i]) x
      left_inv := fun f => by
        funext i
        obtain rfl := hsingle_idx i
        rfl
      right_inv := fun x => rfl
      map_mul' := fun f g => rfl
      map_add' := fun f g => rfl }
  exact contradiction_of_single (e.trans proj)

end MonoidAlgebraContradiction

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_352525.main) := by
  intro hmain
  obtain ⟨ι, E, G, hE, hG, ⟨e⟩⟩ :=
    @hmain k_sub K K inferInstance inferInstance inferInstance inferInstance inferInstance
      finiteDimensional_k_K finiteDimensional_k_K
  exact contradiction_of_equiv e

end OMA.Disproof352525

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352525.main) :=
  OMA.Disproof352525.disproof_aux
