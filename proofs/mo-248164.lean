import OMAStatements.S_mo_248164

namespace OMA.S_mo_248164

open scoped TensorProduct
open Polynomial IsLocalRing

private theorem extendedGhost_tmul {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [Algebra ℤ_[p] O] (a : O) (w : WittVector p O) (n : ℕ) :
    letI := padicWittAlgebra p O
    extendedGhost p O (a ⊗ₜ[ℤ_[p]] w) n = a * WittVector.ghostComponent n w := by
  rfl

private noncomputable def cubic {R : Type*} [CommRing R] (a : R) : R[X] :=
  X ^ 3 - C a

private theorem cubic_monic {R : Type*} [CommRing R] (a : R) : (cubic a).Monic :=
  monic_X_pow_sub_C a (by decide)

private theorem cubic_degree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (cubic a).natDegree = 3 :=
  natDegree_X_pow_sub_C

private theorem cubic_root_cube {R : Type*} [CommRing R] (a : R) :
    AdjoinRoot.root (cubic a) ^ 3 = algebraMap R (AdjoinRoot (cubic a)) a := by
  have h := AdjoinRoot.eval₂_root (cubic a)
  change eval₂ (AdjoinRoot.of (cubic a)) (AdjoinRoot.root (cubic a)) (X ^ 3 - C a) = 0 at h
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

private theorem cubic_repr {R : Type*} [CommRing R] [Nontrivial R] {a : R}
    (x : AdjoinRoot (cubic a)) :
    ∃ u v w : R, x = algebraMap R _ u + algebraMap R _ v * AdjoinRoot.root (cubic a) +
      algebraMap R _ w * AdjoinRoot.root (cubic a) ^ 2 := by
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    let f := cubic a
    let rem := q %ₘ f
    have hdeg : f.degree ≤ (3 : ℕ) := by
      rw [degree_eq_natDegree (cubic_monic a).ne_zero, cubic_degree]
    have hs : (∑ j : Fin 3, monomial (j : ℕ) (rem.coeff j)) = rem :=
      sum_modByMonic_coeff (cubic_monic a) hdeg
    rw [Fin.sum_univ_three] at hs
    have hk := congrArg (AdjoinRoot.mk f) hs
    have he : AdjoinRoot.mk f rem = AdjoinRoot.mk f q :=
      AdjoinRoot.mk_leftInverse (cubic_monic a) (AdjoinRoot.mk f q)
    refine ⟨rem.coeff 0, rem.coeff 1, rem.coeff 2, ?_⟩
    rw [← he, ← hk]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ← C_mul_X_pow_eq_monomial,
      map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, pow_zero, pow_one, mul_one]
    rfl

section Example

variable [Fact (Nat.Prime 2)]

private abbrev O₂ := AdjoinRoot (cubic (2 : ℤ_[2]))

private noncomputable def π₂ : O₂ := AdjoinRoot.root (cubic (2 : ℤ_[2]))

private theorem π₂_cube : π₂ ^ 3 = (2 : O₂) := by
  simpa only [π₂, map_ofNat] using cubic_root_cube (2 : ℤ_[2])

private theorem cubic_irreducible : Irreducible (cubic (2 : ℤ_[2])) := by
  let I := maximalIdeal ℤ_[2]
  have hm := cubic_monic (2 : ℤ_[2])
  have hd := cubic_degree (2 : ℤ_[2])
  have hE : (cubic (2 : ℤ_[2])).IsEisensteinAt I := by
    refine hm.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal _).ne_top ?_ ?_
    · intro n hn
      have hn3 : n ≠ 3 := (hd ▸ hn).ne
      rw [cubic, coeff_sub, coeff_X_pow, if_neg hn3]
      by_cases h : n = 0
      · subst n
        rw [coeff_C_zero, zero_sub]
        rw [neg_mem_iff]
        rw [show I = Ideal.span {(2 : ℤ_[2])} from PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.subset_span (by simp)
      · rw [coeff_C_of_ne_zero h, sub_zero]
        exact Ideal.zero_mem _
    · rw [show I = Ideal.span {(2 : ℤ_[2])} from PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rw [cubic, coeff_sub, coeff_X_pow, if_neg (by decide : (0 : ℕ) ≠ 3),
        coeff_C_zero, zero_sub, dvd_neg]
      have hn := PadicInt.pow_p_dvd_int_iff (p := 2) (n := 2) (2 : ℤ)
      norm_num at hn ⊢
      exact hn
  exact hE.irreducible (maximalIdeal.isMaximal _).isPrime hm.isPrimitive (hd ▸ by decide)

private theorem O₂_domain : IsDomain O₂ :=
  AdjoinRoot.isDomain_of_prime cubic_irreducible.prime

private theorem O₂_injective : Function.Injective (algebraMap ℤ_[2] O₂) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (cubic_monic (2 : ℤ_[2])).ne_zero, cubic_degree]
  decide

private theorem toZMod_two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  rw [map_ofNat]
  exact ZMod.natCast_self 2

private noncomputable def residue₂ : O₂ →+* ZMod 2 :=
  AdjoinRoot.lift PadicInt.toZMod 0 (by simp [cubic, toZMod_two])

private theorem residue₂_algebraMap (a : ℤ_[2]) :
    residue₂ (algebraMap ℤ_[2] O₂ a) = PadicInt.toZMod a :=
  AdjoinRoot.lift_of _

private theorem residue₂_π₂ : residue₂ π₂ = 0 :=
  AdjoinRoot.lift_root _

private theorem residue₂_surjective : Function.Surjective residue₂ := by
  intro a
  exact ⟨(a.val : O₂), (map_natCast residue₂ _).trans (ZMod.natCast_zmod_val a)⟩

private theorem residue₂_ker : RingHom.ker residue₂ = Ideal.span {π₂} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, c, hr⟩ := cubic_repr x
    change x = algebraMap ℤ_[2] O₂ a + algebraMap ℤ_[2] O₂ b * π₂ +
      algebraMap ℤ_[2] O₂ c * π₂ ^ 2 at hr
    have ha : PadicInt.toZMod a = 0 := by
      rw [RingHom.mem_ker, hr] at hx
      simpa only [map_add, map_mul, map_pow, residue₂_algebraMap, residue₂_π₂,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hx
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at ha
    obtain ⟨d, hd⟩ := ha
    refine Ideal.mem_span_singleton.mpr ⟨π₂ ^ 2 * algebraMap ℤ_[2] O₂ d +
      algebraMap ℤ_[2] O₂ b + algebraMap ℤ_[2] O₂ c * π₂, ?_⟩
    rw [hr, hd, map_mul, Nat.cast_ofNat, map_ofNat, ← π₂_cube]
    ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr residue₂_π₂

private theorem O₂_local [Module.Finite ℤ_[2] O₂] : IsLocalRing O₂ := by
  refine IsLocalRing.of_unique_max_ideal ⟨Ideal.span {π₂}, ?_, ?_⟩
  · rw [← residue₂_ker]
    exact RingHom.ker_isMaximal_of_surjective residue₂ residue₂_surjective
  · intro q hq
    have hcomap : q.comap (algebraMap ℤ_[2] O₂) = maximalIdeal ℤ_[2] :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q)
    have htwo : (2 : O₂) ∈ q := by
      have h : (2 : ℤ_[2]) ∈ q.comap (algebraMap ℤ_[2] O₂) := by
        rw [hcomap, PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.subset_span (by simp)
      change (algebraMap ℤ_[2] O₂) (2 : ℤ_[2]) ∈ q at h
      rwa [map_ofNat] at h
    have hπ : π₂ ∈ q := hq.isPrime.pow_mem_iff_mem 3 (by decide) |>.mp (π₂_cube.symm ▸ htwo)
    exact ((residue₂_ker ▸ RingHom.ker_isMaximal_of_surjective residue₂ residue₂_surjective :
      (Ideal.span {π₂}).IsMaximal).eq_of_le hq.ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ))).symm

private theorem O₂_maximal [IsLocalRing O₂] : Ideal.span {π₂} = maximalIdeal O₂ := by
  rw [← residue₂_ker]
  exact eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective residue₂ residue₂_surjective)

private theorem O₂_dvr [IsDomain O₂] [IsLocalRing O₂] : IsDiscreteValuationRing O₂ := by
  have h : ¬ IsField O₂ := by
    rw [isField_iff_maximalIdeal_eq, ← O₂_maximal]
    intro he
    have hz : π₂ = 0 := by
      have hp : π₂ ∈ Ideal.span {π₂} := Ideal.subset_span (by simp)
      rw [he, Ideal.mem_bot] at hp
      exact hp
    have htwo : (2 : O₂) ≠ 0 := by
      intro hh
      apply two_ne_zero (α := ℤ_[2])
      apply O₂_injective
      rwa [map_ofNat, map_zero]
    exact htwo (by simpa [hz] using π₂_cube.symm)
  have hp : (maximalIdeal O₂).IsPrincipal := by
    rw [← O₂_maximal]
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE O₂ h).out 4 0).mp hp

private theorem O₂_residue_surjective [IsLocalRing O₂] :
    Function.Surjective ((IsLocalRing.residue O₂).comp (algebraMap ℤ_[2] O₂)) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, c, hy⟩ := cubic_repr y
  refine ⟨a, ?_⟩
  have hπ : IsLocalRing.residue O₂ π₂ = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← O₂_maximal]
    exact Ideal.subset_span (by simp)
  change y = algebraMap ℤ_[2] O₂ a + algebraMap ℤ_[2] O₂ b * π₂ +
    algebraMap ℤ_[2] O₂ c * π₂ ^ 2 at hy
  change (IsLocalRing.residue O₂) (algebraMap ℤ_[2] O₂ a) = (IsLocalRing.residue O₂) y
  rw [hy]
  simp only [map_add, map_mul, map_pow, hπ, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero]

/-- Reduction modulo 2, with t³ = 0. -/
private abbrev R₂ := AdjoinRoot (cubic (0 : ZMod 2))

private noncomputable def t : R₂ := AdjoinRoot.root (cubic (0 : ZMod 2))

private noncomputable def i : ZMod 2 →+* R₂ := algebraMap (ZMod 2) R₂

private theorem t_cube : t ^ 3 = 0 := by
  simpa only [t, map_zero] using cubic_root_cube (0 : ZMod 2)

private theorem two_R₂ : (2 : R₂) = 0 := by
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simpa only [map_ofNat, map_zero] using congrArg i h

private noncomputable def reduce₂ : O₂ →+* R₂ :=
  AdjoinRoot.lift (i.comp PadicInt.toZMod) t (by
    simp [cubic, t_cube, toZMod_two])

private theorem reduce₂_π₂ : reduce₂ π₂ = t :=
  AdjoinRoot.lift_root _

private noncomputable def coefficient (n : ℕ) : R₂ →+ ZMod 2 :=
  ((Polynomial.lcoeff (ZMod 2) n).comp
    (AdjoinRoot.modByMonicHom (cubic_monic (0 : ZMod 2)))).toAddMonoidHom

private theorem coefficient_form (a b c : ZMod 2) (n : ℕ) :
    coefficient n (i a + i b * t + i c * t ^ 2) =
      ((C a + C b * X + C c * X ^ 2 : (ZMod 2)[X])).coeff n := by
  let q : (ZMod 2)[X] := C a + C b * X + C c * X ^ 2
  let f := cubic (0 : ZMod 2)
  have hq : AdjoinRoot.mk f q = i a + i b * t + i c * t ^ 2 := by
    simp only [q, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  rw [← hq]
  change (AdjoinRoot.modByMonicHom (cubic_monic (0 : ZMod 2)) (AdjoinRoot.mk f q)).coeff n = q.coeff n
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (cubic_monic (0 : ZMod 2))).mpr]
  change q.degree < f.degree
  rw [degree_eq_natDegree (cubic_monic (0 : ZMod 2)).ne_zero, cubic_degree]
  unfold q
  compute_degree
  norm_num

private theorem coefficient_one (a b c : ZMod 2) :
    coefficient 1 (i a + i b * t + i c * t ^ 2) = b := by
  simp [coefficient_form, coeff_add]

private theorem coefficient_two (a b c : ZMod 2) :
    coefficient 2 (i a + i b * t + i c * t ^ 2) = c := by
  simp [coefficient_form, coeff_add]

private noncomputable def obstruction : (ℕ → R₂) →+ ZMod 2 where
  toFun g := coefficient 1 (g 0 + g 1) + coefficient 2 (g 1 + g 2)
  map_zero' := by simp
  map_add' g h := by
    simp only [Pi.add_apply, map_add]
    abel

private theorem squares (a b c : ZMod 2) :
    (i a + i b * t + i c * t ^ 2) ^ 2 = i a + i b * t ^ 2 := by
  have hs (z : ZMod 2) : i z ^ 2 = i z := by
    rw [← map_pow, ZMod.pow_card]
  calc
    _ = i a ^ 2 + i b ^ 2 * t ^ 2 + i c ^ 2 * t * t ^ 3 := by
      have h := two_R₂
      linear_combination h * (i a * i b * t + i a * i c * t ^ 2 + i b * i c * t ^ 3)
    _ = _ := by rw [hs, hs, t_cube, mul_zero, add_zero]

private theorem annihilates (r x : R₂) :
    coefficient 1 (r * x + r * x ^ 2) + coefficient 2 (r * x ^ 2 + r * x ^ 4) = 0 := by
  obtain ⟨a, b, c, hx⟩ := cubic_repr x
  obtain ⟨d, e, f, hr⟩ := cubic_repr r
  change x = i a + i b * t + i c * t ^ 2 at hx
  change r = i d + i e * t + i f * t ^ 2 at hr
  have h2 : x ^ 2 = i a + i b * t ^ 2 := by
    rw [hx]
    exact squares a b c
  have h4 : x ^ 4 = i a := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h2]
    simpa only [map_zero, zero_mul, zero_add, add_zero] using squares a 0 b
  have hdup (y : R₂) : y + y = 0 := by rw [← two_mul, two_R₂, zero_mul]
  have h₁ : x + x ^ 2 = i b * t + i (c + b) * t ^ 2 := by
    rw [h2, hx, map_add]
    linear_combination hdup (i a)
  have h₂ : x ^ 2 + x ^ 4 = i b * t ^ 2 := by
    rw [h2, h4]
    linear_combination hdup (i a)
  have h₃ : r * (i b * t + i (c + b) * t ^ 2) =
      i 0 + i (d * b) * t + i (d * (c + b) + e * b) * t ^ 2 := by
    rw [hr]
    simp only [map_zero, zero_add, map_add, map_mul]
    linear_combination t_cube * (i e * (i c + i b) + i f * i b + i f * (i c + i b) * t)
  have h₄ : r * (i b * t ^ 2) = i 0 + i 0 * t + i (d * b) * t ^ 2 := by
    rw [hr]
    simp only [map_zero, zero_mul, zero_add, map_mul]
    linear_combination t_cube * (i e * i b + i f * i b * t)
  rw [← mul_add, ← mul_add, h₁, h₂, h₃, h₄, coefficient_one, coefficient_two, ← two_mul]
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

private theorem ghost_reduce {O : Type*} [CommRing O] (f : O →+* R₂)
    (w : WittVector 2 O) (n : ℕ) :
    f (WittVector.ghostComponent n w) = (f (w.coeff 0)) ^ 2 ^ n := by
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, map_mul, map_pow,
    map_natCast]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [two_R₂, zero_pow hj]
  · simp

private theorem obstruction_target {O : Type*} [CommRing O] (f : O →+* R₂)
    (π : O) (hπ : f π = t) :
    obstruction (fun n : ℕ => f (π ^ (2 ^ (n + 1) - 1))) = 1 := by
  change coefficient 1 (f (π ^ 1) + f (π ^ 3)) +
    coefficient 2 (f (π ^ 3) + f (π ^ 7)) = 1
  have h7 : t ^ 7 = 0 := by
    rw [show (7 : ℕ) = 3 + 4 by decide, pow_add, t_cube, zero_mul]
  simp only [map_pow, hπ, pow_one, t_cube, h7, add_zero, map_zero]
  have h := coefficient_one 0 1 0
  simpa only [map_zero, map_one, one_mul, zero_add, zero_mul, add_zero] using h

private theorem obstruction_generator (a x : R₂) :
    obstruction (fun n => a * x ^ 2 ^ n) = 0 := by
  simpa only [obstruction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_zero, pow_one,
    show (2 : ℕ) ^ 2 = 4 by decide] using annihilates a x

private theorem obstruction_image {O : Type*} [CommRing O] [Algebra ℤ_[2] O]
    (f : O →+* R₂) :
    letI := padicWittAlgebra 2 O
    ∀ z : O ⊗[ℤ_[2]] WittVector 2 O,
      obstruction (fun n => f (extendedGhost 2 O z n)) = 0 := by
  let := padicWittAlgebra 2 O
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    have h : (fun n => f (extendedGhost 2 O 0 n)) = 0 := by
      funext n
      rw [map_zero]
      exact map_zero f
    rw [h, map_zero]
  | tmul a w =>
    have h :
        (fun n => f (extendedGhost 2 O (a ⊗ₜ[ℤ_[2]] w) n)) =
          (fun n => f a * (f (w.coeff 0)) ^ 2 ^ n) := by
      funext n
      rw [extendedGhost_tmul, map_mul, ghost_reduce]
    rw [h]
    exact obstruction_generator _ _
  | add x y hx hy =>
    have h :
        (fun n => f (extendedGhost 2 O (x + y) n)) =
          (fun n => f (extendedGhost 2 O x n)) +
          (fun n => f (extendedGhost 2 O y n)) := by
      funext n
      simp
    rw [h, map_add, hx, hy, add_zero]

end Example

end OMA.S_mo_248164

open OMA.S_mo_248164 IsLocalRing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248164.main) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsDomain O₂ := O₂_domain
  let : Module.Finite ℤ_[2] O₂ := (cubic_monic _).finite_adjoinRoot
  let : IsLocalRing O₂ := O₂_local
  let : IsDiscreteValuationRing O₂ := O₂_dvr
  intro h
  let L := ULift O₂
  let e : L ≃ₐ[ℤ_[2]] O₂ := ULift.algEquiv
  let : IsDomain L := e.injective.isDomain e.toRingEquiv
  let : Module.Finite ℤ_[2] L := Module.Finite.equiv e.toLinearEquiv.symm
  let : IsDiscreteValuationRing L :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  let π : L := e.symm π₂
  have hπ : Ideal.span {π} = maximalIdeal L := by
    rw [← map_ringEquiv_maximalIdeal e.symm.toRingEquiv, ← O₂_maximal,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hinj : Function.Injective (algebraMap ℤ_[2] L) := by
    intro a b hab
    apply O₂_injective
    simpa only [e.commutes] using congrArg e hab
  have hres : Function.Surjective ((residue L).comp (algebraMap ℤ_[2] L)) := by
    let eRes := ResidueField.mapEquiv e.toRingEquiv
    intro x
    obtain ⟨a, ha⟩ := O₂_residue_surjective (eRes x)
    refine ⟨a, eRes.injective ?_⟩
    change ResidueField.map e.toRingEquiv (residue L (algebraMap ℤ_[2] L a)) = eRes x
    rw [ResidueField.map_residue]
    exact (congrArg (residue O₂) (e.commutes a)).trans ha
  let f := reduce₂.comp e.toRingEquiv.toRingHom
  have hf : f π = t := by
    change reduce₂ (e (e.symm π₂)) = t
    rw [e.apply_symm_apply, reduce₂_π₂]
  obtain ⟨z, hz⟩ := h 2 L hinj hres π hπ
  have he := congrArg (fun g : ℕ → L => obstruction (fun n => f (g n))) hz
  exact zero_ne_one ((obstruction_image f z).symm.trans (he.trans (obstruction_target f π hf)))
