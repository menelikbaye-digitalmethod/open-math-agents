import OMAStatements.S_arxiv_2611_06983

-- Problem: arxiv-2611.06983 (statement written in this run, statements/arxiv-2611.06983.lean)
-- Credit: @julianibarz

open scoped BigOperators

namespace OMA.Euler06983

open OMA.S_arxiv_2611_06983

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A}

theorem dual_coordinate (hd : IsDual f b d) (x : A) (i : ι) :
    f (x * d i) = b.repr x i := by
  unfold IsDual at hd
  conv_lhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hd]
  simp [smul_eq_mul, mul_ite]

theorem dual_separates (hd : IsDual f b d) {x : A} (hx : ∀ y : A, f (x * y) = 0) :
    x = 0 := by
  apply b.repr.injective
  ext i
  rw [← dual_coordinate hd, hx, map_zero, Finsupp.zero_apply]

theorem euler_trace (hd : IsDual f b d) (a : A) :
    f (euler b d * a) = Algebra.trace ℂ A a := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, euler,
    Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change f (b i * d i * a) = b.repr (a * b i) i
  rw [← dual_coordinate hd]
  congr 1
  ac_rfl

theorem trace_zero_on_maximalIdeal [Module.Finite ℂ A] [IsLocalRing A]
    {y : A} (hy : y ∈ IsLocalRing.maximalIdeal A) : Algebra.trace ℂ A y = 0 := by
  let : IsArtinianRing A := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ A)
  have hnil : IsNilpotent y := by
    apply mem_nilradical.mp
    rw [nilradical, ← IsArtinianRing.jacobson_eq_radical]
    change y ∈ (⊥ : Ideal A).jacobson
    rwa [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
  rw [Algebra.trace_apply, ← isNilpotent_iff_eq_zero]
  exact LinearMap.isNilpotent_trace_of_isNilpotent (hnil.map (Algebra.lmul ℂ A))

theorem exists_scalar_sub_mem [Module.Finite ℂ A] [IsLocalRing A] (x : A) :
    ∃ c : ℂ, x - algebraMap ℂ A c ∈ IsLocalRing.maximalIdeal A := by
  let m := IsLocalRing.maximalIdeal A
  let := Ideal.Quotient.field m
  have hsurj : Function.Surjective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk m x)
  refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact hc.symm

theorem local_socle (hd : IsDual f b d) [IsLocalRing A]
    (hfe : f (euler b d) = Module.finrank ℂ A) :
    {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
        (Submodule.span ℂ {euler b d} : Set A) ∧
      (¬ Nonempty (A ≃ₐ[ℂ] ℂ) →
        euler b d ∈ IsLocalRing.maximalIdeal A ∧ euler b d ^ 2 = 0) := by
  let : Module.Finite ℂ A := Module.Finite.of_basis b
  let m := IsLocalRing.maximalIdeal A
  let e := euler b d
  have he : ∀ y ∈ m, e * y = 0 := by
    intro y hy
    apply dual_separates hd
    intro z
    rw [mul_assoc, euler_trace hd]
    exact trace_zero_on_maximalIdeal (m.mul_mem_right z hy)
  have hfe_ne : f e ≠ 0 := by
    exact hfe ▸ Nat.cast_ne_zero.mpr (Module.finrank_pos : 0 < Module.finrank ℂ A).ne'
  constructor
  · ext x
    change (∀ y ∈ m, x * y = 0) ↔ x ∈ Submodule.span ℂ {e}
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx
      let c := f x / f e
      have hcz : f (x - c • e) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfe_ne, sub_self]
      refine ⟨c, (sub_eq_zero.mp (dual_separates hd (x := x - c • e) ?_)).symm⟩
      intro y
      obtain ⟨a, ha⟩ := exists_scalar_sub_mem y
      have hm : (x - c • e) * (y - algebraMap ℂ A a) = 0 := by
        simp [sub_mul, hx _ ha, he _ ha]
      rw [mul_sub, sub_eq_zero] at hm
      rw [hm, mul_comm _ (algebraMap ℂ A a), ← Algebra.smul_def, map_smul, hcz, smul_zero]
    · rintro ⟨c, rfl⟩ y hy
      rw [smul_mul_assoc, he y hy, smul_zero]
  · intro h
    have hm : m ≠ ⊥ := by
      intro hbot
      apply h
      refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨FaithfulSMul.algebraMap_injective ℂ A, ?_⟩).symm⟩
      intro x
      obtain ⟨a, ha⟩ := exists_scalar_sub_mem x
      change x - algebraMap ℂ A a ∈ m at ha
      rw [hbot, Ideal.mem_bot, sub_eq_zero] at ha
      exact ⟨a, ha.symm⟩
    have hem : e ∈ m := by
      by_contra hn
      have hu := IsLocalRing.notMem_maximalIdeal.mp hn
      apply hm
      apply le_antisymm _ bot_le
      intro y hy
      exact Ideal.mem_bot.mpr (hu.mul_left_cancel (by rw [he y hy, mul_zero]))
    exact ⟨hem, by rw [pow_two, he e hem]⟩

end OMA.Euler06983

open OMA.S_arxiv_2611_06983 OMA.Euler06983

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06983.main := by
  intro A _ _ ι _ _ f b d hd
  dsimp only
  have hfe : f (euler b d) = Module.finrank ℂ A := by
    simpa using (euler_trace hd (1 : A)).trans
      (by simpa using Algebra.trace_algebraMap (R := ℂ) (S := A) (1 : ℂ))
  refine ⟨?_, euler_trace hd, hfe, local_socle hd hfe⟩
  intro κ _ _ c g hg
  apply sub_eq_zero.mp
  apply dual_separates hd
  intro y
  rw [sub_mul, map_sub, euler_trace hd, euler_trace hg, sub_self]
