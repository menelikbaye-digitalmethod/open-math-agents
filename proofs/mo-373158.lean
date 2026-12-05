import OMAStatements.S_mo_373158

-- Problem: Division rings with finitely generated group of units (MathOverflow 373158)
-- Upstream: statements/mo-373158.lean (declaration OMA.S_mo_373158.main)
-- Credit: @yhay81
-- Proof: every nonzero element of K is a product of the finitely many generators of the unit
-- group, so K is a finitely generated Z-algebra. By Zariski's lemma over the Jacobson ring Z,
-- K is a finitely generated Z-module, hence integral over Z, so the kernel of Z -> K is a
-- maximal ideal of Z and is not zero. Thus some n > 0 kills K, and a finitely generated torsion
-- abelian group is finite.

namespace OMA.P373158

theorem int_jacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    ext x
    rw [Ideal.mem_jacobson_bot, Ideal.mem_bot]
    constructor
    · intro hx
      by_contra hx0
      have hu := hx x
      rw [Int.isUnit_iff] at hu
      have hpos : 0 < x * x := mul_self_pos.2 hx0
      rcases hu with h1 | h1 <;> nlinarith
    · rintro rfl y
      simp
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

end OMA.P373158

open OMA.P373158 in
theorem OMA.solution : type_of% @OMA.S_mo_373158.main := by
  intro K _ hfg
  classical
  obtain ⟨S, hS⟩ := (Group.fg_iff_monoid_fg.1 hfg).fg_top
  have key : ∀ u : Kˣ, u ∈ Submonoid.closure (S : Set Kˣ) →
      (u : K) ∈ Algebra.adjoin ℤ (↑(S.image (fun v : Kˣ => (v : K))) : Set K) := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem y hy =>
      apply Algebra.subset_adjoin
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨y, hy, rfl⟩
    | one => simp [Subalgebra.one_mem]
    | mul a b _ _ ha hb => simpa using Subalgebra.mul_mem _ ha hb
  have hft : Algebra.FiniteType ℤ K := by
    refine ⟨⟨S.image (fun v : Kˣ => (v : K)), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    · have hu : Units.mk0 x hx ∈ Submonoid.closure (S : Set Kˣ) := by rw [hS]; trivial
      simpa using key _ hu
  have := int_jacobson
  have hfin : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℤ, n ≠ 0 ∧ (n : K) = 0 := by
    by_contra hcon
    have hbot : Ideal.comap (algebraMap ℤ K) ⊥ = ⊥ := by
      ext m
      simp only [Ideal.mem_comap, Ideal.mem_bot, algebraMap_int_eq, eq_intCast]
      constructor
      · intro h
        by_contra hm
        exact hcon ⟨m, hm, h⟩
      · intro h; rw [h, Int.cast_zero]
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ) (⊥ : Ideal K)
    rw [hbot] at hmax
    have h2 : Ideal.span ({2} : Set ℤ) ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
      omega
    have h3 := hmax.eq_of_le h2 bot_le
    have h4 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
      rw [h3]; exact Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h4
    omega
  have h1 : ((n.natAbs : ℤ) : K) = 0 := by
    rw [Int.natCast_natAbs]
    rcases abs_choice n with h | h <;> rw [h] <;> simp [hn]
  have h1' : (n.natAbs : K) = 0 := by rw [← Int.cast_natCast]; exact h1
  have hfg' : AddGroup.FG K := Module.Finite.iff_addGroup_fg.1 hfin
  have htors : IsAddTorsion K := fun x => by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨n.natAbs, Int.natAbs_pos.2 hn0, ?_⟩
    rw [nsmul_eq_mul, h1', zero_mul]
  exact AddCommGroup.finite_of_fg_isAddTorsion K htors
