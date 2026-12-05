import OMAStatements.S_mo_300412

private abbrev Q2 := QuadraticAlgebra ℤ_[2] (2 : ℤ_[2]) 0

private lemma norm_two_mul_lt_one (w : ℤ_[2]) : ‖(2 : ℤ_[2]) * w‖ < 1 := by
  rw [norm_mul]
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 2))
  have hw : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  rw [h2]
  linarith

private lemma isUnit_one_add_two_mul (w : ℤ_[2]) : IsUnit (1 + (2 : ℤ_[2]) * w) := by
  rw [PadicInt.isUnit_iff]
  have hlt : ‖(2 : ℤ_[2]) * w‖ < 1 := norm_two_mul_lt_one w
  have hne : ‖(1 : ℤ_[2])‖ ≠ ‖(2 : ℤ_[2]) * w‖ := by
    rw [norm_one]
    exact ne_of_gt hlt
  rw [PadicInt.norm_add_eq_max_of_ne hne, norm_one]
  exact max_eq_left (le_of_lt hlt)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300412.main) := by
  intro hmain
  let two : Q2 := ((2 : ℕ) : Q2)
  let mk : Q2 →+* Q2 ⧸ Ideal.span {two} := Ideal.Quotient.mk (Ideal.span {two})
  let ω : Q2 := ⟨0, 1⟩
  let Ibar : Ideal (Q2 ⧸ Ideal.span {two}) := Ideal.span {mk ω}
  have hIbar_ne : Ibar ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q2 ⧸ Ideal.span {two}) ∈ Ibar := by
      rw [htop]
      exact Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp h1 with ⟨q, hq⟩
    rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
    have h0 : mk (1 - ω * y) = 0 := by
      rw [map_sub, map_one, map_mul, hq, sub_self]
    have hmem : 1 - ω * y ∈ Ideal.span {two} := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨z, hz⟩
    have hre := congrArg QuadraticAlgebra.re hz
    simp only [two, ω, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul,
      mul_one, zero_add] at hre
    simp only [Nat.cast_ofNat] at hre
    have heq : (1 : ℤ_[2]) = (2 : ℤ_[2]) * (z.re + y.im) := by
      linear_combination hre
    have hlt := norm_two_mul_lt_one (z.re + y.im)
    rw [← heq, norm_one] at hlt
    linarith
  obtain ⟨I, hmap, h2not⟩ := @hmain 2 ⟨Nat.prime_two⟩ Q2 _ _ inferInstance Ibar hIbar_ne
  have hmem_map : mk ω ∈ I.map mk := by
    rw [hmap]
    exact Ideal.subset_span (Set.mem_singleton (mk ω))
  rcases (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hmem_map with
    ⟨x, hxI, hmkx⟩
  have hsub : x - ω ∈ Ideal.span {two} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmkx, sub_self])
  rcases Ideal.mem_span_singleton.mp hsub with ⟨z, hz⟩
  have hx_eq : x = ⟨2 * z.re, 1 + 2 * z.im⟩ := by
    have hre := congrArg QuadraticAlgebra.re hz
    have him := congrArg QuadraticAlgebra.im hz
    simp only [two, ω, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      sub_zero, zero_mul, add_zero] at hre him
    simp only [Nat.cast_ofNat] at hre him
    ext
    · linear_combination hre
    · linear_combination him
  let u : Q2 := ⟨2 * z.re ^ 2 + (1 + 2 * z.im) ^ 2, 2 * z.re * (1 + 2 * z.im)⟩
  have hsq : x * x = two * u := by
    rw [hx_eq]
    ext <;>
      simp only [two, u, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;>
      simp only [Nat.cast_ofNat] <;>
      ring
  have hunorm : u.norm = 1 + (2 : ℤ_[2]) *
      (2 * z.re ^ 4 - 2 * z.re ^ 2 * (1 + 2 * z.im) ^ 2 +
        4 * (z.im + z.im ^ 2) + 8 * (z.im + z.im ^ 2) ^ 2) := by
    simp only [QuadraticAlgebra.norm_def, u]
    ring
  have hu : IsUnit u :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hunorm]; exact isUnit_one_add_two_mul _)
  rcases hu with ⟨u', hu'⟩
  have h2mem : two ∈ I := by
    have hxx : x * x ∈ I := I.mul_mem_left x hxI
    have hmul : (x * x) * ((u'⁻¹ : Q2ˣ) : Q2) ∈ I := I.mul_mem_right ((u'⁻¹ : Q2ˣ) : Q2) hxx
    rw [hsq, ← hu', mul_assoc, Units.mul_inv, mul_one] at hmul
    exact hmul
  exact h2not h2mem
