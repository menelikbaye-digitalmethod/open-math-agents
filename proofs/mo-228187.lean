import OMAStatements.S_mo_228187

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_228187_proof

open TrivSqZeroExt

local instance : Module ℤᵐᵒᵖ ℚ where
  smul a q := a.unop • q
  one_smul q := one_zsmul q
  mul_smul a b q := by
    change (a * b).unop • q = a.unop • (b.unop • q)
    rw [MulOpposite.unop_mul, mul_comm, mul_smul]
  smul_zero a := smul_zero a.unop
  smul_add a x y := smul_add a.unop x y
  add_smul a b x := add_smul a.unop b.unop x
  zero_smul x := zero_zsmul x

local instance : IsCentralScalar ℤ ℚ := ⟨fun _ _ => rfl⟩

abbrev R := TrivSqZeroExt ℤ ℚ

private abbrev instCommRingR : CommRing R := inferInstance

private lemma snd_mul_eq (x y : R) :
    (x * y).snd = (x.fst : ℚ) * y.snd + (y.fst : ℚ) * x.snd := by
  simp [TrivSqZeroExt.snd_mul, zsmul_eq_mul]

private lemma mem_nonZeroDivisors_iff (x : R) :
    x ∈ nonZeroDivisors R ↔ x.fst ≠ 0 := by
  constructor
  · intro hx h0
    have hmul : x * (inr 1 : R) = 0 := by
      ext
      · simp [h0]
      · simp [h0]
    have h1 : (inr 1 : R) = 0 := (mem_nonZeroDivisors_iff_left.mp hx) _ hmul
    have := congr_arg TrivSqZeroExt.snd h1
    simp at this
  · intro hx
    rw [mem_nonZeroDivisors_iff_left]
    intro y hy
    have hfst : y.fst = 0 := by
      have h1 := congr_arg TrivSqZeroExt.fst hy
      simp only [fst_mul, fst_zero, mul_eq_zero] at h1
      exact h1.resolve_left hx
    have hsnd : y.snd = 0 := by
      have h2 := congr_arg TrivSqZeroExt.snd hy
      rw [snd_mul_eq, hfst] at h2
      simp only [Int.cast_zero, zero_mul, add_zero, snd_zero, mul_eq_zero] at h2
      exact h2.resolve_left (Int.cast_ne_zero.mpr hx)
    ext <;> assumption

private lemma not_isNoetherianRing_R : ¬ IsNoetherianRing R := by
  intro hN
  let K : Ideal R := RingHom.ker (fstHom ℤ ℤ ℚ)
  have hfg : K.FG := IsNoetherian.noetherian K
  rcases hfg with ⟨S, hS⟩
  have hSfst : ∀ s ∈ S, s.fst = 0 := by
    intro s hs
    have : s ∈ K := by
      rw [← hS]
      exact Ideal.subset_span hs
    exact this
  let D : ℕ := ∏ s ∈ S, s.snd.den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ => s.snd.pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let x : R := inr (1 / (2 * (D : ℚ)))
  have hxK : x ∈ K := by
    change (fstHom ℤ ℤ ℚ) x = 0
    simp [x]
  rw [← hS] at hxK
  change x ∈ Submodule.span R (S : Set R) at hxK
  rw [Submodule.mem_span_finset] at hxK
  rcases hxK with ⟨f, _, hf⟩
  have hsnd : ∑ s ∈ S, ((f s).fst : ℚ) * s.snd = 1 / (2 * (D : ℚ)) := by
    let g : R →+ ℚ := AddMonoidHom.mk' TrivSqZeroExt.snd TrivSqZeroExt.snd_add
    have h1 := congr_arg g hf
    simp only [map_sum] at h1
    have h1' : ∑ s ∈ S, (f s • s).snd = 1 / (2 * (D : ℚ)) := by
      simpa [g, x] using h1
    rw [← h1']
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [smul_eq_mul, snd_mul_eq, hSfst s hs]
    simp
  have hmul : ∑ s ∈ S, ((f s).fst : ℚ) * ((D : ℚ) * s.snd) = 1 / 2 := by
    have h1 := congr_arg (fun q : ℚ => (D : ℚ) * q) hsnd
    simp only [Finset.mul_sum] at h1
    have h2 : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by
      field_simp
    rw [h2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hint : ∀ s ∈ S, ∃ m : ℤ, (D : ℚ) * s.snd = (m : ℚ) := by
    intro s hs
    have hdvd : s.snd.den ∣ D := Finset.dvd_prod_of_mem (fun t : R => t.snd.den) hs
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ℤ) * s.snd.num, ?_⟩
    have hD_eq : (D : ℚ) = (k : ℚ) * (s.snd.den : ℚ) := by
      rw [hk, Nat.cast_mul, mul_comm]
    rw [hD_eq, mul_assoc, mul_comm (s.snd.den : ℚ) s.snd, Rat.mul_den_eq_num]
    push_cast
    ring
  have hsum_int : ∃ n : ℤ, (∑ s ∈ S, ((f s).fst : ℚ) * ((D : ℚ) * s.snd)) = (n : ℚ) := by
    classical
    choose m hm using hint
    refine ⟨∑ s ∈ S.attach, (f s.1).fst * m s.1 s.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach S (fun s => ((f s).fst : ℚ) * ((D : ℚ) * s.snd))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hm s.1 s.2, Int.cast_mul]
  rcases hsum_int with ⟨n, hn⟩
  rw [hmul] at hn
  have h2n : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

private lemma regular_ideal_eq_span_inl (I : Ideal R) (hI : OMA.S_mo_228187.IsRegularIdeal I) :
    ∃ d : ℤ, d ≠ 0 ∧ I = Ideal.span {inl d} := by
  rcases hI with ⟨x, hxI, hx_nzd⟩
  have hx0 : x.fst ≠ 0 := (mem_nonZeroDivisors_iff x).mp hx_nzd
  have hinr : ∀ q : ℚ, (inr q : R) ∈ I := by
    intro q
    have heq : x * (inr (q / (x.fst : ℚ)) : R) = inr q := by
      ext
      · simp
      · rw [snd_mul_eq]
        simp [mul_div_cancel₀ q (Int.cast_ne_zero.mpr hx0)]
    rw [← heq]
    exact I.mul_mem_right _ hxI
  let J : Ideal ℤ := Ideal.comap (inlHom ℤ ℚ) I
  rcases IsPrincipalIdealRing.principal J with ⟨⟨d, hd⟩⟩
  have hJ : J = Ideal.span {d} := hd
  have hdinl : (inl d : R) ∈ I := by
    have : d ∈ J := by
      rw [hJ]
      exact Ideal.subset_span (Set.mem_singleton d)
    exact this
  have hmemJ : ∀ y ∈ I, y.fst ∈ J := by
    intro y hy
    change (inl y.fst : R) ∈ I
    have heq : (inl y.fst : R) = y + inr (-y.snd) := by
      ext <;> simp
    rw [heq]
    exact I.add_mem hy (hinr (-y.snd))
  have hd0 : d ≠ 0 := by
    have hxJ : x.fst ∈ Ideal.span {d} := hJ ▸ hmemJ x hxI
    rw [Ideal.mem_span_singleton] at hxJ
    rcases hxJ with ⟨k, hk⟩
    rintro rfl
    simp at hk
    exact hx0 hk
  refine ⟨d, hd0, ?_⟩
  apply le_antisymm
  · intro y hy
    have hyJ : y.fst ∈ Ideal.span {d} := hJ ▸ hmemJ y hy
    rw [Ideal.mem_span_singleton] at hyJ
    rcases hyJ with ⟨k, hk⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨inl k + inr (y.snd / (d : ℚ)), ?_⟩
    ext
    · simp [hk]
    · rw [snd_mul_eq]
      simp [mul_div_cancel₀ y.snd (Int.cast_ne_zero.mpr hd0)]
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hdinl

private lemma isRNoetherian_R : OMA.S_mo_228187.IsRNoetherian R := by
  intro I hI
  rcases regular_ideal_eq_span_inl I hI with ⟨d, _, rfl⟩
  exact ⟨{inl d}, by simp⟩

private lemma isDedekindRing'_R : OMA.S_mo_228187.IsDedekindRing' R := by
  intro I hI
  rcases regular_ideal_eq_span_inl I hI with ⟨d, hd0, rfl⟩
  have hu : (inl d : R) ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff]
    simpa using hd0
  let U : (FractionRing R)ˣ := (IsLocalization.map_units (FractionRing R) ⟨inl d, hu⟩).unit
  have hU : (U : FractionRing R) = algebraMap R (FractionRing R) (inl d) :=
    (IsLocalization.map_units (FractionRing R) ⟨inl d, hu⟩).unit_spec
  refine ⟨Submodule.span R {(↑(U⁻¹) : FractionRing R)}, ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span R {algebraMap R (FractionRing R) (inl d)} *
      Submodule.span R {(↑(U⁻¹) : FractionRing R)} = 1
  rw [← hU, Submodule.span_mul_span, Set.singleton_mul_singleton, Units.mul_inv,
    Submodule.one_eq_span]

private def phi : R →+* TrivSqZeroExt ℚ ℚ where
  toFun x := inl (x.fst : ℚ) + inr x.snd
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl,
        snd_inr, add_zero, zero_add, smul_eq_mul, op_smul_eq_smul]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma isLocalization_tsze :
    let : Algebra R (TrivSqZeroExt ℚ ℚ) := phi.toAlgebra
    IsLocalization (nonZeroDivisors R) (TrivSqZeroExt ℚ ℚ) := by
  let : Algebra R (TrivSqZeroExt ℚ ℚ) := phi.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hx0 : (x.fst : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ((mem_nonZeroDivisors_iff x).mp hx)
    refine isUnit_iff_exists_inv.mpr ⟨inl (x.fst : ℚ)⁻¹ + inr (-x.snd / ((x.fst : ℚ) * (x.fst : ℚ))), ?_⟩
    change phi x * _ = 1
    ext
    · simp [phi, hx0]
    · simp [phi, TrivSqZeroExt.snd_mul]
      field_simp [hx0]
      ring
  · intro z
    let d : ℤ := z.fst.den
    have hd0 : d ≠ 0 := Nat.cast_ne_zero.mpr z.fst.pos.ne'
    have hd_nzd : (inl d : R) ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff]
      simpa using hd0
    refine ⟨⟨inl z.fst.num + inr ((d : ℚ) * z.snd), ⟨inl d, hd_nzd⟩⟩, ?_⟩
    change z * phi (inl d) = phi (inl z.fst.num + inr ((d : ℚ) * z.snd))
    ext
    · simp [phi, d, Rat.mul_den_eq_num]
    · simp [phi, TrivSqZeroExt.snd_mul, d, mul_comm]
  · intro x y hxy
    have h1 : x = y := by
      have hfst := congr_arg TrivSqZeroExt.fst hxy
      have hsnd := congr_arg TrivSqZeroExt.snd hxy
      simp only [RingHom.algebraMap_toAlgebra, phi, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add] at hfst hsnd
      ext
      · exact_mod_cast hfst
      · exact hsnd
    exact ⟨1, by simp [h1]⟩

private lemma isNoetherianRing_tsze_rat : IsNoetherianRing (TrivSqZeroExt ℚ ℚ) := by
  have : Module.Finite ℚ (TrivSqZeroExt ℚ ℚ) := by
    let f : ℚ × ℚ →ₗ[ℚ] TrivSqZeroExt ℚ ℚ :=
      { toFun := fun p => inl p.1 + inr p.2
        map_add' := fun p q => by ext <;> simp
        map_smul' := fun c p => by ext <;> simp }
    refine Module.Finite.of_surjective f fun z => ⟨(z.fst, z.snd), ?_⟩
    ext <;> simp [f]
  exact isNoetherian_of_tower ℚ (inferInstance : IsNoetherian ℚ (TrivSqZeroExt ℚ ℚ))

private lemma isNoetherianRing_fractionRing_R : IsNoetherianRing (FractionRing R) := by
  let : Algebra R (TrivSqZeroExt ℚ ℚ) := phi.toAlgebra
  have : IsLocalization (nonZeroDivisors R) (TrivSqZeroExt ℚ ℚ) := isLocalization_tsze
  have : IsNoetherianRing (TrivSqZeroExt ℚ ℚ) := isNoetherianRing_tsze_rat
  let e : FractionRing R ≃+* TrivSqZeroExt ℚ ℚ :=
    (IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) (TrivSqZeroExt ℚ ℚ)).toRingEquiv
  exact isNoetherianRing_of_ringEquiv (TrivSqZeroExt ℚ ℚ) e.symm

end OMA_mo_228187_proof

theorem OMA.solution : type_of% @OMA.S_mo_228187.main := by
  exact ⟨OMA_mo_228187_proof.R, OMA_mo_228187_proof.instCommRingR,
    OMA_mo_228187_proof.not_isNoetherianRing_R,
    OMA_mo_228187_proof.isRNoetherian_R,
    OMA_mo_228187_proof.isDedekindRing'_R,
    OMA_mo_228187_proof.isNoetherianRing_fractionRing_R⟩
