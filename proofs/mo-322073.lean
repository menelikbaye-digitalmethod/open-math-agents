import OMAStatements.S_mo_322073

-- Problem: mo-322073
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- The arithmetic argument uses the auxiliary prime and triangular basis
-- from Guo, arXiv:2610.30476, Section 3, and the determinant comparison
-- from Granville, arXiv:2611.40179, Section 4. The analytic comparison
-- uses the local logarithmic derivative of the regularized zeta product.


namespace ExceptionalConductors

open scoped Topology

theorem log_modulus_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < q by omega)

theorem not_primitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬χ.IsPrimitive := by
  have hχ : χ = 1 := by
    apply MulChar.ext'
    intro a
    fin_cases a
    · change χ 0 = (1 : DirichletCharacter ℂ 2) 0
      simp only [MulChar.map_zero]
    · change χ 1 = (1 : DirichletCharacter ℂ 2) 1
      simp only [map_one]
  subst χ
  simp [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]

theorem primitive_ne_principal {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  simp only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
  omega

theorem im_eq_zero_of_quadratic {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (a : ZMod q) : (χ a).im = 0 := by
  rcases hχ a with h | h | h <;> simp [h]

theorem eventually_nonzero_for_modulus (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∀ᶠ β : ℝ in 𝓝 1, ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ.LFunction (β : ℂ) ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro χ
  by_cases hp : χ.IsPrimitive
  · have hχ := primitive_ne_principal hq hp
    have hc : Continuous (fun β : ℝ => χ.LFunction (β : ℂ)) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
    have ho : IsOpen {β : ℝ | χ.LFunction (β : ℂ) ≠ 0} := isOpen_ne_fun hc continuous_const
    have hx : (1 : ℝ) ∈ {β : ℝ | χ.LFunction (β : ℂ) ≠ 0} := by
      simpa only [Set.mem_ofPred_eq, Complex.ofReal_one] using χ.LFunction_apply_one_ne_zero hχ
    have hnear : ∀ᶠ β : ℝ in 𝓝 1, χ.LFunction (β : ℂ) ≠ 0 := ho.mem_nhds hx
    exact hnear.mono fun _ h _ => h
  · exact Filter.Eventually.of_forall fun _ h => (hp h).elim

theorem logarithmic_gap_for_modulus (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ β : ℝ, 1 - c / Real.log (q : ℝ) < β → β < 1 → χ.LFunction (β : ℂ) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nonzero_for_modulus q hq)
  have hlog := log_modulus_pos hq
  refine ⟨ε * Real.log (q : ℝ), mul_pos hε hlog, fun χ hχ β hlo hhi => hball ?_ χ hχ⟩
  rw [mul_div_cancel_right₀ _ hlog.ne'] at hlo
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hhi)]
  linarith

theorem logarithmic_gap_for_bounded_moduli (Q : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ}, 2 ≤ q → q ≤ Q → ∀ [NeZero q],
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ β : ℝ, 1 - c / Real.log (q : ℝ) < β → β < 1 → χ.LFunction (β : ℂ) ≠ 0 := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun hq hQ => by omega⟩
  | succ Q ih =>
    by_cases hlarge : 2 ≤ Q + 1
    · have : NeZero (Q + 1) := ⟨by omega⟩
      obtain ⟨a, ha, hA⟩ := ih
      obtain ⟨b, hb, hB⟩ := logarithmic_gap_for_modulus (Q + 1) hlarge
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro q hq hQ _ χ hp β hlo hhi
      have hlog := (log_modulus_pos hq).le
      rcases eq_or_lt_of_le hQ with rfl | hlt
      · exact hB χ hp β (lt_of_le_of_lt (sub_le_sub_left
          (div_le_div_of_nonneg_right (min_le_right a b) hlog) _) hlo) hhi
      · exact hA hq (by omega) χ hp β (lt_of_le_of_lt (sub_le_sub_left
          (div_le_div_of_nonneg_right (min_le_left a b) hlog) _) hlo) hhi
    · exact ⟨1, one_pos, fun hq hQ => by omega⟩

end ExceptionalConductors

namespace ExceptionalConductors

open AddChar DirichletCharacter MulChar

/-- Lift a quadratic complex character to its signed integer values. -/
noncomputable def signedCharacter {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) : DirichletCharacter ℤ q := by
  let v (x : ZMod q) : ℤ := ⌊(χ x).re⌋
  have hv (x : ZMod q) : (v x : ℂ) = χ x := by
    rcases hχ x with h | h | h <;> norm_num [v, h]
  refine { toFun := v, map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }
  · exact Int.cast_injective (α := ℂ) (by rw [hv, map_one, Int.cast_one])
  · intro x y
    exact Int.cast_injective (α := ℂ) (by rw [hv, Int.cast_mul, hv, hv, map_mul])
  · intro x hx
    exact Int.cast_injective (α := ℂ) (by rw [hv, Int.cast_zero, χ.map_nonunit hx])

@[simp] theorem signedCharacter_cast {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (x : ZMod q) : (signedCharacter χ hχ x : ℂ) = χ x := by
  change (⌊(χ x).re⌋ : ℂ) = χ x
  rcases hχ x with h | h | h <;> norm_num [h]

theorem signedCharacter_isQuadratic {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) : (signedCharacter χ hχ).IsQuadratic := by
  intro x
  rcases hχ x with h | h | h
  · exact Or.inl (Int.cast_injective (α := ℂ) (by simpa using h))
  · exact Or.inr (Or.inl (Int.cast_injective (α := ℂ) (by simpa using h)))
  · exact Or.inr (Or.inr (Int.cast_injective (α := ℂ) (by simpa using h)))

/-- A map preserving detection of the principal value on units preserves the conductor. -/
theorem conductor_eq_of_char_comp {q : ℕ} [NeZero q] {R S : Type*}
    [CommRing R] [CommRing S] (χ : DirichletCharacter R q) (f : R →+* S)
    (hf : ∀ x : (ZMod q)ˣ, f (χ x) = 1 ↔ χ x = 1) :
    DirichletCharacter.conductor (χ.ringHomComp f) = χ.conductor := by
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  simp only [mem_conductorSet_iff]
  by_cases hd : d ∣ q
  · rw [factorsThrough_iff_ker_unitsMap hd, factorsThrough_iff_ker_unitsMap hd]
    simp only [SetLike.le_def, MonoidHom.mem_ker, ← Units.val_inj, MulChar.coe_toUnitHom,
      Units.val_one, MulChar.ringHomComp_apply, hf]
  · exact iff_of_false (fun h => hd h.dvd) (fun h => hd h.dvd)

-- The Gauss sum identity is the finite Fourier orthogonality argument in
-- OpenAI, Uniform exclusion of Landau–Siegel zeros, formalization at
-- github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/SiegelZeros/Characters/IntegerCharacter.lean.
theorem gaussSum_sq_of_primitive_quadratic {q : ℕ} [NeZero q]
    {F : Type*} [Field F] {χ : DirichletCharacter F q} (hχ : χ.IsPrimitive)
    (hqχ : χ.IsQuadratic) {e : AddChar (ZMod q) F} (he : e.IsPrimitive) :
    gaussSum χ e ^ 2 = χ (-1) * q := by
  classical
  have horth : gaussSum χ e * gaussSum χ⁻¹ e⁻¹ = q := calc
    _ = ∑ a : ZMod q, gaussSum χ (e.mulShift a) * e (-a) := by
      simp_rw [gaussSum_mulShift_of_isPrimitive e hχ]
      change gaussSum χ e * (∑ a : ZMod q, χ⁻¹ a * e (-a)) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ b : ZMod q, χ b * ∑ a : ZMod q, e (a * (b - 1)) := by
      simp only [gaussSum, mulShift_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext b
      apply Finset.sum_congr rfl
      intro a ha
      rw [mul_assoc, ← e.map_add_eq_mul]
      congr 2
      ring
    _ = q := by
      simp_rw [sum_mulShift _ he]
      simp [sub_eq_zero]
  rw [pow_two, ← horth, hqχ.inv, mul_rotate']
  congr 1
  rw [mul_comm, ← gaussSum_mulShift χ e (-1 : (ZMod q)ˣ), e.inv_mulShift]
  rfl

theorem quadratic_frobenius_of_inert_prime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hprim : χ.IsPrimitive) :
    ∃ D : ℤ, D.natAbs = q ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → χ (p : ZMod q) = -1 →
        ∃ a : AlgebraicClosure (ZMod p), a ≠ 0 ∧ a ^ 2 = (D : AlgebraicClosure (ZMod p)) ∧
          a ^ p = -a := by
  let η := signedCharacter χ hχ
  have hη (x : ZMod q) : (η x : ℂ) = χ x := signedCharacter_cast χ hχ x
  have hηquad : η.IsQuadratic := signedCharacter_isQuadratic χ hχ
  have hηprim : η.IsPrimitive := by
    have he : η.ringHomComp (Int.castRingHom ℂ) = χ := MulChar.ext' hη
    have hc := conductor_eq_of_char_comp η (Int.castRingHom ℂ) (fun x => by
      change (η (x : ZMod q) : ℂ) = 1 ↔ η (x : ZMod q) = 1
      exact Int.cast_eq_one)
    change η.conductor = q
    rw [← hc, he]
    exact hprim
  let D : ℤ := η (-1) * q
  have hD : D.natAbs = q := by
    rcases hηquad (-1) with hh | hh | hh
    · exact ((isUnit_neg_one.map η).ne_zero hh).elim
    · simp [D, hh]
    · simp [D, hh]
  refine ⟨D, hD, ?_⟩
  intro p hp hp2 hpχ
  let F := AlgebraicClosure (ZMod p)
  have hunit : IsUnit (p : ZMod q) := (MulChar.apply_ne_zero_iff (χ := χ)).mp (by simp [hpχ])
  have hcop : p.Coprime q := (ZMod.isUnit_iff_coprime p q).mp hunit
  have hpq : ¬p ∣ q := hp.out.coprime_iff_not_dvd.mp hcop
  have hqF : (q : F) ≠ 0 := (CharP.cast_eq_zero_iff F p q).not.mpr hpq
  have hpF : (2 : F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  let ζ : DirichletCharacter F q := η.ringHomComp (Int.castRingHom F)
  have hζq : ζ.IsQuadratic := hηquad.comp _
  have hζp : ζ.IsPrimitive := by
    change ζ.conductor = q
    rw [conductor_eq_of_char_comp η (Int.castRingHom F) (fun x => ?_)]
    · exact hηprim
    · change (η (x : ZMod q) : F) = 1 ↔ η (x : ZMod q) = 1
      rcases hηquad (x : ZMod q) with h | h | h
      · simp [h]
      · simp [h]
      · have hne : (-1 : F) ≠ 1 := by intro he; apply hpF; linear_combination -he
        simp [h, hne]
  have : NeZero (q : F) := ⟨hqF⟩
  have hc := IsSepClosed.isCyclotomicExtension ({q} : Set ℕ) F (by
    intro n h hn
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ‹NeZero (n : F)›)
  let e : AddChar (ZMod q) F := AddChar.zmodChar q (IsCyclotomicExtension.zeta_pow q F F)
  have he : e.IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root q (IsCyclotomicExtension.zeta_spec q F F)
  have ha : gaussSum ζ e ^ 2 = (D : F) := by
    rw [gaussSum_sq_of_primitive_quadratic hζp hζq he]
    change (Int.castRingHom F) (η (-1)) * (q : F) =
      (Int.castRingHom F) (η (-1) * (q : ℤ))
    rw [map_mul, map_natCast]
  have hηp : η (p : ZMod q) = -1 := by
    apply Int.cast_injective (α := ℂ)
    simpa only [hη, Int.cast_neg, Int.cast_one] using hpχ
  have hζval : ζ (p : ZMod q) = -1 := by simp [ζ, MulChar.ringHomComp_apply, hηp]
  refine ⟨gaussSum ζ e, ?_, ha, ?_⟩
  · intro hz
    have hbad := gaussSum_sq_of_primitive_quadratic hζp hζq he
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hbad
    exact (mul_ne_zero ((isUnit_neg_one.map ζ).ne_zero) hqF) hbad.symm
  · simpa only [hζval, neg_one_mul] using hζq.gaussSum_frob (p := p) hunit e

end ExceptionalConductors

namespace ExceptionalConductors

open Finset Real
open ArithmeticFunction hiding log
open scoped Chebyshev

noncomputable def primeMass (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ P p), log p / p

-- The elementary factorial argument for Mertens' first theorem, as in
-- AlexKontorovich/PrimeNumberTheoremAnd, IEANTN/Mertens.lean, c39a751132c88b6e8080b74c74023fd95b3d8be0.
theorem mangoldt_mass_bounds {N : ℕ} (hN : 1 ≤ N) :
    log N - 1 ≤ ∑ n ∈ Icc 1 N, Λ n / n ∧
      ∑ n ∈ Icc 1 N, Λ n / n ≤ log N + (log 4 + 4) := by
  have hR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hfactor : ∑ n ∈ Icc 1 N, log n = ∑ n ∈ Icc 1 N, Λ n * (N / n : ℕ) := by
    have h (n : ℕ) : log n = (Λ * ArithmeticFunction.zeta) n := by simp [vonMangoldt_mul_zeta]
    simp_rw [h]
    exact sum_Ioc_mul_zeta_eq_sum Λ N
  have hsum : (N : ℝ) * (∑ n ∈ Icc 1 N, Λ n / n) =
      ∑ n ∈ Icc 1 N, Λ n * ((N : ℝ) / n) := by
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hupper : ∑ n ∈ Icc 1 N, log n ≤ N * log N := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 N, log N := sum_le_sum fun n hn =>
        log_le_log (by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1))
          (by exact_mod_cast (mem_Icc.mp hn).2)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  have hlower : (N : ℝ) * log N - N ≤ ∑ n ∈ Icc 1 N, log n := by
    have hcmp : (∫ t : ℝ in 1..(N : ℝ), log t) ≤ ∑ n ∈ Ico 1 N, log (n + 1 : ℕ) := by
      convert MonotoneOn.integral_le_sum_Ico hN (f := log) ?_ using 2
      · norm_num
      · exact strictMonoOn_log.monotoneOn.mono (fun x hx => by
          simp only [Set.mem_Icc, Nat.cast_one] at hx
          exact lt_of_lt_of_le zero_lt_one hx.1)
    have hreindex : (∑ n ∈ Ico 1 N, log (n + 1 : ℕ)) = ∑ n ∈ Icc 1 N, log n := by
      calc
        _ = ∑ n ∈ Ico (1 + 1) (N + 1), log n :=
          Finset.sum_Ico_add' (fun j : ℕ => log (j : ℝ)) 1 N (c := 1)
        _ = _ := by
          rw [← Finset.add_sum_Ioc_eq_sum_Icc hN, Nat.cast_one, log_one, zero_add]
          rfl
    rw [hreindex, integral_log] at hcmp
    simp only [log_one, mul_zero, sub_zero] at hcmp
    linarith
  have ht (n : ℕ) (hn : n ∈ Icc 1 N) :
      ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n ∧ (N : ℝ) / n ≤ (N / n : ℕ) + 1 := by
    have hnon : (0 : ℝ) ≤ (N : ℝ) / n := by positivity
    have hfloor : ⌊(N : ℝ) / n⌋₊ = N / n := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    exact ⟨hfloor ▸ Nat.floor_le hnon, hfloor ▸ (Nat.lt_floor_add_one ((N : ℝ) / n)).le⟩
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ = N * log N - N := by ring
      _ ≤ ∑ n ∈ Icc 1 N, log n := hlower
      _ ≤ _ := by
        rw [hfactor, hsum]
        exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (ht n hn).1 vonMangoldt_nonneg
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ = _ := hsum
      _ ≤ ∑ n ∈ Icc 1 N, Λ n * ((N / n : ℕ) + 1) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (ht n hn).2 vonMangoldt_nonneg
      _ = (∑ n ∈ Icc 1 N, log n) + ψ N := by
        simp_rw [mul_add, mul_one]
        rw [sum_add_distrib, ← hfactor, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp)]
        simp
      _ ≤ _ := by
        have hψ := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
        linarith [add_le_add hupper hψ]

theorem mertens_prime_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    |primeMass N (fun _ => True) - log N| ≤ C := by
  classical
  let a (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n
  have hs : Summable a := by
    have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    simpa [a, not_not, ite_not, Subsingleton.elim (α := ZMod 1) _ 0] using h
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; split <;> positivity
  refine ⟨1 + (log 4 + 4) + ∑' n, a n, by positivity, ?_⟩
  intro N hN
  have hsplit : (∑ n ∈ Icc 1 N, Λ n / n) = primeMass N (fun _ => True) + ∑ n ∈ Icc 1 N, a n := by
    unfold primeMass
    simp only [and_true, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    unfold a
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    · simp
  have hb := mangoldt_mass_bounds hN
  have htail := hs.sum_le_tsum (Icc 1 N) (fun n _ => ha n)
  have hg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hts : 0 ≤ ∑' n, a n := tsum_nonneg ha
  have hfs : 0 ≤ ∑ n ∈ Icc 1 N, a n := sum_nonneg fun n _ => ha n
  rw [hsplit] at hb
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

end ExceptionalConductors

namespace ExceptionalConductors

open Complex Filter Finset Set
open scoped Topology

noncomputable def charPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, χ ((n : ZMod q) + 1)

theorem charPrefix_periodic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Function.Periodic (charPrefix χ) q := by
  have hsum (u : ZMod q) : (∑ n ∈ range q, χ ((n : ZMod q) + u)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hb : Function.Bijective (fun i : Fin q => (i.val : ZMod q)) := by
      constructor
      · intro i j h
        apply Fin.ext
        simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val h
      · intro x
        exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
    calc
      _ = ∑ x : ZMod q, χ (x + u) := Fintype.sum_bijective _ hb _ _ fun _ => rfl
      _ = ∑ x : ZMod q, χ x := Equiv.sum_comp (Equiv.addRight u) (fun x => χ x)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  intro n
  unfold charPrefix
  rw [sum_range_add]
  simp only [Nat.cast_add, add_assoc, add_left_comm (n : ZMod q)]
  rw [hsum, add_zero]

theorem norm_charPrefix_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖charPrefix χ N‖ ≤ q := by
  have hmod : charPrefix χ N = charPrefix χ (N % q) := by
    have h := (charPrefix_periodic hχ).nsmul (N / q) (N % q)
    simpa [nsmul_eq_mul, mul_comm (N / q), Nat.mod_add_div] using h
  rw [hmod, charPrefix]
  calc
    _ ≤ ∑ _ ∈ range (N % q), (1 : ℝ) :=
      norm_sum_le_of_le _ fun n _ => χ.norm_le_one _
    _ ≤ q := by simp [Nat.mod_lt N (NeZero.pos q) |>.le]

theorem norm_cpow_diff_succ_le (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  let x : ℝ := n + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs' : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)
  have hbound := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (f' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * x ^ (-s.re - 1))
    (fun t ht => (hasDerivAt_ofReal_cpow_const (by linarith [(mem_Icc.mp ht).1]) hs').hasDerivWithinAt)
    (fun t ht => by
      have htpos : 0 < t := by linarith [(mem_Icc.mp ht).1]
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos htpos, sub_re, neg_re, one_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (mem_Icc.mp ht).1
        (by linarith)) (norm_nonneg _))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev] at hbound
  simpa [x, Nat.cast_add, add_assoc, show (1 + 1 : ℂ) = 2 by norm_num] using hbound

theorem charPrefix_summation {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range N, χ ((n : ZMod q) + 1) * f n =
      ∑ n ∈ range N, charPrefix χ (n + 1) * (f n - f (n + 1)) + charPrefix χ N * f N := by
  induction N with
  | zero => simp [charPrefix]
  | succ N ih =>
    simp only [sum_range_succ, ih]
    have hstep : charPrefix χ (N + 1) = charPrefix χ N + χ ((N : ZMod q) + 1) :=
      sum_range_succ _ _
    rw [hstep]
    ring

theorem LFunction_partial_summation {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 4 < s.re)
    (hsize : ‖s‖ < 4) :
    χ.LFunction s = ∑' n : ℕ, charPrefix χ (n + 1) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let U : Set ℂ := {z | 1 / 4 < z.re} ∩ Metric.ball 0 4
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUC : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  let F (n : ℕ) (z : ℂ) := charPrefix χ (n + 1) *
    (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  let u (n : ℕ) := (4 * (q : ℝ)) * ((n : ℝ) + 1) ^ (-5 / 4 : ℝ)
  have hu : Summable u := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-5 / 4 : ℝ) < -1))
    simpa [u, Nat.cast_succ] using ((summable_nat_add_iff 1).mpr h).mul_left (4 * (q : ℝ))
  have hFu (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖F n z‖ ≤ u n := by
    have hzR : 1 / 4 < z.re := hz.1
    have hzB : ‖z‖ ≤ 4 := (by simpa [Metric.mem_ball, dist_zero_right] using hz.2 : ‖z‖ < 4).le
    simp only [F, norm_mul, u]
    calc
      _ ≤ (q : ℝ) * (‖z‖ * ((n : ℝ) + 1) ^ (-z.re - 1)) :=
        mul_le_mul (norm_charPrefix_le hχ _) (norm_cpow_diff_succ_le z (by linarith) n)
          (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (4 * ((n : ℝ) + 1) ^ (-5 / 4 : ℝ)) := by
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hp := Real.rpow_le_rpow_of_exponent_le hn (show -z.re - 1 ≤ -5 / 4 by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul hzB hp (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hdiff : DifferentiableOn ℂ (fun z => ∑' n, F n z) U := by
    apply differentiableOn_tsum_of_summable_norm hu _ hU hFu
    intro n
    simp only [F, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (show n + 1 ≠ 0 by omega)),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (show n + 2 ≠ 0 by omega))]
    fun_prop
  have heq (z : ℂ) (hz : z ∈ U) (hz1 : 1 < z.re) : χ.LFunction z = ∑' n, F n z := by
    rw [χ.LFunction_eq_LSeries hz1]
    have hrep (n : ℕ) : LSeries.term (fun n : ℕ => χ (n : ZMod q)) z (n + 1) =
        χ ((n : ZMod q) + 1) * (((n + 1 : ℕ) : ℂ) ^ (-z)) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
      simp [Nat.succ_eq_add_one]
    have h₁ : Tendsto (fun N : ℕ => ∑ n ∈ range N,
        χ ((n : ZMod q) + 1) * (((n + 1 : ℕ) : ℂ) ^ (-z))) atTop (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod q)) z)) := by
      have hh := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz1).hasSum
      have hh' : HasSum (fun n => LSeries.term (fun n : ℕ => χ (n : ZMod q)) z (n + 1))
          (LSeries (fun n : ℕ => χ (n : ZMod q)) z) := by
        apply (hasSum_nat_add_iff 1).mpr
        simp only [range_one, sum_singleton, LSeries.term_zero, add_zero, LSeries]
        exact hh
      simpa only [hrep] using hh'.tendsto_sum_nat
    have h₂ : Tendsto (fun N : ℕ => ∑ n ∈ range N, F n z) atTop (𝓝 (∑' n, F n z)) :=
      ((hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hFu n z hz)).of_norm).hasSum.tendsto_sum_nat
    have h₃ : Tendsto (fun N : ℕ => charPrefix χ N * (((N + 1 : ℕ) : ℂ) ^ (-z))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (g := fun N : ℕ => q * ((N + 1 : ℕ) : ℝ) ^ (-z.re))
      · intro N
        rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
        exact mul_le_mul_of_nonneg_right (norm_charPrefix_le hχ N) (by positivity)
      · have hc : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop := by
          exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp hc).const_mul (q : ℝ)
    apply tendsto_nhds_unique h₁
    convert h₂.add h₃ using 1
    · ext N
      exact charPrefix_summation χ (fun n => ((n + 1 : ℕ) : ℂ) ^ (-z)) N
    · simp
  have h2 : (2 : ℂ) ∈ U := by norm_num [U, Metric.mem_ball, dist_eq_norm]
  have hdL : DifferentiableOn ℂ χ.LFunction U := (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have he := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (hdL.analyticOnNhd hU)
    (hdiff.analyticOnNhd hU) hUC.isPreconnected h2
    (by
      have ho : IsOpen (U ∩ {z : ℂ | 1 < z.re}) := hU.inter (isOpen_lt continuous_const continuous_re)
      have hn := ho.mem_nhds (show (2 : ℂ) ∈ U ∩ {z : ℂ | 1 < z.re} from ⟨h2, by simp⟩)
      filter_upwards [hn] with z hz using heq z hz.1 hz.2)
  exact he (show s ∈ U from ⟨hs, by simpa [Metric.mem_ball, dist_zero_right] using hsize⟩)

end ExceptionalConductors

namespace ExceptionalConductors

open Function Finset Polynomial

noncomputable def jetEntry {R : Type*} [CommRing R]
    (i j k : ℕ) (x y : R) : R := (derivative^[k] ((X : R[X]) ^ i)).eval x * y ^ j

theorem iterate_derivative_mul_const_factor {R : Type*} [CommSemiring R]
    {f : R[X]} (hf : derivative f = 0) (g : R[X]) (n : ℕ) :
    derivative^[n] (f * g) = f * (derivative^[n] g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_mul, hf, zero_mul, zero_add,
      Function.iterate_succ_apply']

theorem jet_polynomial_eval {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (i j k : ℕ) (x c : F) :
    (derivative^[k] (monomial (i + p * j) c)).eval x =
      c * jetEntry i j k x (x ^ p) := by
  have hX : derivative ((X : F[X]) ^ p) = 0 := by simp [derivative_X_pow]
  have hC : derivative (C c * ((X : F[X]) ^ p) ^ j) = 0 := by
    simp [derivative_mul, derivative_pow, hX]
  rw [← C_mul_X_pow_eq_monomial, pow_add, pow_mul,
      show C c * (X ^ i * ((X : F[X]) ^ p) ^ j) = (C c * (X ^ p) ^ j) * X ^ i by ring,
      iterate_derivative_mul_const_factor hC]
  simp only [eval_mul, eval_C, eval_pow, eval_X, jetEntry]
  ring

theorem jetRows_linearIndependent_of_frobenius {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {I A : Type*} [Fintype I] [Fintype A]
    (e : I → ℕ × ℕ) (he : Injective e) (hei : ∀ i, (e i).1 < p)
    (x y : A → F) (hx : Injective x) (hy : ∀ a, y a = (x a)^p)
    (m : ℕ) (hm : m ≤ p) (hn : ∀ i, (e i).1 + p * (e i).2 < Fintype.card A * m) :
    LinearIndependent F (fun i : I => fun ak : A × Fin m =>
      jetEntry (e i).1 (e i).2 (ak.2 : ℕ) (x ak.1) (y ak.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hzero
  let d (i : I) := (e i).1 + p * (e i).2
  have hd : Injective d := by
    intro i j hij
    apply he
    have hi : (e i).1 = (e j).1 := by
      have h := congrArg (fun n => n % p) hij
      simpa [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hei i), Nat.mod_eq_of_lt (hei j)] using h
    have hmul : p * (e i).2 = p * (e j).2 := by dsimp [d] at hij; omega
    exact Prod.ext hi (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hmul)
  let G : F[X] := ∑ i : I, monomial (d i) (c i)
  have hcoef (i : I) : G.coeff (d i) = c i := by
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [show d j ≠ d i from fun h => hj (hd h)]
    · simp
  suffices hG : G = 0 by
    intro i
    rw [← hcoef, hG, coeff_zero]
  by_contra hG
  have hdeg : G.natDegree < Fintype.card A * m := by
    obtain ⟨i, hi⟩ : ∃ i, (c i) ≠ 0 := by
      by_contra! hc
      exact hG (by simp [G, hc])
    have hpos : 0 < Fintype.card A * m := (Nat.zero_le (d i)).trans_lt (hn i)
    apply Nat.lt_of_le_pred hpos
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.le_pred_of_lt (hn i))
  have hroot (a : A) (k : ℕ) (hk : k < m) : (derivative^[k] G).IsRoot (x a) := by
    rw [Polynomial.IsRoot.def]
    dsimp only [G]
    rw [iterate_derivative_sum, eval_finsetSum]
    simp_rw [d, jet_polynomial_eval, ← hy]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hzero (a, (⟨k, hk⟩ : Fin m))
  have hmult (a : A) : m ≤ G.rootMultiplicity (x a) := by
    cases m with
    | zero => omega
    | succ m =>
      apply Nat.succ_le_of_lt
      apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG ?_).mpr
      · exact fun k hk => hroot a k (by omega)
      · intro k hk hk0
        apply mem_nonZeroDivisors_of_ne_zero
        exact (CharP.cast_eq_zero_iff F p k).not.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) (by omega))
  let s : Finset F := univ.image x
  have hs : m • s.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ s
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hz
      have hcount : Multiset.count (x a) s.val = 1 :=
        Multiset.count_eq_one_of_mem s.nodup hz
      simpa [Multiset.count_nsmul, hcount, Polynomial.count_roots] using hmult a
    · have hcount : Multiset.count z s.val = 0 := Multiset.count_eq_zero_of_notMem hz
      simp [Multiset.count_nsmul, hcount]
  have hcard : s.card = Fintype.card A := by
    unfold s
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
  have hle := (Multiset.card_le_card hs).trans (Polynomial.card_roots' G)
  rw [Multiset.card_nsmul, ← Finset.card_def, hcard, mul_comm] at hle
  omega

end ExceptionalConductors


namespace ExceptionalConductors

open QuadraticAlgebra

noncomputable def quadraticReduction {p : ℕ} [Fact p.Prime] (D : ℤ)
    (a : AlgebraicClosure (ZMod p)) (ha : a ^ 2 = D) :
    QuadraticAlgebra ℤ D 0 →+* AlgebraicClosure (ZMod p) :=
  (QuadraticAlgebra.lift ⟨a, by simpa [pow_two, Algebra.smul_def] using ha⟩).toRingHom

theorem quadraticReduction_apply {p : ℕ} [Fact p.Prime] {D : ℤ}
    {a : AlgebraicClosure (ZMod p)} {ha : a ^ 2 = D} (z : QuadraticAlgebra ℤ D 0) :
    quadraticReduction D a ha z = (z.re : AlgebraicClosure (ZMod p)) + (z.im : AlgebraicClosure (ZMod p)) * a := by
  simp [quadraticReduction, QuadraticAlgebra.lift, Algebra.smul_def]

theorem intCast_pow_in_algClosure {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : AlgebraicClosure (ZMod p)) ^ p = (a : AlgebraicClosure (ZMod p)) := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  simpa only [map_pow, map_intCast] using congrArg f (ZMod.pow_card (a : ZMod p))

theorem quadraticReduction_frobenius {p : ℕ} [Fact p.Prime] {D : ℤ}
    {a : AlgebraicClosure (ZMod p)} {ha : a ^ 2 = D} (haF : a ^ p = -a)
    (z : QuadraticAlgebra ℤ D 0) :
    quadraticReduction D a ha (star z) = (quadraticReduction D a ha z) ^ p := by
  let F := AlgebraicClosure (ZMod p)
  rw [quadraticReduction_apply, quadraticReduction_apply, add_pow_char, mul_pow,
    intCast_pow_in_algClosure, intCast_pow_in_algClosure, haF]
  simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

theorem quadraticReduction_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {D : ℤ}
    {a : AlgebraicClosure (ZMod p)} {ha : a ^ 2 = D} (ha0 : a ≠ 0) (haF : a ^ p = -a)
    (z : QuadraticAlgebra ℤ D 0) :
    quadraticReduction D a ha z = 0 ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  let F := AlgebraicClosure (ZMod p)
  have hcast (n : ℤ) : (n : F) = 0 ↔ (p : ℤ) ∣ n := by
    let f := algebraMap (ZMod p) F
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [map_zero, map_intCast] using f.injective.eq_iff (a := (n : ZMod p)) (b := 0)
  have htwoN : (2 : F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  rw [quadraticReduction_apply, ← hcast, ← hcast]
  constructor
  · intro hz
    have hr := congrArg (fun x : F => x ^ p) hz
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [zero_pow hp, add_pow_char, mul_pow, intCast_pow_in_algClosure,
      intCast_pow_in_algClosure, haF] at hr
    have hh : (2 : F) * ((z.im : F) * a) = 0 := by linear_combination hz - hr
    have hz2 : (z.im : F) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left htwoN)).resolve_right ha0
    exact ⟨by simpa [hz2] using hz, hz2⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

theorem quad_nat_dvd_iff {D : ℤ} (n : ℕ) (z : QuadraticAlgebra ℤ D 0) :
    (n : QuadraticAlgebra ℤ D 0) ∣ z ↔ (n : ℤ) ∣ z.re ∧ (n : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.re, by simp⟩, ⟨u.im, by simp⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨⟨r, s⟩, by ext <;> simp [hr, hs]⟩

theorem quad_dvd_pow_sub_star {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {D : ℤ}
    {a : AlgebraicClosure (ZMod p)} {ha : a ^ 2 = D} (ha0 : a ≠ 0) (haF : a ^ p = -a)
    (z : QuadraticAlgebra ℤ D 0) : (p : QuadraticAlgebra ℤ D 0) ∣ z ^ p - star z := by
  apply (quad_nat_dvd_iff _ _).mpr
  apply (quadraticReduction_eq_zero_iff (ha := ha) hp2 ha0 haF _).mp
  rw [map_sub, map_pow, quadraticReduction_frobenius haF, sub_self]

theorem quad_grid_reduction_injective {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {D : ℤ} {a : AlgebraicClosure (ZMod p)} {ha : a ^ 2 = D} (ha0 : a ≠ 0) (haF : a ^ p = -a)
    {n : ℕ} (hn : n ≤ p) : Function.Injective (fun uv : Fin n × Fin n =>
      quadraticReduction D a ha (⟨uv.1.val, uv.2.val⟩ : QuadraticAlgebra ℤ D 0)) := by
  intro u v huv
  let z : QuadraticAlgebra ℤ D 0 := ⟨u.1.val, u.2.val⟩
  let w : QuadraticAlgebra ℤ D 0 := ⟨v.1.val, v.2.val⟩
  have hzero : quadraticReduction D a ha (z - w) = 0 := by
    simpa only [map_sub, sub_eq_zero] using huv
  have h := (quadraticReduction_eq_zero_iff hp2 ha0 haF _).mp hzero
  apply Prod.ext <;> apply Fin.ext
  · have hh : ((u.1.val : ℤ) : ZMod p) = ((v.1.val : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
        simpa [z, w, dvd_neg, neg_sub] using (dvd_neg.mpr h.1))
    simpa only [Int.cast_natCast, ZMod.val_natCast_of_lt (u.1.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (v.1.isLt.trans_le hn)] using congrArg ZMod.val hh
  · have hh : ((u.2.val : ℤ) : ZMod p) = ((v.2.val : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
        simpa [z, w, dvd_neg, neg_sub] using (dvd_neg.mpr h.2))
    simpa only [Int.cast_natCast, ZMod.val_natCast_of_lt (u.2.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (v.2.isLt.trans_le hn)] using congrArg ZMod.val hh

end ExceptionalConductors


namespace ExceptionalConductors

open Complex Filter Finset InnerProductSpace Metric Set
open scoped Topology

theorem logDeriv_bound_no_zeros {R B : ℝ} (hR : 0 < R) (_hB : 0 < B)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hn : ∀ z ∈ ball 0 R, g z ≠ 0) (hb : ∀ z ∈ ball 0 R, ‖g z‖ ≤ B) :
    -(4 * (Real.log B - Real.log ‖g 0‖ + 1) / R) ≤ (logDeriv g 0).re := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hh : HarmonicOnNhd (fun z => Real.log ‖g z‖) (ball 0 R) :=
    fun z hz => (hg z hz).harmonicAt_log_norm (hn z hz)
  obtain ⟨F, hF, hRe⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let f : ℂ → ℂ := fun z => F z - F 0
  let M : ℝ := Real.log B - Real.log ‖g 0‖ + 1
  have hf : DifferentiableOn ℂ f (ball 0 R) := hF.differentiableOn.sub_const _
  have hM : 0 < M := by
    have := Real.log_le_log (norm_pos_iff.mpr (hn 0 h0)) (hb 0 h0)
    dsimp [M]
    linarith
  have hReM : MapsTo f (ball 0 R) {z | z.re ≤ M} := by
    intro z hz
    have hzlog := Real.log_le_log (norm_pos_iff.mpr (hn z hz)) (hb z hz)
    have hzR : (F z).re = Real.log ‖g z‖ := hRe hz
    have h0R : (F 0).re = Real.log ‖g 0‖ := hRe h0
    change (F z - F 0).re ≤ M
    rw [sub_re, hzR, h0R]
    dsimp [M]
    linarith
  have hf0 : f 0 = 0 := sub_self _
  have hhalf : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hMaps : MapsTo f (ball 0 (R / 2)) (closedBall (f 0) (2 * M)) := by
    intro z hz
    have hzn : ‖z‖ < R / 2 := mem_ball_zero_iff.mp hz
    have hBC := borelCaratheodory_zero hM hf hReM hR (hhalf hz) hf0
    rw [hf0, mem_closedBall, dist_zero_right]
    refine hBC.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFd : ‖deriv F 0‖ ≤ 4 * M / R := by
    have h := norm_deriv_le_div_of_mapsTo_ball (hf.mono hhalf) hMaps (by linarith)
    simpa [f, div_div_eq_mul_div, show 2 * M * 2 = 4 * M by ring] using h
  let H : ℂ → ℂ := fun z => g z * Complex.exp (-F z)
  have hH z (hz : z ∈ ball (0 : ℂ) R) : ‖H z‖ = 1 := by
    simp only [H, norm_mul, norm_exp, neg_re, hRe hz, Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr (hn z hz)), mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn z hz))]
  have hdH : DifferentiableOn ℂ H (ball 0 R) :=
    hg.differentiableOn.mul (differentiable_exp.comp_differentiableOn hF.differentiableOn.neg)
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) R).isPreconnected
    isOpen_ball hdH h0 (show IsMaxOn (norm ∘ H) (ball 0 R) 0 from fun z hz => by
      change ‖H z‖ ≤ ‖H 0‖
      rw [hH z hz, hH 0 h0])
  have hder0 : deriv H 0 = 0 := by
    have hn : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball 0 R := ball_mem_nhds _ hR
    have he : H =ᶠ[𝓝 0] (fun _ => H 0) := hn.mono fun z hz => hc hz
    rw [he.deriv_eq, deriv_const]
  have hgd := (hg 0 h0).differentiableAt.hasDerivAt
  have hFd' := (hF 0 h0).differentiableAt.hasDerivAt
  have hdprod := (hgd.mul ((Complex.hasDerivAt_exp (-F 0)).comp 0 hFd'.neg)).deriv
  change deriv H 0 = deriv g 0 * Complex.exp (-F 0) + g 0 *
    (Complex.exp (-F 0) * -deriv F 0) at hdprod
  have heq : logDeriv g 0 = deriv F 0 := by
    rw [logDeriv_apply, div_eq_iff (hn 0 h0)]
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-F 0))
    rw [hder0] at hdprod
    linear_combination -hdprod
  rw [heq]
  linarith [(abs_le.mp (Complex.abs_re_le_norm (deriv F 0))).1, hFd]

theorem canonicalFactor_logDeriv_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) :
    logDeriv (Complex.canonicalFactor R w) 0 = w⁻¹ - (starRingEnd ℂ) w / (R : ℂ)^2 := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [Complex.canonicalFactor_def, logDeriv_div]
  · rw [logDeriv_const_mul _ _ hR']
    have ha : HasDerivAt (fun z : ℂ => (R : ℂ)^2 - (starRingEnd ℂ) w * z)
        (-(starRingEnd ℂ) w) 0 := by
      convert! (hasDerivAt_const (0 : ℂ) ((R : ℂ)^2)).sub
        ((hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) w)) using 1
      simp
    have hb : HasDerivAt (fun z : ℂ => z - w) 1 0 := by simpa using (hasDerivAt_id (0 : ℂ)).sub_const w
    simp only [logDeriv_apply, ha.deriv, hb.deriv, mul_zero, sub_zero, zero_sub, div_neg, one_div]
    ring
  · simpa using pow_ne_zero 2 hR'
  · simp [hR', hw]
  · fun_prop
  · fun_prop

theorem canonicalFactor_logDeriv_zero_re {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) :
    (logDeriv (Complex.canonicalFactor R w) 0).re = w.re / ‖w‖^2 - w.re / R^2 := by
  rw [canonicalFactor_logDeriv_zero hR hw, sub_re, inv_re, normSq_eq_norm_sq, ← ofReal_pow,
    div_ofReal_re, conj_re]

theorem local_logDeriv_of_real_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {R B t : ℝ} (hR : 0 < R) (hB : 0 < B) (ht : 0 < t) (htR : t < R)
    (hz0 : f (-(t : ℂ)) = 0) (hleft : ∀ z, f z = 0 → z.re ≤ 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hsphere : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) :
    t⁻¹ - t / R^2 - 4 * (Real.log B - Real.log ‖f 0‖ + 1) / R ≤ (logDeriv f 0).re := by
  classical
  have ha (z : ℂ) : AnalyticAt ℂ f z := (hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hm (z : ℂ) : MeromorphicAt f z := (ha z).meromorphicAt
  have htop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := by
    apply (Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall hm).mp
    refine ⟨0, ?_⟩
    rw [(ha 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0]
    exact WithTop.zero_ne_top
  have hmc : MeromorphicOn f (closedBall (0 : ℂ) R) := fun z _ => hm z
  obtain ⟨g, D⟩ := hmc.exists_ecanonicalDecomp (fun z => htop z)
  let d := MeromorphicOn.divisor f (ball (0 : ℂ) R)
  have hdF : d.support.Finite := hmc.divisor_ball_support_finite
  let S := hdF.toFinset
  have hS {w : ℂ} : w ∈ S ↔ d w ≠ 0 := hdF.mem_toFinset
  have hball {w : ℂ} (hw : w ∈ S) : w ∈ ball (0 : ℂ) R := d.supportWithinDomain (hS.mp hw)
  have hSzero {w : ℂ} (hw : w ∈ S) : f w = 0 := by
    by_contra h
    apply hS.mp hw
    have ho := (ha w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h
    simp [d, MeromorphicOn.divisor_apply (fun z _ => hm z) (hball hw), ho]
  have hdpos {w : ℂ} (hw : w ∈ S) : 0 < d w := by
    apply lt_of_le_of_ne _ (Ne.symm (hS.mp hw))
    have horder := (ha w).meromorphicOrderAt_nonneg
    dsimp only [d]
    rwa [MeromorphicOn.divisor_apply (fun z _ => hm z) (hball hw), WithTop.untop₀_nonneg]
  have hdivSphere : MeromorphicOn.divisor f (sphere (0 : ℂ) R) = 0 := by
    ext z
    by_cases hz : z ∈ sphere (0 : ℂ) R
    · rw [MeromorphicOn.divisor_apply (fun z _ => hm z) hz,
          (ha z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hsphere z hz)]
      simp
    · exact (MeromorphicOn.divisor f (sphere (0 : ℂ) R)).apply_eq_zero_of_notMem hz
  let P (z : ℂ) := ∏ w ∈ S, Complex.canonicalFactor R w z ^ d w
  have hformula {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (hzf : f z ≠ 0) : g z = P z * f z := by
    rw [D.eq_smul_meromorphicTrailingCoeffAt hz hR, hdivSphere,
      (ha z).meromorphicTrailingCoeffAt_of_ne_zero hzf]
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, neg_zero, zpow_zero,
      finprod_one, mul_one, smul_eq_mul]
    congr 1
    change (∏ᶠ w, meromorphicTrailingCoeffAt (canonicalFactor R w) z ^ d w) = P z
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun w hw => ?_
      have hzw : z ∈ ({w} : Set ℂ)ᶜ := by
        intro he
        exact hzf (by simpa [Set.mem_singleton_iff.mp he] using hSzero hw)
      rw [(analyticOnNhd_canonicalFactor R w z hzw).meromorphicTrailingCoeffAt_of_ne_zero
        (canonicalFactor_ne_zero (hball hw) hz (by simpa using hzw))]
    · intro w hw
      by_contra h
      exact hw (by simp [not_ne_iff.mp (hS.not.mp h)])
  have hGbd (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ‖g z‖ ≤ B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((D.analyticOnNhd.mono (closure_ball_subset_closedBall)).differentiableOn.diffContOnCl) _
      (subset_closure hz)
    intro w hw
    rw [frontier_ball (0 : ℂ) (ne_of_gt hR)] at hw
    rw [hformula (sphere_subset_closedBall hw) (hsphere w hw), norm_mul]
    have hnormP : ‖P w‖ = 1 := by
      simp only [P, norm_prod, norm_zpow]
      exact Finset.prod_eq_one fun w' hw' => by rw [norm_canonicalFactor_eval_circle_eq_one (hball hw') hw, one_zpow]
    rw [hnormP, one_mul]
    exact hb w hw
  have h0B : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have hP0 : 1 ≤ ‖P 0‖ := by
    simp only [P, norm_prod, norm_zpow]
    calc
      1 = ∏ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) ?_
    intro w hw
    have hwne : w ≠ 0 := fun h => h0 (h ▸ hSzero hw)
    have hn : ‖w‖ < R := mem_ball_zero_iff.mp (hball hw)
    have hf0 : ‖canonicalFactor R w 0‖ = R / ‖w‖ := by
      simp [canonicalFactor_apply, abs_of_pos hR, pow_two, mul_div_mul_left _ _ hR.ne']
    rw [hf0]
    exact one_le_zpow₀ ((le_div_iff₀ (norm_pos_iff.mpr hwne)).mpr (by simpa using hn.le)) (hdpos hw).le
  have hcompare : ‖f 0‖ ≤ ‖g 0‖ := by
    rw [hformula h0B h0, norm_mul]
    simpa using mul_le_mul_of_nonneg_right hP0 (norm_nonneg (f 0))
  have hlocal : g =ᶠ[𝓝 0] fun z => P z * f z := by
    have hn : ∀ᶠ z : ℂ in 𝓝 0, z ∈ closedBall 0 R := closedBall_mem_nhds _ hR
    filter_upwards [hn, (hf 0).continuousAt.eventually_ne h0] with z hz hfz
    exact hformula hz hfz
  have hla (w : ℂ) (hw : w ∈ S) : DifferentiableAt ℂ (canonicalFactor R w) 0 :=
    (analyticOnNhd_canonicalFactor R w 0 (by
      simpa using (show (0 : ℂ) ≠ w from fun h => h0 (h.symm ▸ hSzero hw)))).differentiableAt
  have hne (w : ℂ) (hw : w ∈ S) : canonicalFactor R w 0 ≠ 0 :=
    canonicalFactor_ne_zero (hball hw) h0B (fun h => h0 (h.symm ▸ hSzero hw))
  have hld : logDeriv g 0 = logDeriv f 0 + ∑ w ∈ S, (d w : ℂ) * logDeriv (canonicalFactor R w) 0 := by
    rw [logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
    · unfold P
      rw [logDeriv_prod, add_comm]
      · congr 1
        exact Finset.sum_congr rfl fun w hw => logDeriv_fun_zpow (hla w hw) (d w)
      · exact fun w hw => zpow_ne_zero _ (hne w hw)
      · exact fun w hw => (hla w hw).zpow (Or.inl (hne w hw))
    · exact Finset.prod_ne_zero_iff.mpr fun w hw => zpow_ne_zero _ (hne w hw)
    · exact h0
    · exact .fun_finsetProd fun w hw => (hla w hw).zpow (Or.inl (hne w hw))
    · exact hf 0
  have hld_re : (logDeriv g 0).re = (logDeriv f 0).re +
      ∑ w ∈ S, (d w : ℝ) * (logDeriv (canonicalFactor R w) 0).re := by
    rw [hld, add_re, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun w hw => by simp [Complex.mul_re]
  have hcneg (w : ℂ) (hw : w ∈ S) : (logDeriv (canonicalFactor R w) 0).re ≤ 0 := by
    have hneg := hleft w (hSzero hw)
    have hwne : w ≠ 0 := fun h => h0 (h ▸ hSzero hw)
    have hnorm := norm_pos_iff.mpr hwne
    have hwr := mem_ball_zero_iff.mp (hball hw)
    rw [canonicalFactor_logDeriv_zero_re hR hwne, sub_nonpos]
    have hdiv := div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) (pow_pos hnorm 2)
      (show ‖w‖^2 ≤ R^2 by gcongr)
    simpa only [neg_div, neg_le_neg_iff] using hdiv
  let w : ℂ := -(t : ℂ)
  have hw : w ∈ S := by
    have hwR : w ∈ ball (0 : ℂ) R := by simpa [w, mem_ball_zero_iff, abs_of_pos ht] using htR
    apply hS.mpr
    dsimp only [d]
    rw [MeromorphicOn.divisor_apply (fun z _ => hm z) hwR]
    intro h
    have horder : meromorphicOrderAt f w = 0 := by
      lift meromorphicOrderAt f w to ℤ using htop w with j hj
      simpa [WithTop.untop₀_coe] using h
    exact ((ha w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp horder) hz0
  have hsum : ∑ z ∈ S, (d z : ℝ) * (logDeriv (canonicalFactor R z) 0).re ≤
      -t⁻¹ + t / R^2 := by
    have hsingle : ∑ z ∈ S, (d z : ℝ) * (logDeriv (canonicalFactor R z) 0).re ≤
        (d w : ℝ) * (logDeriv (canonicalFactor R w) 0).re := by
      rw [← Finset.sum_erase_add S _ hw]
      have hrest : ∑ z ∈ S.erase w, (d z : ℝ) * (logDeriv (canonicalFactor R z) 0).re ≤ 0 :=
        sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (hdpos (mem_of_mem_erase hz)).le)
          (hcneg z (mem_of_mem_erase hz))
      linarith
    have hm : (1 : ℝ) ≤ (d w : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ d w by linarith [hdpos hw])
    refine hsingle.trans ?_
    have hr := mul_le_mul_of_nonpos_right hm (hcneg w hw)
    have hcomp : (logDeriv (canonicalFactor R w) 0).re = -t⁻¹ + t / R^2 := by
      rw [canonicalFactor_logDeriv_zero_re hR (by simpa [w] using ht.ne')]
      simp [w, abs_of_pos ht]
      field_simp
      ring
    rw [hcomp]
    simpa [hcomp] using hr
  have hg := logDeriv_bound_no_zeros hR hB (D.analyticOnNhd.mono ball_subset_closedBall)
    (fun z hz => D.ne_zero z (ball_subset_closedBall hz)) hGbd
  have hlog := Real.log_le_log (norm_pos_iff.mpr h0) hcompare
  have hbd : 4 * (Real.log B - Real.log ‖g 0‖ + 1) / R ≤
      4 * (Real.log B - Real.log ‖f 0‖ + 1) / R := by gcongr
  linarith

end ExceptionalConductors


namespace ExceptionalConductors

open Complex DirichletCharacter Filter Finset Metric Set
open ArithmeticFunction hiding log
open scoped Topology

theorem bounded_LFunction_on_box : ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ {s : ℂ}, 1 / 4 < s.re → ‖s‖ < 4 →
      ‖χ.LFunction s‖ ≤ C * q := by
  let a (n : ℕ) := ((n : ℝ) + 1) ^ (-5 / 4 : ℝ)
  have ha : Summable a := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-5 / 4 : ℝ) < -1)
    simpa [a, Nat.cast_succ] using ((summable_nat_add_iff 1).mpr h)
  have hnon (n : ℕ) : 0 ≤ a n := by positivity
  have hts : 0 ≤ ∑' n, a n := tsum_nonneg hnon
  refine ⟨1 + 4 * ∑' n, a n, by linarith, ?_⟩
  intro q _ χ hχ s hrs hns
  rw [LFunction_partial_summation hχ hrs hns]
  let f (n : ℕ) := charPrefix χ (n + 1) *
    (((n + 1 : ℕ) : ℂ)^(-s) - ((n + 2 : ℕ) : ℂ)^(-s))
  change ‖∑' n, f n‖ ≤ _
  have hterm (n : ℕ) : ‖f n‖ ≤ (4 * (q : ℝ)) * a n := by
    rw [show ‖f n‖ = ‖charPrefix χ (n + 1)‖ * _ by exact norm_mul _ _]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ a n :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    calc
      _ ≤ (q : ℝ) * (‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) :=
        mul_le_mul (norm_charPrefix_le hχ _) (norm_cpow_diff_succ_le s (by linarith) n) (by positivity) (by positivity)
      _ ≤ (q : ℝ) * (4 * a n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hns.le hpow (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hs := (ha.mul_left (4 * (q : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc
    _ ≤ ∑' n, (4 * (q : ℝ)) * a n := hs.tsum_le_tsum hterm (ha.mul_left _)
    _ = (4 * (q : ℝ)) * ∑' n, a n := tsum_mul_left
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) q]

theorem norm_principal_le_zeta {q : ℕ} [NeZero q] {s : ℝ} (hs : 1 < s) :
    ‖LFunctionTrivChar q (s : ℂ)‖ ≤ ‖riemannZeta (s : ℂ)‖ := by
  have hso : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta hso, norm_mul, norm_prod]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro p hp
  have hr : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpow : (((p : ℝ)^(-s) : ℝ) : ℂ) = (p : ℂ)^(-(s : ℂ)) := by
    simpa using Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) p) (-s)
  rw [← hpow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hb : (p : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p) (-s)]

theorem norm_zeta_mul_quadratic_ge_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) {s : ℝ} (hs : 1 < s) :
    1 ≤ ‖riemannZeta (s : ℂ)‖ * ‖χ.LFunction (s : ℂ)‖ := by
  have h := χ.norm_LFunction_product_ge_one (show 0 < s - 1 by linarith) 0
  have h1 : (1 : ℂ) + ((s - 1 : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
  simp only [Complex.ofReal_zero, mul_zero, add_zero, hχ.sq_eq_one, h1,
    norm_mul, norm_pow] at h
  have h0 : 1 ≤ ‖LFunctionTrivChar q (s : ℂ)‖ * ‖χ.LFunction (s : ℂ)‖ := by
    by_contra! hlt
    have hp := pow_lt_pow_left₀ hlt (by positivity) (show (4 : ℕ) ≠ 0 by decide)
    change 1 ≤ ‖LFunctionTrivChar q (s : ℂ)‖ ^ 3 * ‖χ.LFunction (s : ℂ)‖ ^ 4 *
      ‖LFunctionTrivChar q (s : ℂ)‖ at h
    nlinarith only [h, hp]
  exact h0.trans (mul_le_mul_of_nonneg_right (norm_principal_le_zeta hs) (norm_nonneg _))

theorem zetaRegular_eq {s : ℂ} (hs : s ≠ 1) : LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [LFunctionTrivChar₁, hs, LFunction_modOne_eq]

theorem logDeriv_zetaRegular_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaRegular_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

theorem exists_zero_free_circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) :
    ∃ R : ℝ, 1 / 4 < R ∧ R < 1 / 2 ∧ ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0 := by
  have ha (z : ℂ) : AnalyticAt ℂ f z := (hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hm (z : ℂ) : MeromorphicAt f z := (ha z).meromorphicAt
  have htop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := by
    apply (Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall hm).mp
    refine ⟨0, ?_⟩
    rw [(ha 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0]
    exact WithTop.zero_ne_top
  let d := MeromorphicOn.divisor f (closedBall (0 : ℂ) 1)
  have hd := d.finiteSupport (isCompact_closedBall _ _)
  obtain ⟨R, hR, hRnot⟩ := (Set.Ioo_infinite (by norm_num : (1 / 4 : ℝ) < 1 / 2)).exists_notMem_finite
    (hd.image (fun z => ‖z‖))
  refine ⟨R, hR.1, hR.2, fun z hz hzf => hRnot ?_⟩
  have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
  have hzB : z ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall, dist_zero_right, hzR]; linarith [hR.2]
  refine ⟨z, ?_, hzR⟩
  change d z ≠ 0
  dsimp only [d]
  rw [MeromorphicOn.divisor_apply (fun z _ => hm z) hzB]
  intro h
  have ho : meromorphicOrderAt f z = 0 := by
    lift meromorphicOrderAt f z to ℤ using htop z with i hi
    simpa [WithTop.untop₀_coe] using h
  exact ((ha z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho) hzf

-- Apply the local disk estimate to (s - 1)ζ(s)L(s,χ) so that the pole
-- of ζ contributes the single term 1/(s - 1) on undoing the regularization.
theorem exists_logDerivative_zero_bias : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q],
    2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ.IsQuadratic →
    ∀ {s β : ℝ}, 1 < s → s < 9 / 8 → 1 / (q : ℝ) ≤ s - 1 →
    7 / 8 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
    -(logDeriv riemannZeta (s : ℂ)).re - (logDeriv χ.LFunction (s : ℂ)).re ≤
      C * Real.log q + ((s - 1)⁻¹ - (s - β)⁻¹) := by
  obtain ⟨K, hK, hKL⟩ := bounded_LFunction_on_box
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℂ) 4).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩
    (differentiable_LFunctionTrivChar₁ 1).continuous.norm.continuousOn
  let B : ℝ := (1 + ‖LFunctionTrivChar₁ 1 x‖) * K
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg (LFunctionTrivChar₁ 1 x)]
  let C := 32 + (16 * Real.log B + 20) / Real.log 2
  have hC : 0 < C := by
    have := Real.log_nonneg hB
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro q _ hq χ hχ hquad s β hs hsmax hsq hβ hβ1 hzero
  have hreal : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0 : ℝ) < q := by positivity
  let f (z : ℂ) := LFunctionTrivChar₁ 1 ((s : ℂ) + z) * χ.LFunction ((s : ℂ) + z)
  have hshiftD : Differentiable ℂ (fun z : ℂ => (s : ℂ) + z) := by fun_prop
  have hf : Differentiable ℂ f :=
    ((differentiable_LFunctionTrivChar₁ 1).comp hshiftD).mul
      ((differentiable_LFunction hχ).comp hshiftD)
  have hsne : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  have hfnorm : 1 / (q : ℝ) ≤ ‖f 0‖ := by
    simp only [f, add_zero, zetaRegular_eq hsne, norm_mul]
    have hss : ‖(s : ℂ) - 1‖ = s - 1 := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hss, mul_assoc]
    calc
      _ ≤ s - 1 := hsq
      _ = (s - 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_zeta_mul_quadratic_ge_one χ hquad hs) (by linarith)
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 1 / (q : ℝ)).trans_le hfnorm)
  obtain ⟨R, hR4, hR2, hR⟩ := exists_zero_free_circle hf hf0
  have hRp : 0 < R := by linarith
  have hBdary (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖f z‖ ≤ B * q := by
    have hzabs : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    have hnorm : ‖(s : ℂ) + z‖ < 4 := by
      have hn := norm_add_le (s : ℂ) z
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hzabs] at hn
      linarith
    have hre : 1 / 4 < ((s : ℂ) + z).re := by
      have ha := (abs_le.mp (Complex.abs_re_le_norm z)).1
      simp only [add_re, ofReal_re]; linarith
    have hmax' : ‖LFunctionTrivChar₁ 1 ((s : ℂ) + z)‖ ≤ ‖LFunctionTrivChar₁ 1 x‖ :=
      hmax (by simpa [mem_closedBall, dist_zero_right] using hnorm.le)
    simp only [f, norm_mul, B]
    rw [mul_assoc]
    exact mul_le_mul (hmax'.trans (by linarith)) (hKL χ hχ hre hnorm) (norm_nonneg _) (by positivity)
  have hleft (z : ℂ) (hz : f z = 0) : z.re ≤ 0 := by
    by_contra! hzre
    have hsz : 1 < ((s : ℂ) + z).re := by simp; linarith
    have hne : (s : ℂ) + z ≠ 1 := by intro h; simp [h] at hsz
    have hZ : LFunctionTrivChar₁ 1 ((s : ℂ) + z) ≠ 0 := by
      rw [zetaRegular_eq hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re hsz)
    exact mul_ne_zero hZ (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hsz.le) hz
  have hgap : 0 < s - β := by linarith
  have hft : f (-(↑(s - β) : ℂ)) = 0 := by
    have hcast : (s : ℂ) + -(↑(s - β) : ℂ) = (β : ℂ) := by push_cast; ring
    dsimp only [f]
    rw [hcast, hzero, mul_zero]
  have hloc := local_logDeriv_of_real_zero hf hf0 hRp (by positivity : 0 < B * (q : ℝ))
    hgap (by linarith : s - β < R) hft hleft hBdary hR
  have hL0 : χ.LFunction (s : ℂ) ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simpa using hs.le)
  have hZ0 : LFunctionTrivChar₁ 1 (s : ℂ) ≠ 0 := by
    rw [zetaRegular_eq hsne]
    exact mul_ne_zero (sub_ne_zero.mpr hsne) (riemannZeta_ne_zero_of_one_lt_re (by simpa using hs))
  have hshift (g : ℂ → ℂ) (hg : DifferentiableAt ℂ g (s : ℂ)) :
      logDeriv (fun z => g ((s : ℂ) + z)) 0 = logDeriv g (s : ℂ) := by
    simp only [logDeriv_apply, add_zero]
    let a (z : ℂ) := (s : ℂ) + z
    have hda : HasDerivAt a 1 0 := (hasDerivAt_id 0).const_add (s : ℂ)
    have hdg : HasDerivAt g (deriv g (s : ℂ)) (a 0) := by simpa [a] using hg.hasDerivAt
    have hh := (hdg.comp (0 : ℂ) hda).deriv
    simpa [a, Function.comp_def] using congrArg (fun v : ℂ => v / g (s : ℂ)) hh
  have hlog : logDeriv f 0 = ((s : ℂ) - 1)⁻¹ + logDeriv riemannZeta (s : ℂ) + logDeriv χ.LFunction (s : ℂ) := by
    dsimp only [f]
    rw [logDeriv_mul, hshift, hshift, logDeriv_zetaRegular_eq (by simpa using hs)]
    · exact (differentiable_LFunction hχ) _
    · exact (differentiable_LFunctionTrivChar₁ 1) _
    · simpa using hZ0
    · simpa using hL0
    · exact ((differentiable_LFunctionTrivChar₁ 1).comp hshiftD) 0
    · exact ((differentiable_LFunction hχ).comp hshiftD) 0
  rw [hlog, add_re, add_re, ← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re] at hloc
  have hloglow : -Real.log q ≤ Real.log ‖f 0‖ := by
    simpa [one_div, Real.log_inv] using Real.log_le_log (by positivity : 0 < 1 / (q : ℝ)) hfnorm
  have hq2 : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have her1 : (s - β) / R^2 ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hR4.le 2
    linarith
  have hlogeq := Real.log_mul (ne_of_gt (zero_lt_one.trans_le hB)) hq0.ne'
  have herr : 4 * (Real.log (B * q) - Real.log ‖f 0‖ + 1) / R ≤
      16 * (Real.log B + 2 * Real.log q + 1) := by
    rw [hlogeq]
    apply (div_le_iff₀ hRp).mpr
    have hq' : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hreal
    nlinarith [mul_nonneg (show 0 ≤ R - 1 / 4 by linarith)
      (show 0 ≤ Real.log B + 2 * Real.log (q : ℝ) + 1 by linarith)]
  have hCmul : 16 * Real.log B + 20 ≤ (16 * Real.log B + 20) / Real.log 2 * Real.log (q : ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ = (16 * Real.log B + 20) / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq2 (by positivity)
  dsimp [C]
  linarith

end ExceptionalConductors


namespace ExceptionalConductors

open Finset Function Matrix Module Polynomial

theorem exists_nonsingular_minor {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I]
    (A : Matrix I J F) (hA : LinearIndependent F A.row) :
    ∃ s : I → J, (A.submatrix id s).det ≠ 0 := by
  classical
  have hrank : A.rank = Fintype.card I := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hA
  have hdim : finrank F (Submodule.span F (Set.range A.col)) = Fintype.card I :=
    A.rank_eq_finrank_span_cols.symm.trans hrank
  obtain ⟨f, hmem, _, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.col)
  choose j hj using hmem
  let E := (Fintype.equivFin I).trans (finCongr hdim.symm)
  refine ⟨j ∘ E, Matrix.nonsingular_iff_det_ne_zero.mp <| Matrix.Nonsingular.of_linearIndependent_col ?_⟩
  have heq : (A.submatrix id (j ∘ E)).col = f ∘ E := funext fun i => hj (E i)
  rw [heq]
  exact hlin.comp E E.injective

-- The triangular row basis change is the one used in Granville, arXiv:2611.40179, Lemma 10.
theorem det_eq_of_lower_weight_row_change {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (w : I → ℕ) (A B : Matrix I I R)
    (hb : ∀ i, B i - A i ∈ Submodule.span R (A '' {j | w j < w i})) : A.det = B.det := by
  classical
  have hc (i : I) : ∃ c : I → R, ∑ j ∈ univ.filter (fun j => w j < w i), c j • A j = B i - A i := by
    apply (Submodule.mem_span_image_finset_iff_exists_fun' R).mp
    simpa using hb i
  choose c hc using hc
  let L : Matrix I I R := Matrix.of fun i j => (if w j < w i then c i j else 0) + if i = j then 1 else 0
  have hm : B = L * A := by
    ext i k
    have hi := congrFun (hc i) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi
    simpa only [L, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_filter] using (eq_sub_iff_add_eq.mp hi).symm
  let wd (i : I) : ℕᵒᵈ := OrderDual.toDual (w i)
  have htri : L.BlockTriangular wd := by
    intro i j hij
    change w i < w j at hij
    have hji : i ≠ j := fun h => by subst j; exact (lt_irrefl _) hij
    simp [L, hji, hij.not_gt]
  have hdiag (v : ℕᵒᵈ) : L.toSquareBlock wd v = 1 := by
    ext i j
    have hwij : w i.1 = w j.1 := congrArg OrderDual.ofDual (i.2.trans j.2.symm)
    simp [L, Matrix.toSquareBlock_def, hwij, Matrix.one_apply, ← Subtype.coe_inj]
  rw [hm, Matrix.det_mul, htri.det]
  simp [hdiag]

theorem det_dvd_of_lower_weight_row_change {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (w : I → ℕ) (A B : Matrix I I R) (p : R) (e : I → ℕ)
    (hb : ∀ i, B i - A i ∈ Submodule.span R (A '' {j | w j < w i}))
    (hdiv : ∀ i j, p ^ e i ∣ B i j) : p ^ (∑ i, e i) ∣ A.det := by
  classical
  rw [det_eq_of_lower_weight_row_change w A B hb]
  choose C hC using hdiv
  have hB : B = Matrix.of (fun i j => p ^ e i * (Matrix.of C) i j) := by
    ext i j
    exact hC i j
  rw [hB, Matrix.det_mul_column (fun i => p ^ e i) (Matrix.of C), Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

theorem dvd_eval_iterate_derivative_mul {R : Type*} [CommRing R] {a b x : R} {P Q : R[X]}
    (hP : ∀ n, a ∣ (derivative^[n] P).eval x) (hQ : ∀ n, b ∣ (derivative^[n] Q).eval x) (n : ℕ) :
    a * b ∣ (derivative^[n] (P * Q)).eval x := by
  rw [iterate_derivative_mul, eval_finsetSum]
  apply Finset.dvd_sum
  intro k hk
  rw [eval_smul, eval_mul, nsmul_eq_mul]
  exact (mul_dvd_mul (hP _) (hQ _)).trans (dvd_mul_left _ _)

theorem dvd_eval_iterate_derivative_Xpow_sub {R : Type*} [CommRing R]
    (p : ℕ) {x y : R} (h : (p : R) ∣ x ^ p - y) (n : ℕ) :
    (p : R) ∣ (derivative^[n] ((X : R[X]) ^ p - C y)).eval x := by
  cases n with
  | zero => simpa using h
  | succ n =>
    rw [Function.iterate_succ_apply, derivative_sub, derivative_X_pow,
      derivative_C, sub_zero, C_eq_natCast, iterate_derivative_natCast_mul,
      eval_mul, eval_natCast]
    exact dvd_mul_right _ _

theorem dvd_eval_iterate_derivative_replacement {R : Type*} [CommRing R]
    {x y : R} (p r j e n : ℕ) (h : (p : R) ∣ x ^ p - y) :
    (p : R) ^ e ∣ (derivative^[n] (C (y^j) * (X : R[X]) ^ r * (X ^ p - C y) ^ e)).eval x := by
  have hpow (e : ℕ) : ∀ n, (p : R)^e ∣ (derivative^[n] (((X : R[X]) ^ p - C y)^e)).eval x := by
    induction e with
    | zero => intro n; simp
    | succ e ih =>
      intro n
      rw [pow_succ, pow_succ]
      exact dvd_eval_iterate_derivative_mul ih (dvd_eval_iterate_derivative_Xpow_sub p h) n
  simpa only [one_mul] using dvd_eval_iterate_derivative_mul
    (a := (1 : R)) (P := C (y^j) * (X : R[X])^r) (fun _ => one_dvd _) (hpow e) n

end ExceptionalConductors


namespace ExceptionalConductors

open Finset Function Matrix Polynomial QuadraticAlgebra

theorem map_jetEntry {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j k : ℕ) (x y : R) :
    f (jetEntry i j k x y) = jetEntry i j k (f x) (f y) := by
  simp [jetEntry, iterate_derivative_X_pow_eq_C_mul]

theorem jet_replacement_expansion {R : Type*} [CommRing R]
    (p r j h k : ℕ) (x y : R) :
    (derivative^[k] (C (y^j) * (X : R[X]) ^ r * (X ^ p - C y)^h)).eval x =
      ∑ t ∈ range (h + 1), ((-1 : R)^t * h.choose t) *
        jetEntry (r + p*(h-t)) (j+t) k x y := by
  have he :
      C (y^j) * (X : R[X]) ^ r * (X ^ p - C y)^h =
        ∑ t ∈ range (h+1), C (((-1 : R)^t * h.choose t) * y^(j+t)) *
          X ^ (r + p*(h-t)) := by
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [pow_mul, pow_add, map_pow, map_neg, map_one, map_mul, map_natCast]
    ring
  rw [he, iterate_derivative_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [jetEntry, iterate_derivative_C_mul, eval_mul, eval_C]
  ring

def jetOrder {M K : ℕ} (p : ℕ) (i : Fin M × Fin K) : ℕ :=
  min ((i.1 : ℕ) / p) (K - 1 - (i.2 : ℕ))

-- A triangular replacement of the monomials makes every row divisible
-- by the prescribed power of p. See Guo, arXiv:2610.30476, Section 3.3.
theorem jet_det_dvd {R : Type*} [CommRing R] {M K : ℕ}
    (p : ℕ) (hp : 0 < p) (x y : Fin M × Fin K → R) (k : Fin M × Fin K → ℕ)
    (hx : ∀ a, (p : R) ∣ (x a)^p - y a) :
    (p : R) ^ (∑ i : Fin M × Fin K, jetOrder p i) ∣
      (Matrix.of fun (i a : Fin M × Fin K) => jetEntry i.1 i.2 (k a) (x a) (y a)).det := by
  classical
  let I := Fin M × Fin K
  let A : Matrix I I R := Matrix.of fun i a => jetEntry i.1 i.2 (k a) (x a) (y a)
  let e (i : I) := jetOrder p i
  let B : Matrix I I R := Matrix.of fun i a =>
    (derivative^[k a] (C ((y a)^(i.2 : ℕ)) * (X : R[X]) ^ ((i.1 : ℕ) - p * e i) *
      (X ^ p - C (y a)) ^ e i)).eval (x a)
  refine det_dvd_of_lower_weight_row_change (fun i : I => (i.1 : ℕ)) A B (p : R) e ?_ ?_
  · intro i
    have he₁ : p * e i ≤ (i.1 : ℕ) := by
      have h := (Nat.le_div_iff_mul_le hp).mp (min_le_left ((i.1 : ℕ) / p) (K - 1 - (i.2 : ℕ)))
      simpa only [e, jetOrder, Nat.mul_comm] using h
    have he₂ : (i.2 : ℕ) + e i < K := by
      have h := min_le_right ((i.1 : ℕ) / p) (K - 1 - (i.2 : ℕ))
      dsimp [e, jetOrder]
      omega
    let row (a b : ℕ) : I → R := fun c => jetEntry a b (k c) (x c) (y c)
    let c (t : ℕ) : R := (-1)^t * (e i).choose t
    have hrow : B i - A i = ∑ t ∈ range (e i), c (t+1) •
        row ((i.1 : ℕ) - p*(t+1)) ((i.2 : ℕ) + (t+1)) := by
      ext a
      have h := jet_replacement_expansion p ((i.1 : ℕ) - p * e i) (i.2 : ℕ)
        (e i) (k a) (x a) (y a)
      rw [Finset.sum_range_succ'] at h
      have hzero : (i.1 : ℕ) - p * e i + p * (e i - 0) = i.1 := by
        simpa only [Nat.sub_zero] using Nat.sub_add_cancel he₁
      simp only [hzero, add_zero, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul] at h
      simp only [Pi.sub_apply, B, A, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h, add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t + 1 ≤ e i := by simpa [Nat.succ_le_iff] using ht
      have hlo : p*(t+1) ≤ p*e i := Nat.mul_le_mul_left _ ht'
      have hindex : (i.1 : ℕ) - p * e i + p * (e i - (t+1)) = i.1 - p*(t+1) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hindex]
    rw [hrow]
    apply Submodule.sum_mem
    intro t ht
    have ht' : t + 1 ≤ e i := by simpa [Nat.succ_le_iff] using ht
    have hpos : 0 < p*(t+1) := Nat.mul_pos hp (Nat.succ_pos _)
    have hi₁ : (i.1 : ℕ) - p*(t+1) < i.1 := by
      have := Nat.mul_le_mul_left p ht'
      omega
    have hi₂ : (i.2 : ℕ) + (t+1) < K := by omega
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(⟨_, hi₁.trans i.1.isLt⟩, ⟨_, hi₂⟩), hi₁, rfl⟩
  · intro i a
    exact dvd_eval_iterate_derivative_replacement p _ _ _ _ (hx a)

abbrev JetGrid (M : ℕ) := Fin (M.sqrt + 1) × Fin (M.sqrt + 1)

def jetGridPoint (D : ℤ) {M : ℕ} (a : JetGrid M) : QuadraticAlgebra ℤ D 0 :=
  ⟨a.1.val, a.2.val⟩

theorem exists_quadratic_jet_minor {D : ℤ} {M : ℕ} [Fact M.Prime] (hM : 2 < M)
    {a : AlgebraicClosure (ZMod M)} (ha : a ^ 2 = D) (ha0 : a ≠ 0) (haF : a ^ M = -a)
    {K : ℕ} (hK : K ≤ M) :
    ∃ s : Fin M × Fin K → JetGrid M × Fin K,
      (Matrix.of fun (i j : Fin M × Fin K) =>
        jetEntry i.1 i.2 (s j).2 (jetGridPoint D (s j).1) (star (jetGridPoint D (s j).1))).det ≠ 0 := by
  classical
  let I := Fin M × Fin K
  let R := QuadraticAlgebra ℤ D 0
  let F := AlgebraicClosure (ZMod M)
  let f : R →+* F := quadraticReduction D a ha
  let z : JetGrid M → R := jetGridPoint D
  let x : JetGrid M → F := f ∘ z
  let y : JetGrid M → F := f ∘ star ∘ z
  have hn : M.sqrt + 1 ≤ M := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt.mpr
    nlinarith
  have hcard : M ≤ Fintype.card (JetGrid M) := by
    simpa [JetGrid] using (Nat.lt_succ_sqrt M).le
  have hx : Injective x := quad_grid_reduction_injective hM ha0 haF hn
  have hy (u : JetGrid M) : y u = (x u)^M := quadraticReduction_frobenius haF (z u)
  let e (i : I) : ℕ × ℕ := (i.1, i.2)
  have he : Injective e := fun i j h => Prod.ext
    (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hd (i : I) : (e i).1 + M * (e i).2 < Fintype.card (JetGrid M) * K := by
    calc
      _ < M * ((i.2 : ℕ) + 1) := by
        rw [Nat.mul_succ]
        simp [e, add_comm, i.1.isLt]
      _ ≤ M * K := Nat.mul_le_mul_left _ i.2.isLt
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  let A : Matrix I (JetGrid M × Fin K) F := Matrix.of fun i j =>
    jetEntry i.1 i.2 j.2 (x j.1) (y j.1)
  have hlin : LinearIndependent F A.row :=
    jetRows_linearIndependent_of_frobenius e he (fun i => i.1.isLt) x y hx hy K hK hd
  obtain ⟨s, hs⟩ := exists_nonsingular_minor A hlin
  let B : Matrix I I R := Matrix.of fun i j => jetEntry i.1 i.2 (s j).2 (z (s j).1) (star (z (s j).1))
  have hmap : B.map f = A.submatrix id s := by
    ext i j
    exact map_jetEntry f _ _ _ _ _
  refine ⟨s, ?_⟩
  change B.det ≠ 0
  intro h
  apply hs
  rw [← hmap]
  change (f.mapMatrix B).det = 0
  rw [← RingHom.map_det, h, map_zero]

end ExceptionalConductors


namespace ExceptionalConductors

open Finset Matrix Polynomial QuadraticAlgebra Real

noncomputable def quadHeight {D : ℤ} (w : ℝ) (z : QuadraticAlgebra ℤ D 0) : ℝ :=
  |(z.re : ℝ)| + w * |(z.im : ℝ)|

theorem quadHeight_nonneg {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (z : QuadraticAlgebra ℤ D 0) :
    0 ≤ quadHeight w z := by unfold quadHeight; positivity

@[simp] theorem quadHeight_zero {D : ℤ} (w : ℝ) :
    quadHeight w (0 : QuadraticAlgebra ℤ D 0) = 0 := by simp [quadHeight]

@[simp] theorem quadHeight_one {D : ℤ} (w : ℝ) :
    quadHeight w (1 : QuadraticAlgebra ℤ D 0) = 1 := by simp [quadHeight]

@[simp] theorem quadHeight_neg {D : ℤ} (w : ℝ) (x : QuadraticAlgebra ℤ D 0) :
    quadHeight w (-x) = quadHeight w x := by simp [quadHeight]

@[simp] theorem quadHeight_star {D : ℤ} (w : ℝ) (x : QuadraticAlgebra ℤ D 0) :
    quadHeight w (star x) = quadHeight w x := by simp [quadHeight]

theorem quadHeight_natCast_mul {D : ℤ} (w : ℝ) (n : ℕ) (x : QuadraticAlgebra ℤ D 0) :
    quadHeight w ((n : QuadraticAlgebra ℤ D 0) * x) = (n : ℝ) * quadHeight w x := by
  simp only [quadHeight, re_mul, im_mul, re_natCast, im_natCast, mul_zero, zero_mul,
    add_zero, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  ring

theorem quadHeight_ge_one {D : ℤ} {w : ℝ} (hw : 1 ≤ w) {z : QuadraticAlgebra ℤ D 0}
    (hz : z ≠ 0) : 1 ≤ quadHeight w z := by
  unfold quadHeight
  by_cases h : z.re = 0
  · have hi : z.im ≠ 0 := fun hi => hz (QuadraticAlgebra.ext h hi)
    have h' : 1 ≤ |(z.im : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    rw [h, Int.cast_zero, abs_zero, zero_add]
    exact one_le_mul_of_one_le_of_one_le hw h'
  · have hh : 1 ≤ |(z.re : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact hh.trans (le_add_of_nonneg_right (by positivity))

theorem quadHeight_add {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (x y : QuadraticAlgebra ℤ D 0) :
    quadHeight w (x + y) ≤ quadHeight w x + quadHeight w y := by
  simp only [quadHeight, re_add, im_add, Int.cast_add]
  have h₁ := abs_add_le (x.re : ℝ) y.re
  have h₂ := mul_le_mul_of_nonneg_left (abs_add_le (x.im : ℝ) y.im) hw
  linarith

theorem quadHeight_mul {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (hD : |(D : ℝ)| ≤ w^2)
    (x y : QuadraticAlgebra ℤ D 0) :
    quadHeight w (x * y) ≤ quadHeight w x * quadHeight w y := by
  simp only [quadHeight, re_mul, im_mul, zero_mul, add_zero, Int.cast_add, Int.cast_mul]
  refine (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw)).trans ?_
  simp only [abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hD
    (mul_nonneg (abs_nonneg (x.im : ℝ)) (abs_nonneg (y.im : ℝ)))]

theorem quadHeight_sum {D : ℤ} {w : ℝ} (hw : 0 ≤ w) {I : Type*}
    (S : Finset I) (f : I → QuadraticAlgebra ℤ D 0) :
    quadHeight w (∑ i ∈ S, f i) ≤ ∑ i ∈ S, quadHeight w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (quadHeight_add hw _ _).trans (add_le_add_right ih _)

theorem quadHeight_prod {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (hD : |(D : ℝ)| ≤ w^2)
    {I : Type*} (S : Finset I) (f : I → QuadraticAlgebra ℤ D 0) :
    quadHeight w (∏ i ∈ S, f i) ≤ ∏ i ∈ S, quadHeight w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (quadHeight_mul hw hD _ _).trans (mul_le_mul_of_nonneg_left ih (quadHeight_nonneg hw _))

theorem quadHeight_pow {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (hD : |(D : ℝ)| ≤ w^2)
    (x : QuadraticAlgebra ℤ D 0) (n : ℕ) :
    quadHeight w (x^n) ≤ quadHeight w x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (quadHeight_mul hw hD _ _).trans (mul_le_mul_of_nonneg_right ih (quadHeight_nonneg hw _))

theorem quadHeight_det {D : ℤ} {w : ℝ} (hw : 0 ≤ w) (hD : |(D : ℝ)| ≤ w^2)
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I (QuadraticAlgebra ℤ D 0))
    (b : I → ℝ) (hb : ∀ i j, quadHeight w (A i j) ≤ b i) :
    quadHeight w A.det ≤ ((Fintype.card I).factorial : ℝ) * ∏ i, b i := by
  classical
  rw [Matrix.det_apply]
  refine (quadHeight_sum hw _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, ∏ i, b i := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hsign : ∀ z : QuadraticAlgebra ℤ D 0,
          quadHeight w (Equiv.Perm.sign σ • z) = quadHeight w z := by
        intro z
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh
        · simp [hh]
        · simp [hh]
      rw [hsign, ← Equiv.prod_comp σ b]
      exact (quadHeight_prod hw hD _ _).trans
        (Finset.prod_le_prod (fun i _ => quadHeight_nonneg hw _) (fun i _ => hb (σ i) i))
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem log_primePowers_le_quadHeight {D : ℤ} {w : ℝ} (hw : 1 ≤ w)
    {z : QuadraticAlgebra ℤ D 0} (hz : z ≠ 0)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    (hdiv : ∀ p ∈ S, (p : QuadraticAlgebra ℤ D 0)^e p ∣ z) :
    (∑ p ∈ S, (e p : ℝ) * log p) ≤ log (quadHeight w z) := by
  let N := ∏ p ∈ S, p^e p
  have hN : 0 < (N : ℝ) := by
    simp only [N, Nat.cast_prod, Nat.cast_pow]
    exact Finset.prod_pos fun p hp' => pow_pos (Nat.cast_pos.mpr (hp p hp').pos) _
  have hdvd : (N : QuadraticAlgebra ℤ D 0) ∣ z := by
    simp only [N, Nat.cast_prod, Nat.cast_pow]
    refine Finset.prod_dvd_of_coprime ?_ hdiv
    intro p hp' r hr' hpr
    have hc : IsCoprime (p : QuadraticAlgebra ℤ D 0) (r : QuadraticAlgebra ℤ D 0) := by
      simpa using (((Nat.coprime_primes (hp p hp') (hp r hr')).mpr hpr).isCoprime.map
        (Int.castRingHom (QuadraticAlgebra ℤ D 0)))
    exact hc.pow
  obtain ⟨v, hv⟩ := hdvd
  have hv0 : v ≠ 0 := fun h => hz (by simp [hv, h])
  have hle : (N : ℝ) ≤ quadHeight w z := by
    rw [hv, quadHeight_natCast_mul]
    exact le_mul_of_one_le_right hN.le (quadHeight_ge_one hw hv0)
  have hlog : log (N : ℝ) = ∑ p ∈ S, (e p : ℝ) * log p := by
    simp only [N, Nat.cast_prod, Nat.cast_pow]
    rw [log_prod (fun p hp' => (pow_pos (Nat.cast_pos.mpr (hp p hp').pos) _).ne')]
    simp only [log_pow]
  exact hlog ▸ log_le_log hN hle

theorem quadHeight_jetEntry {D : ℤ} {w B : ℝ} (hw : 0 ≤ w) (hD : |(D : ℝ)| ≤ w^2)
    (hB : 1 ≤ B) {x y : QuadraticAlgebra ℤ D 0}
    (hx : quadHeight w x ≤ B) (hy : quadHeight w y ≤ B)
    {i j k M K : ℕ} (hM : 1 ≤ M) (hi : i ≤ M) (hk : k ≤ K) :
    quadHeight w (jetEntry i j k x y) ≤ (M : ℝ)^K * B^(i+j) := by
  rw [jetEntry, iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X,
    mul_assoc, quadHeight_natCast_mul, pow_add]
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hfac : (i.descFactorial k : ℝ) ≤ (M : ℝ)^K := by
    have ht : (i.descFactorial k : ℝ) ≤ (i : ℝ)^k := by exact_mod_cast i.descFactorial_le_pow k
    have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
    exact ht.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hi' _).trans (pow_le_pow_right₀ hm hk))
  have hxp : quadHeight w (x^(i-k)) ≤ B^i :=
    (quadHeight_pow hw hD _ _).trans (((pow_le_pow_left₀ (quadHeight_nonneg hw _) hx _).trans
      (pow_le_pow_right₀ hB (Nat.sub_le i k))))
  have hyp : quadHeight w (y^j) ≤ B^j :=
    (quadHeight_pow hw hD _ _).trans (pow_le_pow_left₀ (quadHeight_nonneg hw _) hy _)
  refine mul_le_mul hfac ((quadHeight_mul hw hD _ _).trans ?_)
    (quadHeight_nonneg hw _) (by positivity)
  exact mul_le_mul hxp hyp (quadHeight_nonneg hw _) (by positivity)

theorem quadHeight_jetGridPoint {D : ℤ} {M q : ℕ} (hq : 1 ≤ q) (a : JetGrid M) :
    quadHeight (√(q : ℝ)) (jetGridPoint D a) ≤ 2 * √(M : ℝ) * √(q : ℝ) := by
  have hw : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have hrt : (M.sqrt : ℝ) ≤ √(M : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' M
  have h1 : (a.1.val : ℝ) ≤ √(M : ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ a.1.isLt)).trans hrt
  have h2 : (a.2.val : ℝ) ≤ √(M : ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ a.2.isLt)).trans hrt
  change |((a.1.val : ℤ) : ℝ)| + √(q : ℝ) * |((a.2.val : ℤ) : ℝ)| ≤ _
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (q : ℝ)),
    mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg (M : ℝ))]

end ExceptionalConductors


namespace ExceptionalConductors

open Complex DirichletCharacter Finset
open ArithmeticFunction hiding log
open scoped Classical

noncomputable def weightedMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℝ :=
  (1 + (χ (n : ZMod q)).re) * vonMangoldt n / (n : ℝ)^s

theorem one_add_quadratic_re_nonneg {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (x : ZMod q) : 0 ≤ 1 + (χ x).re := by
  rcases hχ x with h | h | h <;> simp [h]

theorem weightedMangoldt_nonneg {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (s : ℝ) (n : ℕ) : 0 ≤ weightedMangoldt χ s n :=
  div_nonneg (mul_nonneg (one_add_quadratic_re_nonneg hχ _) vonMangoldt_nonneg)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weightedMangoldt_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℝ} (hs : 1 < s) :
    Summable (weightedMangoldt χ s) ∧
      (∑' n, weightedMangoldt χ s n) =
        -(logDeriv riemannZeta (s : ℂ)).re - (logDeriv χ.LFunction (s : ℂ)).re := by
  have hs' : 1 < (s : ℂ).re := by simpa
  let f (n : ℕ) := (vonMangoldt n : ℂ)
  let g (n : ℕ) := χ (n : ZMod q) * f n
  let a := LSeries.term f (s : ℂ)
  let b := LSeries.term g (s : ℂ)
  have ha : Summable a := LSeriesSummable_vonMangoldt hs'
  have hb : Summable b := LSeriesSummable_twist_vonMangoldt χ hs'
  have hterm (n : ℕ) : (a n + b n).re = weightedMangoldt χ s n := by
    by_cases hn : n = 0
    · subst n
      simp [a, b, weightedMangoldt]
    · have hp : (((n : ℝ)^s : ℝ) : ℂ) = (n : ℂ)^(s : ℂ) := by
        simpa using Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n) s
      simp only [a, b, LSeries.term_of_ne_zero hn, ← hp, add_re, div_ofReal_re,
        f, g, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero, weightedMangoldt, add_mul, one_mul, add_div]
  have hre : Summable (fun n => (a n + b n).re) := Complex.reCLM.summable (ha.add hb)
  have hza : (∑' n, a n) = -(logDeriv riemannZeta (s : ℂ)) := by
    change LSeries f (s : ℂ) = _
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs', logDeriv_apply, neg_div]
  have hzb : (∑' n, b n) = -(logDeriv χ.LFunction (s : ℂ)) := by
    change LSeries g (s : ℂ) = _
    rw [logDeriv_apply, deriv_LFunction_eq_deriv_LSeries χ hs', LFunction_eq_LSeries χ hs', ← neg_div]
    exact LSeries_twist_vonMangoldt_eq χ hs'
  refine ⟨by simpa only [hterm] using hre, ?_⟩
  simp_rw [← hterm]
  rw [← Complex.re_tsum (ha.add hb), ha.tsum_add hb, hza, hzb, Complex.add_re, Complex.neg_re,
    Complex.neg_re, sub_eq_add_neg]

theorem half_noninert_mass_le_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) {s : ℝ} (hs : 1 < s) {N : ℕ}
    (hcut : (s - 1) * Real.log N ≤ 1 / 2) :
    (1 / 2) * (primeMass N (fun _ => True) - primeMass N (fun p => χ (p : ZMod q) = -1)) ≤
      -(logDeriv riemannZeta (s : ℂ)).re - (logDeriv χ.LFunction (s : ℂ)).re := by
  classical
  let S := (Icc 1 N).filter Nat.Prime
  let w (p : ℕ) := Real.log p / p
  have hsplit : primeMass N (fun _ => True) - primeMass N (fun p => χ (p : ZMod q) = -1) =
      ∑ p ∈ S, (if χ (p : ZMod q) = -1 then 0 else w p) := by
    have hS : S.filter (fun p : ℕ => χ (p : ZMod q) = -1) =
        (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ χ (p : ZMod q) = -1) := by
      ext p
      simp only [S, mem_filter]
      tauto
    simp only [primeMass, and_true]
    change (∑ p ∈ S, w p) - (∑ p ∈ _, _) = _
    rw [← hS, show (∑ p ∈ S.filter (fun p : ℕ => χ (p : ZMod q) = -1), w p) =
      (∑ p ∈ S, if χ (p : ZMod q) = -1 then w p else 0) from
        sum_filter (fun p : ℕ => χ (p : ZMod q) = -1) w, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by split_ifs <;> simp
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (1 / 2) * (if χ (p : ZMod q) = -1 then 0 else w p) ≤ weightedMangoldt χ s p := by
    have hp' := mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
    have hpN : Real.log p ≤ Real.log N :=
      Real.log_le_log hp0 (by exact_mod_cast (mem_Icc.mp hp'.1).2)
    split_ifs with h
    · simpa using weightedMangoldt_nonneg hχ s p
    have hpow : (1 / 2 : ℝ) ≤ (p : ℝ)^(1 - s) := by
      rw [Real.rpow_def_of_pos hp0]
      have hlo : (s - 1) * Real.log p ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hpN (sub_nonneg.mpr hs.le)).trans hcut
      linarith only [Real.add_one_le_exp (Real.log p * (1 - s)), hlo]
    have hc : 1 ≤ 1 + (χ (p : ZMod q)).re := by
      rcases hχ (p : ZMod q) with hh | hh | hh
      · simp [hh]
      · norm_num [hh]
      · exact (h hh).elim
    calc
      _ ≤ (p : ℝ)^(1 - s) * w p :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg (Real.log_natCast_nonneg _) hp0.le)
      _ = Real.log p / (p : ℝ)^s := by
        dsimp only [w]
        rw [Real.rpow_sub hp0, Real.rpow_one]
        field_simp
      _ ≤ _ := by
        rw [weightedMangoldt, vonMangoldt_apply_prime hp'.2]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hc)
          (Real.rpow_nonneg hp0.le _)
  obtain ⟨hsum, heq⟩ := weightedMangoldt_logDeriv χ hs
  rw [hsplit, Finset.mul_sum, ← heq]
  exact (Finset.sum_le_sum hpoint).trans (hsum.sum_le_tsum S (fun p _ => weightedMangoldt_nonneg hχ s p))

end ExceptionalConductors


namespace ExceptionalConductors

open Finset Matrix Real

theorem sum_fin_nat_val_real {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, ((i : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Finset.sum_range_id_mul_two n)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn,
    Nat.cast_one, Nat.cast_sum] at h
  rw [Fin.sum_univ_eq_sum_range]
  linarith only [h]

theorem sum_jet_degrees {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (∑ i : Fin M × Fin K, (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ)) =
      (M : ℝ) * (K : ℝ) * (((M : ℝ) + (K : ℝ) - 2) / 2) := by
  push_cast
  rw [Finset.sum_add_distrib]
  have h₁ : (∑ i : Fin M × Fin K, ((i.1 : ℕ) : ℝ)) =
      (K : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_fin_nat_val_real hM]
  have h₂ : (∑ i : Fin M × Fin K, ((i.2 : ℕ) : ℝ)) =
      (M : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 2) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_fin_nat_val_real hK]
  rw [h₁, h₂]
  ring

def jetTotal (M K p : ℕ) : ℕ :=
  ∑ i : Fin M × Fin K, jetOrder p i

theorem log_jet_minor_upper {D : ℤ} {M K q : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hKM : K ≤ M) (hq : 1 ≤ q) (hD : D.natAbs = q)
    (s : Fin M × Fin K → JetGrid M × Fin K) :
    let w := √(q : ℝ)
    let B := 2 * √(M : ℝ) * w
    let A := Matrix.of fun (i j : Fin M × Fin K) =>
      jetEntry i.1 i.2 (s j).2 (jetGridPoint D (s j).1) (star (jetGridPoint D (s j).1))
    A.det ≠ 0 → log (quadHeight w A.det) ≤
      (M : ℝ) * K * (2 * log M + (K : ℝ) * log M + ((M : ℝ) + K) / 2 * log B) := by
  intro w B A hA
  have hw : 1 ≤ w := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have hB : 1 ≤ B := by
    have hm : 1 ≤ √(M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hw
  have hDw : |(D : ℝ)| ≤ w^2 := by
    rw [show w^2 = (q : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _),
      ← Int.cast_abs, ← Int.natCast_natAbs, hD, Int.cast_natCast]
  let W (i : Fin M × Fin K) : ℝ := (M : ℝ)^K * B^((i.1 : ℕ) + (i.2 : ℕ))
  have hW (i) : 0 < W i := by dsimp [W]; positivity
  have hheight (i j) : quadHeight w (A i j) ≤ W i := by
    have hx := quadHeight_jetGridPoint (D := D) hq (s j).1
    exact quadHeight_jetEntry (zero_le_one.trans hw) hDw hB hx (by simpa only [quadHeight_star] using hx)
      hM i.1.isLt.le (s j).2.isLt.le
  have hd := quadHeight_det (zero_le_one.trans hw) hDw A W hheight
  let n := M*K
  have hn : Fintype.card (Fin M × Fin K) = n := by simp [n]
  rw [hn] at hd
  have hnpos : (0 : ℝ) < n := by dsimp [n]; positivity
  have hp : 0 < ∏ i : Fin M × Fin K, W i := Finset.prod_pos (fun i _ => hW i)
  have hm : (0 : ℝ) < M := by positivity
  have hk : (0 : ℝ) < K := by positivity
  have hlogW i : log (W i) = (K : ℝ) * log M +
      (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * log B := by
    simp only [W, log_mul (pow_pos hm _).ne' (pow_pos (zero_lt_one.trans_le hB) _).ne', log_pow]
  have hnlog : log (n : ℝ) ≤ 2 * log M := by
    have hkM : log (K : ℝ) ≤ log M := log_le_log hk (by exact_mod_cast hKM)
    rw [show (n : ℝ) = (M : ℝ) * K by simp [n], log_mul hm.ne' hk.ne']
    linarith
  have hdlog := log_le_log (zero_lt_one.trans_le (quadHeight_ge_one hw hA))
    (hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ)^n) hp.le))
  rw [log_mul (pow_pos hnpos _).ne' hp.ne', log_pow, log_prod (fun i _ => (hW i).ne')] at hdlog
  simp_rw [hlogW] at hdlog
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_jet_degrees hM hK,
    Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul] at hdlog
  refine hdlog.trans ?_
  have hnval : (n : ℝ) = (M : ℝ) * K := by simp [n]
  rw [← hnval]
  nlinarith only [mul_le_mul_of_nonneg_left hnlog hnpos.le,
    mul_nonneg hnpos.le (log_nonneg hB)]

theorem cast_nat_div_lower {i p : ℕ} (hp : 0 < p) :
    (i : ℝ) / p - 1 ≤ ((i / p : ℕ) : ℝ) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hm : ((i % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt i hp
  have he : ((i % p : ℕ) : ℝ) + (p : ℝ) * ((i / p : ℕ) : ℝ) = (i : ℝ) := by
    exact_mod_cast Nat.mod_add_div i p
  rw [show (i : ℝ) / p - 1 = ((i : ℝ) - p) / p by field_simp]
  apply (div_le_iff₀ hp').mpr
  linarith only [hm, he]

theorem jetTotal_lower {M p t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 1000*(t+1)) (hp : 1000 ≤ p) :
    (M : ℝ) * ((10*t : ℕ) : ℝ) * ((9/10 : ℝ) * (((M : ℝ)-1)/2 / p - 1)) ≤
      (jetTotal M (10*t) p : ℝ) := by
  have hp0 : 0 < p := by omega
  have h : ∀ i : Fin M, (9*t : ℝ) * ((i : ℕ) / (p : ℝ) - 1) ≤
      ∑ j : Fin (10*t), (jetOrder p (i,j) : ℝ) := by
    intro i
    have hquot : (i : ℕ) / p ≤ t := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp0).mpr
      have ht := Nat.mul_le_mul_right (t+1) hp
      simpa [Nat.mul_comm] using i.isLt.trans_le (hMt.trans ht)
    let f (j : ℕ) : ℝ := (min ((i : ℕ) / p) (10*t - 1 - j) : ℕ)
    change _ ≤ ∑ j : Fin (10*t), f (j : ℕ)
    rw [Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ j ∈ range (9*t), (((i : ℕ) : ℝ) / p - 1) := by
        simp only [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ ∑ j ∈ range (9*t), f j := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hv : (i : ℕ) / p ≤ 10*t - 1 - j := by omega
        simpa only [f, min_eq_left hv] using (cast_nat_div_lower (i := (i : ℕ)) hp0)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin M))) => h i)
  simp only [jetTotal, Nat.cast_sum, Fintype.sum_prod_type]
  refine le_trans ?_ hsum
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, sum_fin_nat_val_real hM]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem frobenius_middle_prime_mass {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hprim : χ.IsPrimitive)
    {M : ℕ} (hM : 1000 ≤ M) (hMp : M.Prime) (hMχ : χ (M : ZMod q) = -1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 1000 ≤ p ∧ p ≤ M/100 ∧ χ (p : ZMod q) = -1) :
    (∑ p ∈ S, log p / p) ≤ (3/4 : ℝ) * log M + log q + (5 + 2 * log 2) := by
  classical
  let t := M/1000
  let K := 10*t
  have ht : 0 < t := by dsimp [t]; omega
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hKM : K ≤ M := by dsimp [K, t]; omega
  have hMnat : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by positivity
  have hK0 : (0 : ℝ) < K := by positivity
  have hMreal : (1000 : ℝ) ≤ M := by exact_mod_cast hM
  have hKbound : (K : ℝ) ≤ (M : ℝ)/100 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    exact_mod_cast (show K*100 ≤ M by dsimp [K, t]; omega)
  obtain ⟨D, hD, hF⟩ := quadratic_frobenius_of_inert_prime χ hχ hprim
  let : Fact M.Prime := ⟨hMp⟩
  obtain ⟨a, ha0, ha, haF⟩ := hF M (by omega) hMχ
  obtain ⟨s, hs⟩ := exists_quadratic_jet_minor (by omega : 2 < M) ha ha0 haF hKM
  let x (j : Fin M × Fin K) := jetGridPoint D (s j).1
  let A := Matrix.of fun (i j : Fin M × Fin K) => jetEntry i.1 i.2 (s j).2 (x j) (star (x j))
  have hA : A.det ≠ 0 := hs
  have hdiv (p : ℕ) (hp : p ∈ S) : (p : QuadraticAlgebra ℤ D 0)^(jetTotal M K p) ∣ A.det := by
    have h := hS p hp
    let : Fact p.Prime := ⟨h.1⟩
    obtain ⟨b, hb0, hb, hbF⟩ := hF p (by omega) h.2.2.2
    exact jet_det_dvd p h.1.pos x (fun j => star (x j)) (fun j => (s j).2)
      (fun j => quad_dvd_pow_sub_star (by omega) (ha := hb) hb0 hbF (x j))
  let w := √(q : ℝ)
  let B := 2 * √(M : ℝ) * w
  have hw : 1 ≤ w := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have hB : 1 ≤ B := by
    have hm : 1 ≤ √(M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hMnat)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hw
  have hlow := log_primePowers_le_quadHeight hw hA S (fun p hp => (hS p hp).1) (jetTotal M K) hdiv
  have hhigh := log_jet_minor_upper hMnat hK hKM hq hD s hs
  change log (quadHeight w A.det) ≤
      (M : ℝ) * K * (2 * log M + (K : ℝ) * log M + ((M : ℝ) + K) / 2 * log B) at hhigh
  let U := ∑ p ∈ S, log p / p
  let Θ := ∑ p ∈ S, log p
  have hU : 0 ≤ U := sum_nonneg (fun p _ => div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p))
  have htM : M ≤ 1000*(t+1) := by dsimp [t]; omega
  have hweight :
      (M : ℝ)*K*((9/10 : ℝ)*(((M : ℝ)-1)/2*U - Θ)) ≤
        ∑ p ∈ S, (jetTotal M K p : ℝ) * log p := by
    calc
      _ = ∑ p ∈ S, ((M : ℝ)*K*((9/10 : ℝ)*(((M : ℝ)-1)/2 / p - 1))) * log p := by
        symm
        calc
          _ = ∑ p ∈ S, ((M : ℝ)*K*(9/10 : ℝ))*((((M : ℝ)-1)/2)*(log p/p) - log p) := by
            apply sum_congr rfl
            intro p hp
            ring
          _ = _ := by
            rw [← mul_sum, sum_sub_distrib, ← mul_sum]
            dsimp only [U, Θ]
            ring
      _ ≤ _ := sum_le_sum (fun p hp =>
        mul_le_mul_of_nonneg_right (jetTotal_lower hMnat htM (hS p hp).2.1) (log_natCast_nonneg p))
  have h0 := le_of_mul_le_mul_left (hweight.trans (hlow.trans hhigh)) (mul_pos hM0 hK0)
  have hΘ : Θ ≤ (M : ℝ)/100 * log M := by
    have hcard : S.card ≤ M/100 := by
      have hsub : S ⊆ Icc 1 (M/100) := fun p hp =>
        mem_Icc.mpr ⟨(hS p hp).1.pos, (hS p hp).2.2.1⟩
      simpa using card_le_card hsub
    have hdiv' : ((M/100 : ℕ) : ℝ) ≤ (M : ℝ)/100 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
      exact_mod_cast Nat.div_mul_le_self M 100
    calc
      _ ≤ ∑ _ ∈ S, log M := by
        apply sum_le_sum
        intro p hp
        exact log_le_log (Nat.cast_pos.mpr (hS p hp).1.pos) (by exact_mod_cast (show p ≤ M by
          exact (hS p hp).2.2.1.trans (Nat.div_le_self _ _)))
      _ = (S.card : ℝ) * log M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hdiv') (log_natCast_nonneg M)
  have hL : (4/5 : ℝ)*(M : ℝ)/2*U ≤ (9/10 : ℝ)*((M : ℝ)-1)/2*U :=
    mul_le_mul_of_nonneg_right (by linarith only [hMreal]) hU
  have hKlog := mul_le_mul_of_nonneg_right hKbound (log_natCast_nonneg M)
  have hBlog : ((M : ℝ)+K)/2 * log B ≤ (101/200 : ℝ)*(M : ℝ)*log B :=
    mul_le_mul_of_nonneg_right (by linarith only [hKbound]) (log_nonneg hB)
  have hlogM : log (M : ℝ) ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
  have hscaled : (M : ℝ) * ((4/5 : ℝ)*U/2) ≤ (M : ℝ) * (2 + (2/100 : ℝ)*log M + (101/200 : ℝ)*log B) := by
    nlinarith only [h0, hΘ, hL, hKlog, hBlog, hlogM, mul_nonneg hM0.le (log_natCast_nonneg M)]
  have hfinal := le_of_mul_le_mul_left hscaled hM0
  have hlogB : log B = log 2 + log M/2 + log q/2 := by
    have hsqM : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM0
    dsimp only [B, w]
    rw [log_mul (mul_pos (by norm_num) hsqM).ne' (zero_lt_one.trans_le hw).ne',
      log_mul (by norm_num) hsqM.ne', log_sqrt (Nat.cast_nonneg _), log_sqrt (Nat.cast_nonneg _)]
  rw [hlogB] at hfinal
  change U ≤ _
  linarith only [hfinal, log_natCast_nonneg M, log_natCast_nonneg q, log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

end ExceptionalConductors


namespace ExceptionalConductors

open Finset Real
open scoped Classical

theorem exists_inert_prime_mass_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q],
    1 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ.IsQuadratic →
    ∀ N : ℕ, primeMass N (fun p => χ (p : ZMod q) = -1) ≤ (3/4 : ℝ) * log N + log q + C := by
  classical
  obtain ⟨C₀, hC₀, hMertens⟩ := mertens_prime_mass
  let w (p : ℕ) := log p / p
  let P (X : ℕ) := (Icc 1 X).filter Nat.Prime
  have hw (p : ℕ) : 0 ≤ w p := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hP (X : ℕ) : (∑ p ∈ P X, w p) = primeMass X (fun _ => True) := by
    simp [P, w, primeMass]
  let C := (5 + 2 * log 2) + (∑ p ∈ P 1000, w p) + (log 200 + 2*C₀)
  have hCsmall : (∑ p ∈ P 1000, w p) ≤ C := by
    have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
    have h₂₀₀ : 0 ≤ log 200 := log_nonneg (by norm_num)
    dsimp only [C]
    linarith
  have hC : 0 ≤ C := (sum_nonneg (fun p _ => hw p)).trans hCsmall
  refine ⟨C, hC, ?_⟩
  intro q _ hq χ hprim hχ N
  let I := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ χ (p : ZMod q) = -1)
  let L := I.filter (fun p : ℕ => 1000 ≤ p)
  change (∑ p ∈ I, w p) ≤ _
  by_cases hL : L.Nonempty
  · let M := L.max' hL
    have hML : M ∈ L := max'_mem L hL
    have hM_I : M ∈ I := (mem_filter.mp hML).1
    have hM : 1000 ≤ M := (mem_filter.mp hML).2
    have hMprim : M.Prime := (mem_filter.mp hM_I).2.1
    have hMχ : χ (M : ZMod q) = -1 := (mem_filter.mp hM_I).2.2
    have hMN : M ≤ N := (mem_Icc.mp (mem_filter.mp hM_I).1).2
    have hmax (p : ℕ) (hp : p ∈ I) : p ≤ M := by
      by_cases hb : 1000 ≤ p
      · exact le_max' L p (mem_filter.mpr ⟨hp, hb⟩)
      · omega
    let Y := M/100
    let S := (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ 1000 ≤ p ∧ χ (p : ZMod q) = -1)
    have hmid := frobenius_middle_prime_mass hq χ hχ hprim hM hMprim hMχ S (fun p hp => by
      have h := mem_filter.mp hp
      exact ⟨h.2.1, h.2.2.1, (mem_Icc.mp h.1).2, h.2.2.2⟩)
    have hY : 1 ≤ Y := by dsimp [Y]; omega
    have hYM : Y ≤ M := Nat.div_le_self _ _
    have hsub : P Y ⊆ P M := by
      intro p hp
      have h := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h.1).1, (mem_Icc.mp h.1).2.trans hYM⟩, h.2⟩
    have hcover : I ⊆ (S ∪ P 1000) ∪ (P M \ P Y) := by
      intro p hp
      have hpM := hmax p hp
      have hp' := mem_filter.mp hp
      have hp1 := (mem_Icc.mp hp'.1).1
      by_cases hb : 1000 ≤ p
      · by_cases hy : p ≤ Y
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨hp1, hy⟩, hp'.2.1, hb, hp'.2.2⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hpM⟩, hp'.2.1⟩,
            fun h => hy (mem_Icc.mp (mem_filter.mp h).1).2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp1, by omega⟩, hp'.2.1⟩))
    have hlogM : log (M : ℝ) ≤ log Y + log 200 := by
      have hY0 : (0 : ℝ) < Y := by positivity
      have hle : (M : ℝ) ≤ (Y : ℝ)*200 := by
        exact_mod_cast (show M ≤ Y*200 by dsimp [Y]; omega)
      have h := log_le_log (Nat.cast_pos.mpr hMprim.pos) hle
      rwa [log_mul hY0.ne' (by norm_num)] at h
    have htail : (∑ p ∈ P M \ P Y, w p) ≤ log 200 + 2*C₀ := by
      have hsum : (∑ p ∈ P M \ P Y, w p) + (∑ p ∈ P Y, w p) = (∑ p ∈ P M, w p) :=
        Finset.sum_sdiff hsub
      rw [hP, hP] at hsum
      have hA := (abs_le.mp (hMertens M (by omega))).2
      have hB := (abs_le.mp (hMertens Y hY)).1
      linarith only [hsum, hA, hB, hlogM]
    have hunion (A B : Finset ℕ) : (∑ p ∈ A ∪ B, w p) ≤ (∑ p ∈ A, w p) + (∑ p ∈ B, w p) := by
      have h : (∑ p ∈ A ∪ B, w p) + (∑ p ∈ A ∩ B, w p) =
          (∑ p ∈ A, w p) + (∑ p ∈ B, w p) := Finset.sum_union_inter
      linarith only [h, Finset.sum_nonneg (s := A ∩ B) (fun p _ => hw p)]
    have hle := sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => hw p)
    have hNM : log (M : ℝ) ≤ log N := log_le_log (Nat.cast_pos.mpr hMprim.pos) (by exact_mod_cast hMN)
    dsimp only [C]
    linarith only [hle, hunion (S ∪ P 1000) (P M \ P Y), hunion S (P 1000), hmid, htail, hNM]
  · have hsub : I ⊆ P 1000 := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hp1000 : p < 1000 := lt_of_not_ge (fun h => hL ⟨p, mem_filter.mpr ⟨hp, h⟩⟩)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp'.1).1, hp1000.le⟩, hp'.2.1⟩
    have h := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
    linarith only [h, hCsmall, log_natCast_nonneg N, log_natCast_nonneg q]

end ExceptionalConductors

open ExceptionalConductors Real

theorem OMA.solution : type_of% @OMA.S_mo_322073.main := by
  classical
  obtain ⟨Cz, hCz, hzeroBias⟩ := exists_logDerivative_zero_bias
  obtain ⟨Cp, hCp, hinert⟩ := exists_inert_prime_mass_bound
  obtain ⟨Cm, hCm, hmertens⟩ := mertens_prime_mass
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  let E := (Cm + Cp) / log 2
  have hE : 0 ≤ E := div_nonneg (add_nonneg hCm hCp) hlog2.le
  obtain ⟨A, hA⟩ := exists_nat_gt (8*(Cz + 2 + E))
  have hA0 : (0 : ℝ) < A := by linarith
  let η := (2 * (A : ℝ))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max (exp (8*η)) ((2/η)^2))
  obtain ⟨d, hd, hsmall⟩ := logarithmic_gap_for_bounded_moduli Q
  let c := min d (min (log (2 : ℝ)/8) (η^2))
  have hc : 0 < c := lt_min hd (lt_min (by positivity) (by positivity))
  have hcd : c ≤ d := min_le_left _ _
  have hcl : c ≤ log (2 : ℝ)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ η^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro q hq hn χ hprim hχ β hlo hhi
  let : NeZero q := hn
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by positivity
  have hlogq : 0 < log (q : ℝ) := log_modulus_pos hq
  have hlogq2 : log (2 : ℝ) ≤ log (q : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hq)
  by_cases hqQ : q ≤ Q
  · exact hsmall hq hqQ χ hprim β (lt_of_le_of_lt (sub_le_sub_left
      (div_le_div_of_nonneg_right hcd hlogq.le) _) hlo) hhi
  intro hzero
  have hQq : (Q : ℝ) < q := by exact_mod_cast (lt_of_not_ge hqQ)
  have hQlarge : max (exp (8*η)) ((2/η)^2) < (q : ℝ) := hQ.trans hQq
  have hloglarge : 8*η < log (q : ℝ) := by
    rw [← log_exp (8*η)]
    exact log_lt_log (exp_pos _) ((le_max_left _ _).trans_lt hQlarge)
  have hsq : 2/η ≤ √(q : ℝ) := le_sqrt_of_sq_le ((le_max_right _ _).trans_lt hQlarge).le
  have hlogle : log (q : ℝ) ≤ η*(q : ℝ) := by
    have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hq0)
    rw [log_sqrt hq0.le] at h1
    have h2 := (div_le_iff₀ hη).mp hsq
    calc
      _ ≤ 2 * √(q : ℝ) := by linarith
      _ ≤ (√(q : ℝ) * η) * √(q : ℝ) := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)
      _ = _ := by rw [mul_comm (√(q : ℝ)) η, mul_assoc, ← pow_two, sq_sqrt hq0.le]
  let s := 1 + η/log (q : ℝ)
  have hstep : s-1 = η/log (q : ℝ) := by dsimp [s]; ring
  have hs : 1 < s := by dsimp [s]; linarith [div_pos hη hlogq]
  have hsmax : s < 9/8 := by
    have ht : η/log (q : ℝ) < 1/8 := (div_lt_iff₀ hlogq).mpr (by linarith)
    dsimp [s]
    linarith
  have hsqstep : 1/(q : ℝ) ≤ s-1 := by
    rw [hstep]
    apply (div_le_div_iff₀ hq0 hlogq).mpr
    simpa using hlogle
  have hβ7 : 7/8 < β := by
    have ht : c/log (q : ℝ) ≤ 1/8 := (div_le_iff₀ hlogq).mpr (by linarith)
    linarith
  have hrecip : (s-1)⁻¹ - (s-β)⁻¹ ≤ log (q : ℝ) := by
    have hp : 0 < s-1 := sub_pos.mpr hs
    have hβp : 0 < s-β := sub_pos.mpr (hhi.trans hs)
    have heq : (s-1)⁻¹ - (s-β)⁻¹ = (1-β)/((s-1)*(s-β)) := by
      field_simp
      ring
    rw [heq]
    calc
      _ ≤ (1-β)/(s-1)^2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hhi.le) (pow_pos hp _)
        (by nlinarith only [mul_le_mul_of_nonneg_left (show s-1 ≤ s-β by linarith) hp.le])
      _ ≤ (η^2/log (q : ℝ))/(s-1)^2 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hp.le _)
        have hgap : 1-β < c/log (q : ℝ) := by linarith
        exact hgap.le.trans (div_le_div_of_nonneg_right hce hlogq.le)
      _ = log (q : ℝ) := by
        rw [hstep]
        field_simp
  have hbias := hzeroBias hq χ (primitive_ne_principal hq hprim) hχ hs hsmax hsqstep hβ7 hhi hzero
  let N := q^A
  have hN : 1 ≤ N := by
    dsimp [N]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hlogN : log (N : ℝ) = (A : ℝ)*log (q : ℝ) := by simp [N, log_pow]
  have hcut : (s-1)*log (N : ℝ) ≤ 1/2 := by
    rw [hstep, hlogN]
    dsimp [η]
    apply le_of_eq
    field_simp
  have hlow := half_noninert_mass_le_logDeriv χ hχ hs hcut
  have htotal := (abs_le.mp (hmertens N hN)).1
  have hin := hinert hq1 χ hprim hχ N
  rw [hlogN] at htotal hin
  have hElog : Cm + Cp ≤ E * log (q : ℝ) := by
    calc
      _ = E * log (2 : ℝ) := by dsimp [E]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogq2 hE
  have hAlog := mul_lt_mul_of_pos_right hA hlogq
  linarith only [hrecip, hbias, hlow, htotal, hin, hElog, hAlog, hlogq, mul_nonneg hE hlogq.le]
