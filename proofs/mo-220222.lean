import OMAStatements.S_mo_220222

namespace OMA.P_mo_220222

open OMA.S_mo_220222

/-- Counting lemma: if `w ^ n = u ^ e` with `u ≥ 2` and `e ≥ 1` then `n ≤ u * e`. -/
theorem aux (w u n e : ℕ) (hu : 2 ≤ u) (he : 1 ≤ e) (h : w ^ n = u ^ e) : n ≤ u * e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hue : 2 ≤ u ^ e := le_trans hu (Nat.le_self_pow (by omega) u)
  have hw : 2 ≤ w := by
    by_contra hw
    have hw' : w = 0 ∨ w = 1 := by omega
    rcases hw' with rfl | rfl
    · rw [zero_pow (show n ≠ 0 by omega)] at h
      omega
    · rw [one_pow] at h
      omega
  have h1 : 2 ^ n ≤ w ^ n := Nat.pow_le_pow_left hw n
  have hlt : u < 2 ^ u := Nat.lt_two_pow_self
  have h2 : u ^ e ≤ (2 ^ u) ^ e := Nat.pow_le_pow_left hlt.le e
  rw [← pow_mul] at h2
  have h3 : 2 ^ n ≤ 2 ^ (u * e) :=
    calc 2 ^ n ≤ w ^ n := h1
      _ = u ^ e := h
      _ ≤ 2 ^ (u * e) := h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

/-- If a rational `r` satisfies `r ^ n = (a ^ 2) ^ d` with `a ≠ 0, 1, -1`, then
`n ≤ 2 * (|num a| + den a) * d`. -/
theorem nat_bound (a r : ℚ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ -1) (n d : ℕ) (hd : 1 ≤ d)
    (h : r ^ n = (a ^ 2) ^ d) : n ≤ 2 * (a.num.natAbs + a.den) * d := by
  have h' : r ^ n = a ^ (2 * d) := by rw [h, ← pow_mul]
  have hnum : r.num.natAbs ^ n = a.num.natAbs ^ (2 * d) := by
    have h1 := congrArg Rat.num h'
    rw [Rat.num_pow, Rat.num_pow] at h1
    have h2 := congrArg Int.natAbs h1
    rwa [Int.natAbs_pow, Int.natAbs_pow] at h2
  have hden : r.den ^ n = a.den ^ (2 * d) := by
    have h1 := congrArg Rat.den h'
    rwa [Rat.den_pow, Rat.den_pow] at h1
  have hnum0 : a.num ≠ 0 := Rat.num_ne_zero.mpr ha0
  have hden0 : 0 < a.den := a.den_pos
  by_cases hu : 2 ≤ a.num.natAbs
  · have h1 := aux _ _ _ _ hu (by omega) hnum
    nlinarith [Nat.zero_le (a.den * d)]
  · by_cases hv : 2 ≤ a.den
    · have h1 := aux _ _ _ _ hv (by omega) hden
      nlinarith [Nat.zero_le (a.num.natAbs * d)]
    · exfalso
      have h1 : a.num.natAbs = 1 := by
        have : 0 < a.num.natAbs := Int.natAbs_pos.mpr hnum0
        omega
      have h2 : a.den = 1 := by omega
      have hq : (a.num : ℚ) = a := (Rat.den_eq_one_iff a).mp h2
      rcases Int.natAbs_eq a.num with h3 | h3
      · rw [h1] at h3
        apply ha1
        rw [← hq, h3]
        norm_num
      · rw [h1] at h3
        apply ha2
        rw [← hq, h3]
        norm_num

theorem small (n : ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 2) : n * n.totient ≤ 2 := by
  interval_cases n <;> simp [Nat.totient_two]

/-- Key estimate: `n * φ(n) ≤ 2 * (|num a| + den a) * k_n`.  Proof idea: with `K = ℚ(ζ_n)`
(a CM field, abelian over `ℚ`) and `E = K(α)`, the field norm `ν = N_{E/K}(α)` lies in `K` and
satisfies `ν ^ n = a ^ d` with `d = [E : K]`.  Complex conjugation commutes with all embeddings of
`K`, so `ν * conj ν` is a rational `r` with `r ^ n = (a ^ 2) ^ d`, which bounds `n` by a constant
times `d`; finally `k_n = φ(n) * d`. -/
theorem key (a : ℚ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ -1) (n : ℕ) (hn : 1 ≤ n) :
    n * n.totient ≤ 2 * (a.num.natAbs + a.den) * k a n := by
  have hnum0 : a.num ≠ 0 := Rat.num_ne_zero.mpr ha0
  have hden0 : 0 < a.den := a.den_pos
  have hupos : 0 < a.num.natAbs := Int.natAbs_pos.mpr hnum0
  have : NeZero n := ⟨by omega⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  set α : ℂ := (a : ℂ) ^ (1 / (n : ℂ)) with hαdef
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hα : α ^ n = (a : ℂ) := by
    rw [hαdef, one_div]
    exact Complex.cpow_nat_inv_pow _ (by omega)
  have hkdef : k a n = Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({ζ, α} : Set ℂ)) := rfl
  have hζint : IsIntegral ℚ ζ := (hζ.isIntegral (by omega)).tower_top
  have hαint : IsIntegral ℚ α := by
    have h1 : IsIntegral ℚ (α ^ n) := by
      rw [hα]
      have : (a : ℂ) = algebraMap ℚ ℂ a := by simp
      rw [this]
      exact isIntegral_algebraMap
    exact IsIntegral.of_pow (by omega) h1
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ} with hKdef
  have hcyc : IsCyclotomicExtension {n} ℚ K := by
    change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζint.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set E : IntermediateField K ℂ := IntermediateField.adjoin K {α} with hEdef
  have hE : E.restrictScalars ℚ = IntermediateField.adjoin ℚ ({ζ, α} : Set ℂ) :=
    IntermediateField.adjoin_simple_adjoin_simple ℚ ζ α
  have hfinK : Module.finrank ℚ ↥K = n.totient :=
    IsCyclotomicExtension.finrank ↥K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have hfree : Module.Free ↥K ↥E := Module.Free.of_divisionRing ↥K ↥E
  have hk : k a n = n.totient * Module.finrank ↥K ↥E := by
    have h1 : Module.finrank ℚ ↥(E.restrictScalars ℚ) = Module.finrank ℚ ↥E := rfl
    rw [hkdef, ← hE, h1, ← hfinK, Module.finrank_mul_finrank ℚ ↥K ↥E]
  have hfdE : FiniteDimensional ↥K ↥E :=
    IntermediateField.adjoin.finiteDimensional hαint.tower_top
  have hd : 1 ≤ Module.finrank ↥K ↥E := Module.finrank_pos
  by_cases hn2 : n ≤ 2
  · have h2 : n * n.totient ≤ 2 := small n hn hn2
    have hkpos : 1 ≤ k a n := by
      rw [hk]
      exact Nat.mul_pos (Nat.totient_pos.mpr (by omega)) hd
    have hM : 4 ≤ 2 * (a.num.natAbs + a.den) := by omega
    nlinarith
  · have hn3 : 2 < n := by omega
    have : NumberField ↥K := IsCyclotomicExtension.numberField {n} ℚ ↥K
    have : IsGalois ℚ ↥K := IsCyclotomicExtension.isGalois {n} ℚ ↥K
    have : NumberField.IsCMField ↥K :=
      IsCyclotomicExtension.Rat.isCMField ↥K ⟨n, Set.mem_singleton n, hn3⟩
    let φ : ↥K →+* ℂ := (K.val : ↥K →ₐ[ℚ] ℂ).toRingHom
    have hφinj : Function.Injective φ := Subtype.val_injective
    set x : ↥E := IntermediateField.AdjoinSimple.gen K α with hxdef
    have hxn : x ^ n = algebraMap ↥K ↥E (a : ↥K) := by
      apply Subtype.ext
      simp [hxdef, hα]
    have hν : (Algebra.norm ↥K x) ^ n = ((a : ↥K)) ^ Module.finrank ↥K ↥E := by
      rw [← map_pow, hxn, Algebra.norm_algebraMap]
    set ν : ↥K := Algebra.norm ↥K x with hνdef
    set d := Module.finrank ↥K ↥E with hddef
    have hc : ∀ ψ : ↥K →+* ℂ, ‖ψ ν‖ ^ n = ‖(a : ℂ)‖ ^ d := by
      intro ψ
      have h1 : (ψ ν) ^ n = (a : ℂ) ^ d := by
        rw [← map_pow, hν, map_pow, map_ratCast]
      rw [← norm_pow, h1, norm_pow]
    have hnorm : ∀ ψ : ↥K →+* ℂ, ‖ψ ν‖ = ‖φ ν‖ := fun ψ =>
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).mp ((hc ψ).trans (hc φ).symm)
    set γ : ↥K := ν * NumberField.IsCMField.complexConj ↥K ν with hγdef
    have hγ : ∀ ψ : ↥K →+* ℂ, ψ γ = ((‖φ ν‖ ^ 2 : ℝ) : ℂ) := by
      intro ψ
      rw [hγdef, map_mul, NumberField.IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hnorm ψ]
    have hfix : ∀ σ : ↥K ≃ₐ[ℚ] ↥K, σ γ = γ := by
      intro σ
      apply hφinj
      have h1 : φ (σ γ) = ((‖φ ν‖ ^ 2 : ℝ) : ℂ) := hγ (φ.comp σ.toRingEquiv.toRingHom)
      rw [h1, hγ φ]
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed γ).mpr hfix)
    have hrc : ((r : ℝ)) = ‖φ ν‖ ^ 2 := by
      have h1 : φ γ = (r : ℂ) := by
        rw [← hr]
        simp
      have h2 := hγ φ
      rw [h1] at h2
      exact_mod_cast h2
    have hna : ‖(a : ℂ)‖ ^ 2 = (a : ℝ) ^ 2 := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hrn : r ^ n = (a ^ 2) ^ d := by
      have h1 : ((r : ℝ)) ^ n = ((a : ℝ) ^ 2) ^ d :=
        calc ((r : ℝ)) ^ n = (‖φ ν‖ ^ 2) ^ n := by rw [hrc]
          _ = (‖φ ν‖ ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = (‖(a : ℂ)‖ ^ d) ^ 2 := by rw [hc φ]
          _ = (‖(a : ℂ)‖ ^ 2) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = ((a : ℝ) ^ 2) ^ d := by rw [hna]
      exact_mod_cast h1
    have hbd := nat_bound a r ha0 ha1 ha2 n d hd hrn
    rw [hk]
    calc n * n.totient ≤ (2 * (a.num.natAbs + a.den) * d) * n.totient :=
          Nat.mul_le_mul_right _ hbd
      _ = 2 * (a.num.natAbs + a.den) * (n.totient * d) := by ring

/-- Control: for `n = 1` the field is `ℚ` itself, so `k a 1 = 1`. -/
theorem controls_k_one (a : ℚ) : k a 1 = 1 := by
  unfold k
  have h1 : Complex.exp (2 * Real.pi * Complex.I / ((1 : ℕ) : ℂ)) = 1 := by
    simp [Complex.exp_two_pi_mul_I]
  have h2 : (a : ℂ) ^ (1 / ((1 : ℕ) : ℂ)) = (a : ℂ) := by simp
  rw [h1, h2]
  have h3 : IntermediateField.adjoin ℚ ({1, (a : ℂ)} : Set ℂ) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact one_mem _
    · exact SubfieldClass.ratCast_mem _ a
  rw [h3]
  exact IntermediateField.finrank_bot

theorem main_proof : ∀ a : ℚ, a ≠ 0 → a ≠ 1 → a ≠ -1 →
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (k a n : ℝ) ≤
        C * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / ((n : ℝ) * (n.totient : ℝ)) := by
  intro a ha0 ha1 ha2
  refine ⟨((2 * (a.num.natAbs + a.den) : ℕ) : ℝ), fun x hx => ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  have h := key a ha0 ha1 ha2 n hn.1
  have hnφn : 0 < n * n.totient := Nat.mul_pos hn.1 (Nat.totient_pos.mpr hn.1)
  have hkpos' : 0 < k a n := by
    rcases Nat.eq_zero_or_pos (k a n) with h0 | h0
    · rw [h0, mul_zero] at h
      omega
    · exact h0
  have hkpos : (0 : ℝ) < k a n := by exact_mod_cast hkpos'
  have hnφ : (0 : ℝ) < (n : ℝ) * (n.totient : ℝ) := by exact_mod_cast hnφn
  have h' : (n : ℝ) * (n.totient : ℝ) ≤ ((2 * (a.num.natAbs + a.den) : ℕ) : ℝ) * (k a n : ℝ) := by
    exact_mod_cast h
  rw [mul_one_div, div_le_div_iff₀ hkpos hnφ]
  linarith

end OMA.P_mo_220222

theorem OMA.solution : type_of% @OMA.S_mo_220222.main := by
  exact OMA.P_mo_220222.main_proof
