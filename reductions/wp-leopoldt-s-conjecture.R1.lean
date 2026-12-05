import OMAStatements.S_wp_leopoldt_s_conjecture

/-!
Reduction of Leopoldt's conjecture in the simultaneous local logarithm formulation into
the abelian case over Q (Brumer's 1967 theorem) and the non-abelian case over Q.

Unconditional results established before splitting:
1. Valuation dominance for places v of K lying above a rational prime p: whenever the
   rational p-adic valuation of q is at most exp(-N), the v-adic valuation of q in K is
   also at most exp(-N).
2. Unconditional existence and uniqueness of the continuous ring homomorphism
   scalar v : Q_p ->+* K_v for every number field K, prime p, and place v above p, obtained
   by extending the canonical embedding of Q via uniform continuity at 0 and density of Q
   in Q_p.
3. Unconditional proof of Leopoldt's conjecture for m = 0 and for all number fields K with
   finite unit group (including Q and all imaginary quadratic fields), where torsion forces
   every Z-linearly independent tuple of units to be empty.
-/

open NumberField IsDedekindDomain
open scoped BigOperators
open OMA.S_wp_leopoldt_s_conjecture

namespace OMA.R_wp_leopoldt_s_conjecture_R1

private lemma valuation_ratCast_le_of_padicValuation_le {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : PlaceAbove K p) (N : ℕ) (q : ℚ)
    (hq : Rat.padicValuation p q ≤ WithZero.exp (-(N : ℤ))) :
    v.val.valuation K (q : K) ≤ WithZero.exp (-(N : ℤ)) := by
  have hp_val : v.val.valuation K (p : K) ≤ WithZero.exp (-1 : ℤ) := by
    have hp_lt : v.val.valuation K (p : K) < 1 := by
      simpa using (v.val.valuation_lt_one_iff_mem (p : 𝓞 K)).mpr v.property
    by_cases hp0 : v.val.valuation K (p : K) = 0
    · simp [hp0]
    · rw [← WithZero.exp_log hp0] at hp_lt ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hp_lt
      exact WithZero.exp_le_exp.mpr (by omega)
  have hcop_val : ∀ d : ℕ, ¬ p ∣ d → v.val.valuation K (d : K) = 1 := by
    intro d hnd
    have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnd
    have hd_not_mem : (d : 𝓞 K) ∉ v.val.asIdeal := by
      intro hd_mem
      have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p d + (d : ℤ) * Nat.gcdB p d := by
        have h := Nat.gcd_eq_gcd_ab p d
        rw [hcop.gcd_eq_one, Nat.cast_one] at h
        exact h
      have hone_ok : (1 : 𝓞 K) =
          (p : 𝓞 K) * (Nat.gcdA p d : 𝓞 K) + (d : 𝓞 K) * (Nat.gcdB p d : 𝓞 K) := by
        exact_mod_cast hbez
      have hone_mem : (1 : 𝓞 K) ∈ v.val.asIdeal := by
        rw [hone_ok]
        exact v.val.asIdeal.add_mem
          (v.val.asIdeal.mul_mem_right _ v.property)
          (v.val.asIdeal.mul_mem_right _ hd_mem)
      exact v.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone_mem)
    have hcast_d : (d : K) = algebraMap (𝓞 K) K (d : 𝓞 K) := by simp
    rw [hcast_d, HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_eq_one_iff (v := v.val) (x := (d : 𝓞 K))).mpr hd_not_mem
  have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  let r : ℚ := q / (p : ℚ) ^ N
  have hq_eq : q = r * (p : ℚ) ^ N := (div_mul_cancel₀ q (pow_ne_zero N hpq0)).symm
  have hp_rpow : (Rat.padicValuation p (p : ℚ)) ^ N = WithZero.exp (-(N : ℤ)) := by
    rw [Rat.padicValuation_self, ← WithZero.exp_nsmul]
    exact congrArg WithZero.exp (by simp)
  have hr_le : Rat.padicValuation p r ≤ 1 := by
    have hmul : Rat.padicValuation p r * WithZero.exp (-(N : ℤ)) ≤ WithZero.exp (-(N : ℤ)) := by
      calc Rat.padicValuation p r * WithZero.exp (-(N : ℤ))
          = Rat.padicValuation p r * (Rat.padicValuation p (p : ℚ)) ^ N := by rw [hp_rpow]
        _ = Rat.padicValuation p (r * (p : ℚ) ^ N) := by rw [map_mul, map_pow]
        _ = Rat.padicValuation p q := by rw [← hq_eq]
        _ ≤ WithZero.exp (-(N : ℤ)) := hq
    have hmul' := mul_le_mul' hmul (le_refl (WithZero.exp (N : ℤ)))
    simpa [mul_assoc, ← WithZero.exp_add] using hmul'
  have hr_den : ¬ p ∣ r.den := Rat.padicValuation_le_one_iff.mp hr_le
  have hrat_eq : q * (r.den : ℚ) = (r.num : ℚ) * (p : ℚ) ^ N := by
    have hr_num : r * (r.den : ℚ) = (r.num : ℚ) := by
      calc r * (r.den : ℚ)
          = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by rw [r.num_div_den]
        _ = (r.num : ℚ) := div_mul_cancel₀ (r.num : ℚ) (Nat.cast_ne_zero.mpr r.den_nz)
    calc q * (r.den : ℚ)
        = (r * (p : ℚ) ^ N) * (r.den : ℚ) := by rw [hq_eq]
      _ = (r * (r.den : ℚ)) * (p : ℚ) ^ N := by ring
      _ = (r.num : ℚ) * (p : ℚ) ^ N := by rw [hr_num]
  have hK_eq : (q : K) * (r.den : K) = (r.num : K) * (p : K) ^ N := by
    exact_mod_cast hrat_eq
  have hnum_le : v.val.valuation K (r.num : K) ≤ 1 := by
    have hcast_num : (r.num : K) = algebraMap (𝓞 K) K (r.num : 𝓞 K) := by simp
    rw [hcast_num]
    exact v.val.valuation_le_one (r.num : 𝓞 K)
  calc v.val.valuation K (q : K)
      = v.val.valuation K (q : K) * 1 := (mul_one _).symm
    _ = v.val.valuation K (q : K) * v.val.valuation K (r.den : K) := by
          rw [hcop_val r.den hr_den]
    _ = v.val.valuation K ((q : K) * (r.den : K)) := (map_mul _ _ _).symm
    _ = v.val.valuation K ((r.num : K) * (p : K) ^ N) := by rw [hK_eq]
    _ = v.val.valuation K (r.num : K) * (v.val.valuation K (p : K)) ^ N := by
          rw [map_mul, map_pow]
    _ ≤ 1 * (WithZero.exp (-1 : ℤ)) ^ N :=
          mul_le_mul' hnum_le (pow_le_pow_left' hp_val N)
    _ = WithZero.exp (-(N : ℤ)) := by
          rw [one_mul, ← WithZero.exp_nsmul]
          exact congrArg WithZero.exp (by simp)

private lemma exists_continuous_padic_scalar (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p) :
    ∃ s : ℚ_[p] →+* v.val.adicCompletion K, Continuous s := by
  let α := WithVal (Rat.padicValuation p)
  let f : α →+* v.val.adicCompletion K :=
    ((algebraMap K (v.val.adicCompletion K)).comp (Rat.castHom K)).comp
      (WithVal.equiv (Rat.padicValuation p)).toRingHom
  have hf_val : ∀ x : α,
      Valued.v (f x) = v.val.valuation K ((WithVal.equiv (Rat.padicValuation p) x : ℚ) : K) := by
    intro x
    have hcoe : f x = (((WithVal.equiv (Rat.padicValuation p) x : ℚ) : K) :
        v.val.adicCompletion K) := by
      apply HeightOneSpectrum.adicCompletion.ext
      rfl
    rw [hcoe]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v.val _
  have hf_uc : UniformContinuous f := by
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero,
      (Valued.hasBasis_nhds_zero α _).tendsto_iff
        (Valued.hasBasis_nhds_zero (v.val.adicCompletion K) _)]
    intro γ _
    let emb := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
    have hemb0 : emb ≠ 0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ
    let N : ℕ := (WithZero.log emb).natAbs + 1
    have hN_lt : WithZero.exp (-(N : ℤ)) < emb := by
      rw [← WithZero.exp_log hemb0, WithZero.exp_lt_exp]
      dsimp [N]
      omega
    have hn_val : Valued.v (R := α) ((p : α) ^ N) = WithZero.exp (-(N : ℤ)) := by
      simp only [α, ← WithVal.val_apply_equiv, map_pow, map_natCast, Rat.padicValuation_self,
        ← WithZero.exp_nsmul]
      exact congrArg WithZero.exp (by simp)
    refine ⟨Units.mk0 (Valued.v.restrict ((p : α) ^ N))
      (by simp [α, Valuation.restrict_def, Nat.Prime.ne_zero Fact.out]), trivial, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff, hn_val] at hx
    have hx_q : Rat.padicValuation p (WithVal.equiv (Rat.padicValuation p) x) ≤
        WithZero.exp (-(N : ℤ)) := le_of_lt hx
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt
      (by rw [hf_val x]; exact valuation_ratCast_le_of_padicValuation_le v N _ hx_q)
      hN_lt
  refine ⟨IsDenseInducing.extendRingHom (Padic.isUniformInducing_cast_withVal (p := p))
    (Padic.isDenseInducing_cast_withVal (p := p)).dense hf_uc, ?_⟩
  exact (uniformContinuous_uniformly_extend (Padic.isUniformInducing_cast_withVal (p := p))
    (Padic.isDenseInducing_cast_withVal (p := p)).dense hf_uc).continuous

private lemma continuous_padic_scalar_unique {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : PlaceAbove K p)
    (s₁ s₂ : ℚ_[p] →+* v.val.adicCompletion K)
    (hs₁ : Continuous s₁) (hs₂ : Continuous s₂) :
    s₁ = s₂ :=
  RingHom.ext fun x =>
    congr_fun
      (DenseRange.equalizer (Padic.denseRange_ratCast (p := p)) hs₁ hs₂
        (funext fun q => by simp))
      x

private lemma no_independent_units_of_finite {K : Type} [Field K] [NumberField K]
    (hfin : Finite (𝓞 K)ˣ) {m : ℕ} (u : Fin m → (𝓞 K)ˣ)
    (hu : ∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) :
    m = 0 := by
  by_contra hm0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have hfin_ord : IsOfFinOrder (u i₀) := @isOfFinOrder_of_finite _ _ hfin (u i₀)
  let d : ℕ := orderOf (u i₀)
  have hd_pos : 0 < d := hfin_ord.orderOf_pos
  let a : Fin m → ℤ := fun j => if j = i₀ then (d : ℤ) else 0
  have hprod : (∏ j : Fin m, u j ^ a j) = 1 := by
    rw [Finset.prod_eq_single i₀]
    · simp [a, d, zpow_natCast, pow_orderOf_eq_one]
    · intro j _ hj
      simp [a, hj]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  have ha0 : a i₀ = 0 := hu a hprod i₀
  have hd0 : (d : ℤ) = 0 := by simpa [a] using ha0
  omega

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Infinite (𝓞 K)ˣ →
    (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime]
      (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K),
      (∀ v, Continuous (scalar v)) →
      (∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
        Continuous s' → s' = scalar v) →
      ∀ (m : ℕ), 1 ≤ m → ∀ u : Fin m → (𝓞 K)ˣ,
        (∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) →
        ∀ b : Fin m → ℚ_[p],
          (∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0) →
          ∀ i, b i = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Infinite (𝓞 K)ˣ →
    ¬ (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime]
      (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K),
      (∀ v, Continuous (scalar v)) →
      (∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
        Continuous s' → s' = scalar v) →
      ∀ (m : ℕ), 1 ≤ m → ∀ u : Fin m → (𝓞 K)ˣ,
        (∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) →
        ∀ b : Fin m → ℚ_[p],
          (∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0) →
          ∀ i, b i = 0

theorem main : H1 → H2 → type_of% @OMA.S_wp_leopoldt_s_conjecture.main := by
  intro h1 h2 K _ _ p _
  let scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K :=
    fun v => (exists_continuous_padic_scalar K p v).choose
  have hcont : ∀ v, Continuous (scalar v) :=
    fun v => (exists_continuous_padic_scalar K p v).choose_spec
  have huniq : ∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
      Continuous s' → s' = scalar v :=
    fun v s' hs' => continuous_padic_scalar_unique v s' (scalar v) hs' (hcont v)
  refine ⟨scalar, hcont, fun m u hu b hb => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact fun i => Fin.elim0 i
  by_cases hfin : Finite (𝓞 K)ˣ
  · exact absurd (no_independent_units_of_finite hfin u hu) hm0
  · have hinf : Infinite (𝓞 K)ˣ := not_finite_iff_infinite.mp hfin
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    by_cases hab : IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ
    · exact h1 K hinf hab p scalar hcont huniq m hm1 u hu b hb
    · exact h2 K hinf hab p scalar hcont huniq m hm1 u hu b hb

end OMA.R_wp_leopoldt_s_conjecture_R1
