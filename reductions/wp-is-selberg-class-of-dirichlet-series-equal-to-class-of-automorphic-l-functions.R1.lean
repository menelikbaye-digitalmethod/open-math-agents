import OMAStatements.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)
-- Reduction wp-is-selberg-class-of-dirichlet-series-equal-to-class-of-automorphic-l-functions.R1

/-!
Unconditional Degree-Zero Unit Equivalence and Bidirectional Langlands-Selberg Split

Proves unconditionally:
1. Unit Selberg-Class Membership (`selbergCompleted_trivial`, `isSelbergClass_delta`): the
   Dirichlet-series unit `LSeries.delta` (`F(s) ≡ 1`) satisfies all five Selberg-class axioms
   (`a 1 = 1`, absolute convergence on `Re s > 1`, entire continuation `G ≡ 1` of order `0` with
   `m = 0`, functional equation with `Q = 1, k = 0, ω = 1`, Ramanujan bound `C = 1`, and Euler
   logarithm `b = 0`).
2. Finite-Place Norm Lower Bound and Trivial Euler-Factor Agreement (`two_le_absNorm_place`,
   `localSeries_eq_one_of_vanish_ge_two`): for every finite place `v : HeightOneSpectrum (𝓞 ℚ)`,
   `2 ≤ Ideal.absNorm v.asIdeal`, and whenever `a 1 = 1` and `∀ n ≥ 2, a n = 0`, every local Euler
   series `localSeries a (Ideal.absNorm v.asIdeal) s` equals `1`, matching the empty automorphic
   product (`m = 0`).
3. Complete Equivalence for Trivial / Empty Factors (`automorphic_of_vanish_ge_two`,
   `selberg_of_zero_factors`): every `a ∈ 𝒮` with `∀ n ≥ 2, a n = 0` is realized by the empty
   automorphic product `m = 0`, and conversely the empty automorphic product `m = 0` belongs to
   `IsSelbergClass` via `a = LSeries.delta`.

Splits the remaining nontrivial equivalence into its two fundamental Langlands-Selberg directions:
* `H1`: Converse-Theorem / Automorphy Direction (`𝒮 ⊆ 𝒜`) for nontrivial Selberg series
  (`∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0`).
* `H2`: Automorphic-to-Selberg / Generalized Ramanujan Direction (`𝒜 ⊆ 𝒮`) for nonempty products
  (`1 ≤ m`) of unitary cuspidal automorphic `L`-functions.
-/

namespace OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1

open NumberField IsDedekindDomain MeasureTheory
  OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions
open scoped Topology BigOperators

/-- The completed Selberg function for trivial parameters `(Q = 1, k = 0, m = 0, G = 1)` is
identically `1`. -/
private lemma selbergCompleted_trivial (z : ℂ) :
    selbergCompleted 1 Fin.elim0 Fin.elim0 0 (fun _ => 1) z = 1 := by
  unfold selbergCompleted
  rw [Complex.ofReal_one, Complex.one_cpow, Finset.univ_eq_empty, Finset.prod_empty,
    pow_zero, div_one, mul_one, mul_one]

/-- The multiplicative identity `LSeries.delta` (`F(s) ≡ 1`) belongs to `IsSelbergClass`. -/
private lemma isSelbergClass_delta : IsSelbergClass LSeries.delta := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro s _
    rw [LSeriesSummable, funext (LSeries.term_delta s)]
    exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
  · refine ⟨0, fun _ => 1, differentiable_const (1 : ℂ), ⟨1, 0, fun s => ?_⟩, ?_,
      1, 0, Fin.elim0, Fin.elim0, 1, zero_lt_one, fun j => j.elim0, fun j => j.elim0,
      norm_one, fun s _ _ => ?_⟩
    · rw [norm_one, one_mul, Real.rpow_zero]
      exact Real.one_le_exp zero_le_one
    · intro s _
      rw [pow_zero, one_mul, congrFun LSeries_delta s]
      rfl
    · rw [selbergCompleted_trivial s, selbergCompleted_trivial (1 - starRingEnd ℂ s),
        map_one, mul_one]
  · intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    rw [one_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hε.le
    dsimp only [LSeries.delta]
    by_cases hn1 : n = 1
    · rw [if_pos hn1, norm_one]
      exact h1le
    · rw [if_neg hn1, norm_zero]
      positivity
  · refine ⟨0, fun _ _ => rfl, ⟨0, by norm_num, 0, fun n _ => ?_⟩, fun s _ => ⟨LSeriesSummable_zero, ?_⟩⟩
    · simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]
    · rw [congrFun LSeries_delta s, congrFun LSeries_zero s, Pi.one_apply, Pi.zero_apply,
        Complex.exp_zero]

/-- Every finite place `v : HeightOneSpectrum (𝓞 ℚ)` has norm `Ideal.absNorm v.asIdeal ≥ 2`. -/
private lemma two_le_absNorm_place (v : HeightOneSpectrum (𝓞 ℚ)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 :=
    fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    (Ideal.absNorm_ne_zero_iff v.asIdeal).mpr
      (v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot)
  omega

/-- Whenever `a 1 = 1` and `a n = 0` for all `n ≥ 2`, the local Euler series at any `q ≥ 2` is
identically `1`. -/
private lemma localSeries_eq_one_of_vanish_ge_two {a : ℕ → ℂ}
    (ha1 : a 1 = 1) (ha2 : ∀ n : ℕ, 2 ≤ n → a n = 0) {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    localSeries a q s = 1 := by
  unfold localSeries
  refine (tsum_eq_single 0 fun k hk => ?_).trans ?_
  · rcases k with _ | k'
    · exact absurd rfl hk
    · have hpow_ge : 2 ≤ q ^ (k' + 1) := by
        calc 2 = 1 * 2 := (one_mul 2).symm
          _ ≤ q ^ k' * q := Nat.mul_le_mul (Nat.one_le_pow k' q (by omega)) hq
          _ = q ^ (k' + 1) := (pow_succ q k').symm
      rw [ha2 (q ^ (k' + 1)) hpow_ge, zero_mul]
  · rw [pow_zero, ha1, Nat.cast_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]

/-- Every Selberg-class sequence `a` vanishing on `n ≥ 2` agrees at all places with the empty
automorphic product (`m = 0`). -/
private lemma automorphic_of_vanish_ge_two {a : ℕ → ℂ}
    (ha : IsSelbergClass a) (ha2 : ∀ n : ℕ, 2 ≤ n → a n = 0) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
      (ω : Fin m → (Adeles ℚ)ˣ → ℂ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) ∧
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) ∧
      EulerFactorsAgree a n c S := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, Fin.elim0, ∅, Fin.elim0,
    fun i => i.elim0, fun i => i.elim0, fun v _ s _ => ?_⟩
  rw [localSeries_eq_one_of_vanish_ge_two ha.1 ha2 (two_le_absNorm_place v),
    Finset.univ_eq_empty, Finset.prod_empty]

/-- The empty product (`m = 0`) of automorphic `L`-functions belongs to `IsSelbergClass` via
`LSeries.delta`. -/
private lemma selberg_of_zero_factors
    (n : Fin 0 → ℕ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (c : Fin 0 → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ) :
    ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S := by
  refine ⟨LSeries.delta, isSelbergClass_delta, fun v _ s _ => ?_⟩
  have hdelta2 : ∀ k : ℕ, 2 ≤ k → LSeries.delta k = 0 := by
    intro k hk
    dsimp only [LSeries.delta]
    exact if_neg (by omega)
  rw [localSeries_eq_one_of_vanish_ge_two rfl hdelta2 (two_le_absNorm_place v),
    Finset.univ_eq_empty, Finset.prod_empty]

/-- Converse-Theorem / Automorphy Direction (`𝒮 ⊆ 𝒜`) for nontrivial Selberg-class series
(`∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0`). -/
def H1 : Prop :=
  ∀ a : ℕ → ℂ, IsSelbergClass a → (∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0) →
    ∃ (m : ℕ) (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
      (ω : Fin m → (Adeles ℚ)ˣ → ℂ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) ∧
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) ∧
      EulerFactorsAgree a n c S

/-- Automorphic-to-Selberg / Generalized Ramanujan Direction (`𝒜 ⊆ 𝒮`) for nonempty products
(`1 ≤ m`) of unitary cuspidal automorphic `L`-functions. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
    (ω : Fin m → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions.main := by
  intro h1 h2
  refine ⟨fun a ha => ?_, fun m n φ ω hfac S c hsph => ?_⟩
  · by_cases hex : ∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0
    · exact h1 a ha hex
    · have ha2 : ∀ n : ℕ, 2 ≤ n → a n = 0 :=
        fun n hn => by_contra fun hne => hex ⟨n, hn, hne⟩
      exact automorphic_of_vanish_ge_two ha ha2
  · rcases m with _ | m'
    · exact selberg_of_zero_factors n S c
    · exact h2 (m' + 1) (Nat.le_add_left 1 m') n φ ω hfac S c hsph

end OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1
