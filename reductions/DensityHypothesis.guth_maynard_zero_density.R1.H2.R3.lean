import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1

/-!
# Band form of Huxley's zero-density estimate on the upper range

Huxley (1972) bounds the zeros of zeta in `4/5 ≤ Re s ≤ 1`: for every `ε > 0` there is `C` with
`N(σ, T) ≤ C T ^ (3(1-σ)/(3σ-1) + ε)`. The analytic content is the estimate for one dyadic band of
heights, `T < Im s ≤ 2T`, uniformly in the abscissa; everything else is the elementary summation of
the bands plus the count at height two. This reduction isolates the band estimate as `H1` and keeps
the induction base as `H2`, so that `main` is elementary.

The contraction, rectangle inclusion and rectangle splitting arguments are the ones of the merged
reduction `DensityHypothesis.guth_maynard_zero_density.R1` and of
`DensityHypothesis.guth_maynard_zero_density.R2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3

open DensityHypothesis

private theorem finite_zero_support {S : Set ℂ} {σ T : ℝ}
    (hS : S ⊆ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  (zetaZeroSet_finite σ T).subset fun z hz => by
    have hh := hS hz.1
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hzero⟩

private theorem count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U := by
  let A := {z : ℂ | τ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}
  have hAB : A ⊆ B := fun z hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩
  have hB := finite_zero_support (σ := σ) (T := U) (S := B) Set.Subset.rfl
  have hA := finite_zero_support hAB
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hA, finsum_mem_eq_sum _ hB]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hAB hz.1, hz.2⟩

private theorem count_split (σ T U : ℝ) (hT : 0 ≤ T) (hTU : T ≤ U) :
    zetaZeroCount σ U = zetaZeroCount σ T +
      Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ U} := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ U}
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}
  have hAC : A ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hTU⟩
  have hBC : B ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hT.trans_lt hz.2.2.1, hz.2.2.2⟩
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzT : z.im ≤ T
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hzT⟩
      · exact Or.inr ⟨hz.1, hz.2.1, lt_of_not_ge hzT, hz.2.2.2⟩
    · rintro (hz | hz)
      · exact hAC hz
      · exact hBC hz
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ha.2.2.2) hb.2.2.1
  change Complex.zeroCountOn riemannZeta C = Complex.zeroCountOn riemannZeta A +
    Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [hC, finsum_mem_union' hAB (finite_zero_support hAC) (finite_zero_support hBC)]

private theorem power_two_bounds {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ (k + 1) ∧ T ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * T := by
  let P (k : ℕ) := T ≤ (2 : ℝ) ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  refine ⟨k, ?_, hk, ?_⟩
  · simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ k + 1 by omega))
  · by_cases hk0 : k = 0
    · rw [hk0]
      norm_num
      linarith
    · have hSmall := Nat.find_min hP (show k - 1 < Nat.find hP from Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide))
      change ¬T ≤ (2 : ℝ) ^ ((k - 1) + 1) at hSmall
      rw [show k - 1 + 1 = k by omega] at hSmall
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hSmall).le (by norm_num)

/-- Huxley's estimate for one dyadic band of heights, with a constant uniform in the abscissa. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ,
    4 / 5 ≤ σ → σ ≤ 1 → 2 ≤ T →
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
      C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε)

/-- The zeros below height two are counted by the left end of the abscissa range. -/
def H2 : Prop :=
  ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → zetaZeroCount σ 2 ≤ zetaZeroCount (4 / 5) 2

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H2 := by
  intro hBand hBase ε hε
  obtain ⟨C, hC, hband⟩ := hBand ε hε
  let base := (zetaZeroCount (4 / 5) 2 : ℝ)
  let K := base + C / ((2 : ℝ) ^ ε - 1)
  have hε2 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hε2' : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hε2
  have hbase : 0 ≤ base := by positivity
  have hK : 0 < K := add_pos_of_nonneg_of_pos hbase (div_pos hC hε2')
  refine ⟨K * (2 : ℝ) ^ (3 / 7 + ε), by positivity, ?_⟩
  intro σ T hσ0 hσ1 hT
  let a := 3 * (1 - σ) / (3 * σ - 1) + ε
  have hσpos : 0 < 3 * σ - 1 := by linarith
  have he_nonneg : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) :=
    div_nonneg (by linarith) hσpos.le
  have hεa : ε ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := hε.trans_le hεa
  have hae : a ≤ 3 / 7 + ε := by
    have h1 : 3 * (1 - σ) / (3 * σ - 1) ≤ 3 / 7 := by
      rw [div_le_div_iff₀ hσpos (by norm_num : (0 : ℝ) < 7)]
      nlinarith
    dsimp [a]
    linarith
  have hGa : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) hεa
  have hRec : K + C ≤ K * (2 : ℝ) ^ a := by
    have hKbase : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
    have hQuot : C / ((2 : ℝ) ^ ε - 1) ≤ K := le_add_of_nonneg_left hbase
    have hQ := (div_le_iff₀ hε2').mp hQuot
    have hdiff := mul_le_mul_of_nonneg_left hGa hK.le
    linarith
  have hDyadic (k : ℕ) :
      (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a := by
    induction k with
    | zero =>
      norm_num only [zero_add, pow_one]
      have hb : (zetaZeroCount σ 2 : ℝ) ≤ base := by
        have h := hBase σ hσ0 hσ1
        have hc : (zetaZeroCount σ 2 : ℝ) ≤ (zetaZeroCount (4 / 5) 2 : ℝ) := by
          exact_mod_cast h
        simpa [base] using hc
      refine hb.trans ?_
      have hKbase : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
      exact hKbase.trans (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by norm_num) ha.le))
    | succ k ih =>
      let s := (2 : ℝ) ^ (k + 1)
      have hs : 2 ≤ s := by
        change 2 ≤ (2 : ℝ) ^ (k + 1)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show 1 ≤ k + 1 by omega)
      have he : (2 : ℝ) ^ (k.succ + 1) = 2 * s := by
        change (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1)
        rw [pow_succ, mul_comm]
      rw [he, count_split σ s (2 * s) (by linarith) (by linarith), Nat.cast_add]
      calc
        _ ≤ K * s ^ a + C * s ^ a := add_le_add ih (hband σ s hσ0 hσ1 hs)
        _ = (K + C) * s ^ a := (add_mul _ _ _).symm
        _ ≤ (K * (2 : ℝ) ^ a) * s ^ a := mul_le_mul_of_nonneg_right hRec (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  obtain ⟨k, _, hk, hk'⟩ := power_two_bounds hT
  have hTP : 0 ≤ T := by linarith
  have hcount : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) :=
    by exact_mod_cast count_mono (le_refl σ) hk
  change (zetaZeroCount σ T : ℝ) ≤ K * (2 : ℝ) ^ (3 / 7 + ε) * T ^ a
  calc
    _ ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a := hcount.trans (hDyadic k)
    _ ≤ K * (2 * T) ^ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' ha.le) hK.le
    _ = K * (2 : ℝ) ^ a * T ^ a := by rw [Real.mul_rpow (by norm_num) hTP, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hae) hK.le)
      (by positivity)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
