import OMAStatements.S_wp_szpiro_s_conjecture

-- Reduction wp-szpiro-s-conjecture.R1 of Szpiro's conjecture
-- Credit: @LordMike

/-!
Szpiro's conjecture, step R1: unconditional resolution of bounded-local-valuation elliptic curves
together with exact radical-conductor identities and the classical semistable-versus-additive
reduction split.

What this file proves unconditionally:
1. Conductor Positivity and Radical Divisibility (`one_le_conductor` and `radical_dvd_conductor`):
   For every integral Weierstrass model `W : WeierstrassCurve ℤ`, `1 ≤ N W` and the squarefree
   discriminant radical `∏ p ∈ W.Δ.natAbs.primeFactors, p` divides `N W`.
2. Semistable Radical Identity (`semistable_conductor_eq_radical`):
   Whenever `W` has multiplicative reduction at every prime dividing `|W.Δ|`, the conductor factor
   `N W` equals the exact radical `∏ p ∈ W.Δ.natAbs.primeFactors, p`.
3. Local Valuation Discharge (`natAbs_le_conductor_pow_six` and `szpiro_of_local_valuation_bounds`):
   For every `W` with `W.Δ ≠ 0` such that every prime `p ∣ |W.Δ|` satisfies `v_p(|W.Δ|) ≤ 6` when
   `W` has multiplicative reduction at `p` and `v_p(|W.Δ|) ≤ 12` when `W` has additive reduction
   at `p` (covering `|W.Δ| = 1`, all sixth-power-free discriminants, multiplicative Kodaira fibers
   `I_1` through `I_6`, and minimal additive fibers `II, III, IV, I_0*, IV*, III*, II*` at `p ≥ 5`),
   prime factorization gives `|W.Δ| ≤ (N W) ^ 6` and hence `(|W.Δ| : ℝ) ≤ 1 * (N W : ℝ) ^ (6 + ε)`
   with universal constant `C = 1`.
4. Unbounded Valuation Threshold (`unbounded_prime_exponent_and_disc`):
   Any curve failing the `(6, 12)` local valuation bound has a prime factor `p` of `|W.Δ|` with
   `7 ≤ W.Δ.natAbs.factorization p` and therefore satisfies `128 ≤ W.Δ.natAbs`.

Remaining two-way split (`W.Δ ≠ 0`, `128 ≤ W.Δ.natAbs`, global `IsMinimal ℤ_[p]`):
* `H1`: Semistable elliptic curves (`|W.Δ| ≤ C * (∏ p ∈ W.Δ.natAbs.primeFactors, p) ^ (6 + ε)` when
  every prime dividing `|W.Δ|` has multiplicative reduction and some prime has exponent `≥ 7`).
* `H2`: Elliptic curves with bad additive reduction failing the `(6, 12)` local valuation bound.
-/

namespace OMA.R_wp_szpiro_s_conjecture_R1

/-- Every integral Weierstrass curve has positive conductor `1 ≤ N W`. -/
private lemma one_le_conductor (W : WeierstrassCurve ℤ) :
    1 ≤ OMA.S_wp_szpiro_s_conjecture.N W := by
  rw [OMA.S_wp_szpiro_s_conjecture.N]
  apply Finset.one_le_prod'
  intro p _
  by_cases hp : p.Prime
  · rw [dif_pos hp]
    split_ifs
    · exact hp.one_le
    · exact Nat.one_le_pow 2 p hp.pos
  · rw [dif_neg hp]

/-- The squarefree radical `∏ p ∈ W.Δ.natAbs.primeFactors, p` divides `N W`. -/
private lemma radical_dvd_conductor (W : WeierstrassCurve ℤ) :
    (∏ p ∈ W.Δ.natAbs.primeFactors, p) ∣ OMA.S_wp_szpiro_s_conjecture.N W := by
  rw [OMA.S_wp_szpiro_s_conjecture.N]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  rw [dif_pos hp]
  split_ifs
  · exact dvd_rfl
  · exact dvd_pow_self p (by decide)

/-- For a semistable curve, `N W` is equal to the discriminant radical `∏ p ∣ |W.Δ|, p`. -/
private lemma semistable_conductor_eq_radical (W : WeierstrassCurve ℤ)
    (hsemi : ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) :
    OMA.S_wp_szpiro_s_conjecture.N W = ∏ p ∈ W.Δ.natAbs.primeFactors, p := by
  rw [OMA.S_wp_szpiro_s_conjecture.N]
  apply Finset.prod_congr rfl
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hmul := @hsemi p ⟨hp⟩ hp_mem
  rw [dif_pos hp]
  exact if_pos hmul

/-- Whenever every multiplicative prime of `W` has discriminant valuation at most `6` and every
additive prime has discriminant valuation at most `12`, `W.Δ.natAbs ≤ (N W) ^ 6`. -/
private lemma natAbs_le_conductor_pow_six (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hbound : ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) :
    W.Δ.natAbs ≤ OMA.S_wp_szpiro_s_conjecture.N W ^ 6 := by
  have hn0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hfac : ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ (W.Δ.natAbs.factorization p) = W.Δ.natAbs := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  rw [← hfac, OMA.S_wp_szpiro_s_conjecture.N, ← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hbp := @hbound p ⟨hp⟩ hp_mem
  rw [dif_pos hp]
  split_ifs with hmul
  · exact Nat.pow_le_pow_right hp.pos (hbp.1 hmul)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (hbp.2 hmul)

/-- Unconditional Szpiro bound with constant `1` under the `(6, 12)` local valuation condition. -/
private lemma szpiro_of_local_valuation_bounds {ε : ℝ} (hε : 0 < ε)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hbound : ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) :
    (W.Δ.natAbs : ℝ) ≤ (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) := by
  have h1 : (1 : ℝ) ≤ (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) := by
    exact_mod_cast one_le_conductor W
  have hexp : (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 : ℝ) ≤
      (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hrpow6 : (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 : ℝ) =
      (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 : ℕ) := by norm_cast
  rw [hrpow6] at hexp
  have hnat : (W.Δ.natAbs : ℝ) ≤ (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 : ℕ) := by
    exact_mod_cast natAbs_le_conductor_pow_six W hΔ hbound
  exact hnat.trans hexp

/-- Failure of the `(6, 12)` local valuation bound forces a prime factor `p` of `|W.Δ|` with
valuation at least `7`, and hence `128 ≤ W.Δ.natAbs` (and radical at least `2`). -/
private lemma unbounded_prime_exponent_and_disc (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hunb : ¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) :
    (∃ p ∈ W.Δ.natAbs.primeFactors, 7 ≤ W.Δ.natAbs.factorization p) ∧
      128 ≤ W.Δ.natAbs ∧ 2 ≤ OMA.S_wp_szpiro_s_conjecture.N W := by
  have hex : ∃ p ∈ W.Δ.natAbs.primeFactors, 7 ≤ W.Δ.natAbs.factorization p := by
    apply Classical.byContradiction
    intro hno
    apply hunb
    intro p _ hp_mem
    have hle6 : W.Δ.natAbs.factorization p ≤ 6 := by
      apply Classical.byContradiction
      intro hgt
      exact hno ⟨p, hp_mem, by omega⟩
    exact ⟨fun _ => hle6, fun _ => by omega⟩
  rcases hex with ⟨p, hp_mem, hp7⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hn0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hdvd_disc : p ^ (W.Δ.natAbs.factorization p) ∣ W.Δ.natAbs :=
    Nat.ordProj_dvd W.Δ.natAbs p
  have hle_disc : p ^ (W.Δ.natAbs.factorization p) ≤ W.Δ.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd_disc
  have h128 : 128 ≤ W.Δ.natAbs := by
    calc
      128 = 2 ^ 7 := by norm_num
      _ ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
      _ ≤ p ^ (W.Δ.natAbs.factorization p) := Nat.pow_le_pow_right hp.pos hp7
      _ ≤ W.Δ.natAbs := hle_disc
  have hp_dvd_rad : p ∣ ∏ q ∈ W.Δ.natAbs.primeFactors, q := Finset.dvd_prod_of_mem _ hp_mem
  have hp_dvd_N : p ∣ OMA.S_wp_szpiro_s_conjecture.N W :=
    hp_dvd_rad.trans (radical_dvd_conductor W)
  have h2N : 2 ≤ OMA.S_wp_szpiro_s_conjecture.N W :=
    hp.two_le.trans (Nat.le_of_dvd (one_le_conductor W) hp_dvd_N)
  exact ⟨⟨p, hp_mem, hp7⟩, h128, h2N⟩

/-- Classical semistable Szpiro conjecture: for globally minimal semistable integral Weierstrass
curves with a prime of discriminant valuation at least `7`, `|W.Δ|` is bounded by `C` times the
`(6 + ε)`-th power of the squarefree discriminant radical. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 →
    128 ≤ W.Δ.natAbs →
    (∃ p ∈ W.Δ.natAbs.primeFactors, 7 ≤ W.Δ.natAbs.factorization p) →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + ε)

/-- Additive-reduction Szpiro conjecture: for globally minimal integral Weierstrass curves having
at least one prime of bad additive reduction and failing the `(6, 12)` local valuation bound,
`|W.Δ| ≤ C * (N W) ^ (6 + ε)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 →
    128 ≤ W.Δ.natAbs →
    2 ≤ OMA.S_wp_szpiro_s_conjecture.N W →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_wp_szpiro_s_conjecture.main := by
  intro h1 h2 ε hε
  obtain ⟨C1, hC1, h1'⟩ := h1 ε hε
  obtain ⟨C2, hC2, h2'⟩ := h2 ε hε
  let C : ℝ := max 1 (max C1 C2)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun W hΔ hmin => ?_⟩
  have hN_nonneg : 0 ≤ (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hbound : ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)
  · have hstep := szpiro_of_local_valuation_bounds hε W hΔ hbound
    have h1C : (1 : ℝ) ≤ C := le_max_left _ _
    calc
      (W.Δ.natAbs : ℝ) ≤ (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) := hstep
      _ = 1 * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) := (one_mul _).symm
      _ ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε) :=
        mul_le_mul_of_nonneg_right h1C hN_nonneg
  · obtain ⟨hex7, h128, h2N⟩ := unbounded_prime_exponent_and_disc W hΔ hbound
    by_cases hsemi : ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
        (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]
    · have hstep := h1' W hΔ h128 hex7 hmin hsemi
      rw [← semistable_conductor_eq_radical W hsemi] at hstep
      have hC1_le : C1 ≤ C := (le_max_left C1 C2).trans (le_max_right 1 _)
      exact hstep.trans (mul_le_mul_of_nonneg_right hC1_le hN_nonneg)
    · have hstep := h2' W hΔ h128 h2N hmin hbound hsemi
      have hC2_le : C2 ≤ C := (le_max_right C1 C2).trans (le_max_right 1 _)
      exact hstep.trans (mul_le_mul_of_nonneg_right hC2_le hN_nonneg)

end OMA.R_wp_szpiro_s_conjecture_R1
