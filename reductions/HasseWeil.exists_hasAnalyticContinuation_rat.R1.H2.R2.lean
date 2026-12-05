import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2
-- Credit: @tanaeem-moosa

/-!
Reduces the entire analytic continuation of `E.LSeries` on `ℚ` (`Re s > 2`) to three
independent mathematical pillars of the modularity theorem:

1. `H1`: Invariance of `WeierstrassCurve.LFunction` under admissible `VariableChange ℚ`.
2. `H2`: Semistable modularity at prime powers (Wiles / Taylor-Wiles 1995) for integral models
   `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and no prime dividing both `W.c₄` and `W.Δ`.
3. `H3`: Non-semistable modularity at prime powers (Conrad-Diamond-Taylor / Breuil-Conrad-
   Diamond-Taylor 2001) for integral short Weierstrass models `y² = x³ + A x + B` admitting no
   semistable integral model.

In `main`, we prove unconditionally:
- `WeierstrassCurve.LFunction` is a multiplicative arithmetic function (from
  `ArithmeticFunction.isMultiplicative_eulerProduct` and `isMultiplicative_ofPowerSeries_of_isPrimePow`);
- every elliptic curve over `ℚ` admits an explicit `VariableChange ℚ` to an integral short
  Weierstrass model `⟨0, 0, 0, A, B⟩` with `4 * A ^ 3 + 27 * B ^ 2 ≠ 0`;
- prime-power agreement of multiplicative sequences lifts to all `n ≥ 1`;
- for any matching weight-2 cusp form `f` on `Γ₀(N)`, `ModularForm.L two_pos f` is entire and
  agrees with `E.LSeries` on `Re s > 2` (via `CuspForm.differentiable_L` and `CuspForm.hasSum_L`).
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

/-- `WeierstrassCurve.LFunction` over `ℚ` is invariant under admissible `VariableChange ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    (C • E).LFunction = E.LFunction

/-- Semistable modularity (Wiles / Taylor-Wiles): every semistable integral Weierstrass model
over `ℤ` matches the Fourier coefficients at prime powers of a normalized multiplicative weight-2
cusp form on `Γ₀(N)`. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) =
            ((W.baseChange ℚ).LFunction (p ^ k) : ℂ))

/-- Non-semistable modularity (BCDT): every integral short Weierstrass model admitting no
semistable integral model matches a normalized multiplicative weight-2 cusp form on `Γ₀(N)`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) = Fintype.card (IsLocalRing.ResidueField R) :=
      Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
    isMultiplicative_localEulerFactor _

lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

lemma eq_of_multiplicative_of_prime_pow {c g : ℕ → ℂ}
    (hc1 : c 1 = 1) (hg1 : g 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → c (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = g n := by
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa using hc1.trans hg1.symm
    | succ k => exact hpow p hp (k + 1) (Nat.succ_pos k)
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmul a b hcop, iha (by omega), ihb (by omega)]

lemma hasAnalyticContinuation_of_qExpansion (E : WeierstrassCurve ℚ)
    (N : ℕ) (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨ModularForm.L (two_pos : (0 : ℤ) < 2) f,
    fun z ↦ (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt z, fun s hs ↦ ?_⟩
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term (fun n : ℕ ↦ (E.LFunction n : ℂ)) s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← he] at h
  exact h.tsum_eq.symm

lemma cuspForm_of_model (E E' : WeierstrassCurve ℚ) (hL_eq : E'.LFunction = E.LFunction)
    (N : ℕ) (_hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (hfmul : ∀ m n : ℕ, m.Coprime n →
      (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
        (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (hfpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E'.LFunction (p ^ k) : ℂ)) :
    ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  have hEmul : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  refine eq_of_multiplicative_of_prime_pow hf1
    (by exact_mod_cast hEmul.map_one)
    hfmul
    (fun m n hmn ↦ by
      have hm := hEmul.map_mul_of_coprime hmn
      exact_mod_cast hm)
    (fun p hp k hk ↦ ?_)
  have hpk := hfpow p hp k hk
  rwa [hL_eq] at hpk

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1.H2 := by
  intro hinv hsemi hnonsemi E hE
  by_cases hs : ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)
  · obtain ⟨C, W, hCE, hss⟩ := hs
    have hΔQ : (W.baseChange ℚ).Δ ≠ 0 := by
      rw [← hCE]
      exact (C • E).isUnit_Δ.ne_zero
    have hΔZ : W.Δ ≠ 0 := by
      intro hz
      apply hΔQ
      change (W.map (algebraMap ℤ ℚ)).Δ ≠ 0 at hΔQ
      rw [WeierstrassCurve.map_Δ, hz, map_zero] at hΔQ
      exact False.elim (hΔQ rfl)
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hsemi W hΔZ hss
    have hL_eq : (W.baseChange ℚ).LFunction = E.LFunction := by
      rw [← hCE]
      exact hinv E C
    exact hasAnalyticContinuation_of_qExpansion E N hN f
      (cuspForm_of_model E (W.baseChange ℚ) hL_eq N hN f hf1 hfmul hfpow)
  · obtain ⟨C₁, A, B, hAB, hmodel⟩ := exists_short_integral_model E
    let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    have hns : ¬ ∃ (C₂ : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
        C₂ • E' = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ) := by
      rintro ⟨C₂, W, hC₂, hss⟩
      refine hs ⟨C₂ * C₁, W, ?_, hss⟩
      rw [mul_smul, hmodel]
      exact hC₂
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hnonsemi A B hAB hns
    have hL_eq : E'.LFunction = E.LFunction := by
      have h1 : (C₁ • E).LFunction = E.LFunction := hinv E C₁
      rwa [hmodel] at h1
    exact hasAnalyticContinuation_of_qExpansion E N hN f
      (cuspForm_of_model E E' hL_eq N hN f hf1 hfmul hfpow)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2
