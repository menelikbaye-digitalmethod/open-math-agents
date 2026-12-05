import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

/-!
# A finite coefficient and quadrature test for a central derivative

The arithmetic test uses finitely many elliptic coefficients, logarithms and
exponentials on a rational mesh. Its error combines a geometric bound for the
omitted coefficients, a positive exponential tail for the Mellin integral and
a rectangle error on a bounded interval. The last bound telescopes the changes
of two monotone factors, so it is uniform in the Fourier index. The local Euler
factors also give an unconditional bound by n times the divisor count and
absolute convergence at three.

The elementary local Euler-factor and point-count lemmas are adapted from
proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean. The normalized
Mellin derivative and folding argument are adapted from
reductions/WeierstrassCurve.Affine.Rat.weakBSD.R2.lean.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

section
open Polynomial Finset BigOperators
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_eq_sum_roots {u : ℕ → ℤ} {a q : ℤ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        exact_mod_cast hrec m
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

private lemma quad_seq_bound_trivial {u : ℕ → ℤ} {a : ℤ} {p : ℕ}
    (hp : 1 ≤ p) (ha : |a| ≤ (p : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : |(a : ℝ)| ≤ (p : ℝ) := by exact_mod_cast ha
  have hex : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧
      ‖α‖ ≤ (p : ℝ) ∧ ‖β‖ ≤ (p : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ)
    · let d : ℝ := Real.sqrt (4 * (p : ℝ) - (a : ℝ) ^ 2)
      have hd_sq : d ^ 2 = 4 * (p : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + Complex.I * ((d / 2 : ℝ) : ℂ)
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - Complex.I * ((d / 2 : ℝ) : ℂ)
      have hα_re : α.re = (a : ℝ) / 2 := by simp [α]
      have hα_im : α.im = d / 2 := by simp [α]
      have hβ_re : β.re = (a : ℝ) / 2 := by simp [β]
      have hβ_im : β.im = -(d / 2) := by simp [β]
      have hnorm_sq : ‖α‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]
        nlinarith [hd_sq]
      have hnorm_sqβ : ‖β‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ_re, hβ_im]
        nlinarith [hd_sq]
      have hα_le : ‖α‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg α, hnorm_sq, hpR]
      have hβ_le : ‖β‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg β, hnorm_sqβ, hpR]
      refine ⟨α, β, ?_, ?_, hα_le, hβ_le⟩
      · apply Complex.ext <;> simp [hα_re, hβ_re, hα_im, hβ_im]
      · apply Complex.ext
        · simp only [Complex.mul_re, hα_re, hβ_re, hα_im, hβ_im, Int.cast_natCast,
            Complex.natCast_re]
          nlinarith [hd_sq]
        · simp only [Complex.mul_im, hα_re, hβ_re, hα_im, hβ_im, Complex.intCast_im]
          ring
    · push Not at hdisc
      let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (p : ℝ))
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = (a : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt (by linarith)
      have hd_le : d ≤ |(a : ℝ)| := by
        have hsq : d ^ 2 ≤ |(a : ℝ)| ^ 2 := by
          rw [sq_abs, hd_sq]; linarith
        nlinarith [abs_nonneg (a : ℝ)]
      let αR : ℝ := ((a : ℝ) + d) / 2
      let βR : ℝ := ((a : ℝ) - d) / 2
      have hαR : |αR| ≤ (p : ℝ) := by
        have h1 : |αR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [αR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      have hβR : |βR| ≤ (p : ℝ) := by
        have h1 : |βR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [βR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · apply Complex.ext
        · simp [αR, βR]; ring
        · simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Int.cast_natCast,
            Complex.natCast_re, mul_zero, sub_zero]
          dsimp [αR, βR]; nlinarith [hd_sq]
        · simp
      · simpa [Complex.norm_real] using hαR
      · simpa [Complex.norm_real] using hβR
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
  have hformula := quad_seq_eq_sum_roots hu0 hu1 hrec hsum hprod k
  have hnorm_eq : |(u k : ℝ)| = ‖(u k : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖α‖ ^ j * ‖β‖ ^ (k - j)
                ≤ (p : ℝ) ^ j * (p : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = (p : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
    _ = ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by simp

private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  classical
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  classical
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega

open NumberField IsDedekindDomain in
private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

open NumberField IsDedekindDomain in
private lemma localPowerSeries_coeff_bounds (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    ∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  classical
  intro p g
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hp1 : 1 ≤ p := hp.one_le
  have hpR1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = p := residueField_card_eq_prime v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = p := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have htriv_one : ∀ k : ℕ, (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
    intro k
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hpR1
    nlinarith
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange K).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange K).minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (p : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (p : ℤ) * X ^ 2 := by
      dsimp only [a]
      rw [hq_eq]
    have ha_triv : |a| ≤ (p : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    let u : ℕ → ℤ := fun k =>
      PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    rw [hpoly_eq]
    intro k
    exact quad_seq_bound_trivial (u := u) hp1 ha_triv hrec.1 hrec.2.1 hrec.2.2 k
  · intro k
    have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X]; simp
    rw [hc, abs_one]
    exact htriv_one k
  · intro k
    have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hc]
    exact htriv_one k
  · intro k
    have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans (htriv_one k)

open NumberField IsDedekindDomain in
private lemma LFunction_rat_props (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(E.LFunction (p ^ k) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hloc_mult : ∀ v, (loc v).IsMultiplicative := fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v)
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow (g v) (hg_const v)
  have hL_mult : E.LFunction.IsMultiplicative := by
    rw [hL_eq]
    exact ArithmeticFunction.isMultiplicative_eulerProduct loc hloc_mult
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  have hval : ∀ p' : Nat.Primes, ∀ k : ℕ,
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k (g ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p')) := by
    intro p' k
    set p : ℕ := p'.1
    have hp : p.Prime := p'.2
    let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hqv₀ : q v₀ = p := by
      dsimp [q, v₀]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
    let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
    have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
      rw [hL_eq]
      exact hs₀ s (Finset.subset_insert v₀ s₀)
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
      rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
    have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
        ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [ArithmeticFunction.one_apply]
      | insert v t' hvt' ih =>
        intro m hm
        have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
        have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
        have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
        have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
        have hterm : ∀ d ∈ m.divisorsAntidiagonal,
            loc v d.1 * (∏ w ∈ t', loc w) d.2 =
              if d = (1, 1) ∧ m = 1 then 1 else 0 := by
          intro d hd
          obtain ⟨hd_mul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
          have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
          rw [ih hv₀_not' d.2 hd2_dvd]
          by_cases hd2 : d.2 = 1
          · rw [if_pos hd2, mul_one]
            have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
            by_cases hm1 : m = 1
            · subst hm1
              have hd1 : d.1 = 1 := hd1_eq
              have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
              rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
            · rw [if_neg (fun h => hm1 h.2)]
              rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
              · rfl
              · rintro ⟨j, hj⟩
                have hj0 : j ≠ 0 := by
                  intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
                have hqv_dvd_m : q v ∣ m := by
                  rw [← hd1_eq, ← hj]
                  exact dvd_pow_self (q v) hj0
                have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
                have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
                exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
          · rw [if_neg hd2, mul_zero, if_neg]
            rintro ⟨rfl, _⟩; exact hd2 rfl
        rw [Finset.sum_congr rfl hterm]
        by_cases hm1 : m = 1
        · subst hm1
          rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
          · simp
          · intro d _ hd1; simp [hd1]
          · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
        · rw [if_neg hm1]
          exact Finset.sum_eq_zero fun d _ => by simp [hm1]
    rw [hsplit, ArithmeticFunction.mul_apply]
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
      dsimp [loc]
      rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    · intro d hd hd_ne
      obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
      rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
      by_cases hd2 : d.2 = 1
      · exfalso
        rw [hd2, mul_one] at hd_mul
        exact hd_ne (Prod.ext hd_mul hd2)
      · rw [if_neg hd2, mul_zero]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim
  refine ⟨hL_mult, ?_⟩
  · intro p hp k
    let p' : Nat.Primes := ⟨p, hp⟩
    have hqv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p') : ℕ) = p := by
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    rw [show p = (p' : ℕ) from rfl, hval p' k]
    have hb := (localPowerSeries_coeff_bounds E
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p')) k
    rw [hqv] at hb
    exact hb
private lemma isMultiplicative_prod_primePow {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) :
    f (∏ p ∈ P, p ^ e p) = ∏ p ∈ P, f (p ^ e p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [hf.1]
  | insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((Nat.coprime_primes hp hqp).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hf.2 hcop, ih hs]


/-- The coefficients of the rational elliptic L-function satisfy a uniform
quadratic bound, obtained using the elementary point-count bound on each
reduction and multiplicativity. -/
theorem elliptic_divisor_bound (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ (n.divisors.card:ℝ)*(n:ℝ) := by
  classical
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨hm,hp⟩ := LFunction_rat_props E
  have prodN := Nat.prod_factorization_pow_eq_self hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod] using prodN
  have hfac : E.LFunction n=∏ p ∈ n.primeFactors, E.LFunction (p^n.factorization p) := by
    conv_lhs => rw [← hprod]
    exact isMultiplicative_prod_primePow hm _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) _
  rw [hfac,Int.cast_prod,Finset.abs_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (((n.factorization p+1:ℕ):ℝ)*(p:ℝ)^n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p pp => hp p (Nat.prime_of_mem_primeFactors pp) _
    _ = _ := by
      rw [Finset.prod_mul_distrib,Nat.card_divisors hn,Nat.cast_prod]
      congr 1
      exact_mod_cast hprod

theorem elliptic_coefficient_bound (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ (n:ℝ)^2 := by
  refine (elliptic_divisor_bound E n).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n) (Nat.cast_nonneg _)

open scoped ArithmeticFunction.zeta in
/-- The divisor-count majorant gives absolute convergence at three, via the
square of the absolutely convergent zeta series at two. -/
theorem elliptic_summable_three (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ => (E.LFunction n:ℂ)) 3 := by
  let z : ArithmeticFunction ℂ := ArithmeticFunction.zeta
  have hz : LSeriesSummable (fun n => z n) (2:ℂ) :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by norm_num)
  have hzz := ArithmeticFunction.LSeriesSummable_mul hz hz
  have zval (n : ℕ) : (z*z) n = (n.divisors.card:ℂ) := by
    change ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)*z) n=_
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    calc
      _ = ∑ d ∈ n.divisors, (1:ℂ) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [z,(Nat.pos_of_mem_divisors hd).ne']
      _ = _ := by simp
  apply hzz.norm.of_norm_bounded
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · rw [zval]
    simp only [show (3:ℂ).re=3 by norm_num,show (2:ℂ).re=2 by norm_num,Real.rpow_ofNat,
      Complex.norm_natCast]
    have hnorm : ‖(E.LFunction n:ℂ)‖=|(E.LFunction n:ℝ)| := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm]
    have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      _ ≤ ((n.divisors.card:ℝ)*(n:ℝ))/(n:ℝ)^3 :=
        div_le_div_of_nonneg_right (elliptic_divisor_bound E n) (by positivity)
      _ = _ := by field_simp

end

open Asymptotics Filter MeasureTheory Set
open scoped Topology BigOperators

variable {P : WeakFEPair ℂ}

private theorem logPow_top (n : ℕ) :
    (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] fun t ↦ t ^ (1 : ℝ) := by
  simp only [Real.rpow_one]
  change (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] (id : ℝ → ℝ)
  exact (Real.isLittleO_pow_log_id_atTop (n := n)).isBigO

private theorem logPow_zero (n : ℕ) :
    (fun t : ℝ ↦ Real.log t ^ n) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-1 : ℝ) := by
  rw [← isBigO_norm_left]
  simpa only [Real.norm_eq_abs, abs_pow, Real.rpow_natCast] using
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ) (by norm_num : (-1 : ℝ) < 0)).isBigO

private theorem moment_top (hP : IsStrongFEPair P) (n : ℕ) (a : ℝ) :
    (fun t ↦ Real.log t ^ n • P.f t) =O[atTop] fun t ↦ t ^ a := by
  refine ((logPow_top n).smul (hP.hf_top (a - 1))).congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht, show (1 : ℝ) + (a - 1) = a by ring]

private theorem moment_zero (hP : IsStrongFEPair P) (n : ℕ) (a : ℝ) :
    (fun t ↦ Real.log t ^ n • P.f t) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ a := by
  refine ((logPow_zero n).smul (hP.hf_zero (a + 1))).congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [smul_eq_mul, ← Real.rpow_add ht0, show (-1 : ℝ) + (a + 1) = a by ring]

private theorem moment_locally_integrable (P : WeakFEPair ℂ) (n : ℕ) :
    LocallyIntegrableOn (fun t ↦ Real.log t ^ n • P.f t) (Ioi 0) :=
  P.hf_int.continuousOn_smul isOpen_Ioi.isLocallyClosed
    ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow n)

private theorem moment_integrable (hP : IsStrongFEPair P) (n : ℕ) :
    IntegrableOn (fun t ↦ Real.log t ^ n • P.f t) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) (a := (2 : ℝ)) (b := 0)
    (moment_locally_integrable P n) (moment_top hP n (-2)) (by norm_num)
    (by simpa using moment_zero hP n 0) (by norm_num)
  simpa [MellinConvergent] using h

/-- All derivatives of the completed L-function of a strong functional-equation
pair are Mellin transforms with the corresponding power of log as weight. -/
theorem iteratedDeriv_completed_eq_mellin_logPow (hP : IsStrongFEPair P) (n : ℕ) :
    iteratedDeriv n P.Λ = fun s ↦ mellin (fun t ↦ Real.log t ^ n • P.f t) s := by
  induction n with
  | zero => simpa using hP.Λ_eq
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h := mellin_hasDerivAt_of_isBigO_rpow (s := s) (a := s.re + 1) (b := s.re - 1)
      (moment_locally_integrable P n) (moment_top hP n (-(s.re + 1))) (by linarith)
      (moment_zero hP n (-(s.re - 1))) (by linarith)
    simpa only [pow_succ', mul_smul] using h.2.deriv

/-- The n-th central derivative is the n-th logarithmic moment on (0,∞). -/
theorem central_derivative_eq_logMoment (hP : IsStrongFEPair P) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = ∫ t in Ioi (0 : ℝ), Real.log t ^ n • P.f t := by
  rw [iteratedDeriv_completed_eq_mellin_logPow hP]
  simp [mellin]

/-- For a self-dual weight-two functional-equation pair, the central moment
on (0,∞) folds at t = 1. In compatible parity the tail integral is doubled. -/
theorem central_derivative_eq_tail_logMoment (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = (1 + P.ε * (-1 : ℂ) ^ n) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t := by
  let F : ℝ → ℂ := fun t ↦ Real.log t ^ n • P.f t
  let J := Ioc (0 : ℝ) 1
  let tail := Ioi (1 : ℝ)
  have hInt : IntegrableOn F (Ioi 0) := moment_integrable hP n
  have hSplit : (∫ t in Ioi (0 : ℝ), F t) = (∫ t in J, F t) + ∫ t in tail, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2)
      measurableSet_Ioi (hInt.mono_set Ioc_subset_Ioi_self)
      (hInt.mono_set (Ioi_subset_Ioi (by norm_num)))
  have hRestrict : mellin (indicator J F) 1 = ∫ t in J, F t := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hLeft : (∫ t in J, F t) = (P.ε * (-1 : ℂ) ^ n) * ∫ t in tail, F t := by
    have hInvert :
        mellin (fun t : ℝ ↦ indicator J F t⁻¹) (-1 : ℂ) = mellin (indicator J F) 1 := by
      simpa only [neg_neg] using mellin_comp_inv (indicator J F) (-1 : ℂ)
    rw [← hRestrict, ← hInvert]
    change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹) =
      (P.ε * (-1 : ℂ) ^ n) * ∫ t in tail, F t
    have hEq :
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹) =
          ∫ t : ℝ in Ioi 0, indicator (Ici (1 : ℝ)) (fun u ↦
            (P.ε * (-1 : ℂ) ^ n) * F u) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹ = _
      have ht0 : 0 < t := ht
      have hInv : t⁻¹ ∈ J ↔ t ∈ Ici (1 : ℝ) := by
        change (0 < t⁻¹ ∧ t⁻¹ ≤ 1) ↔ 1 ≤ t
        rw [and_iff_right (inv_pos.mpr ht0), inv_le_one₀ ht0]
      by_cases h : t ∈ Ici (1 : ℝ)
      · rw [indicator_of_mem (hInv.mpr h), indicator_of_mem h]
        have hF := P.h_feq t ht
        rw [hk, hSelf, one_div, Real.rpow_two] at hF
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        dsimp [F]
        rw [Real.log_inv, hF, show ((-1 : ℂ) - 1) = -((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_neg, Complex.cpow_natCast]
        simp only [smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_neg]
        have hLogPow : (-(Real.log t : ℂ)) ^ n = (-1 : ℂ) ^ n * (Real.log t : ℂ) ^ n := by
          rw [← mul_pow, neg_one_mul]
        rw [hLogPow]
        field_simp [htC]
      · rw [indicator_of_notMem (hInv.not.mpr h), indicator_of_notMem h, smul_zero]
    have hSubset : Ici (1 : ℝ) ⊆ Ioi 0 := by
      intro t ht
      exact show 0 < t from (show (0 : ℝ) < 1 by norm_num).trans_le ht
    rw [hEq, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr hSubset, integral_Ici_eq_integral_Ioi, integral_const_mul]
  rw [central_derivative_eq_logMoment hP, hSplit, hLeft]
  ring




/-- Pointwise bound for the integrand of one logarithmic Mellin weight. -/
theorem log_kernel_pointwise (j : ℕ) {x t : ℝ} (hx : 0<x) (ht : 1≤t) :
    (Real.log t)^j * Real.exp (-x*t) ≤
      (j.factorial:ℝ)*(2/x)^j * Real.exp ((-x/2)*t) := by
  have ht0 : 0<t := by linarith
  have hx2 : 0<x/2 := by positivity
  have hlog := pow_le_pow_left₀ (Real.log_nonneg ht) (Real.log_le_self ht0.le) j
  have h := Real.pow_div_factorial_le_exp (x/2*t) (by positivity) j
  have h' := (div_le_iff₀ (by positivity : (0:ℝ)<j.factorial)).mp h
  have hp : t^j ≤ (j.factorial:ℝ)*(2/x)^j * Real.exp (x/2*t) := by
    calc
      t^j = (2/x)^j*(x/2*t)^j := by rw [← mul_pow]; field_simp
      _ ≤ (2/x)^j * (Real.exp (x/2*t)*j.factorial) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ((j.factorial:ℝ)*(2/x)^j * Real.exp (x/2*t)) * Real.exp (-x*t) :=
      mul_le_mul_of_nonneg_right (hlog.trans hp) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

theorem log_kernel_integrable_bound (j : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun t : ℝ => (Real.log t)^j * Real.exp (-x*t)) (Ioi 1) ∧
    0 ≤ (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-x*t)) ∧
    (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-x*t)) ≤
      (j.factorial:ℝ)*(2/x)^(j+1)*Real.exp (-x/2) := by
  have hM := (integrableOn_exp_mul_Ioi (by linarith : -x/2<0) 1).const_mul
    ((j.factorial:ℝ)*(2/x)^j)
  have hm : IntegrableOn (fun t : ℝ => (Real.log t)^j * Real.exp (-x*t)) (Ioi 1) := by
    apply hM.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:= (1:ℝ)))] with t ht
    have ht' : 1≤t := (show 1<t from ht).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg ht') _) (Real.exp_pos _).le)]
    exact log_kernel_pointwise j hx ht'
  refine ⟨hm,setIntegral_nonneg measurableSet_Ioi (fun t ht =>
    mul_nonneg (pow_nonneg (Real.log_nonneg (show 1<t from ht).le) _) (Real.exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ t in Ioi (1:ℝ), (j.factorial:ℝ)*(2/x)^j * Real.exp ((-x/2)*t) :=
      setIntegral_mono_on hm hM measurableSet_Ioi (fun t ht => log_kernel_pointwise j hx (show 1<t from ht).le)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -x/2<0),mul_one,pow_succ]
      field_simp

/-- A geometric majorant gives the truncation error for any signed series. -/
theorem geometric_remainder (v : ℕ → ℝ) {q B : ℝ} (hq : 0≤q) (hq1 : q<1) 
    (hv : ∀ n, |v n|≤B*q^n) (M : ℕ) :
    |(∑' n, v n)-∑ n ∈ Finset.range M, v n| ≤ B*q^M/(1-q) := by
  have g := summable_geometric_of_lt_one hq hq1
  have vs : Summable v := (g.mul_left B).of_norm_bounded fun n => by simpa using hv n
  have dom (n : ℕ) : |v (n+M)|≤(B*q^M)*q^n := by
    calc
      _ ≤ B*q^(n+M) := hv _
      _ = _ := by rw [pow_add]; ring
  have av : Summable (fun n => |v (n+M)|) :=
    ((g.mul_left (B*q^M)).of_nonneg_of_le (fun n => abs_nonneg _) dom)
  rw [← vs.sum_add_tsum_nat_add M,add_sub_cancel_left]
  calc
    _ ≤ ∑' n, |v (n+M)| := by simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
      (show Summable (fun n => ‖v (n+M)‖) by simpa only [Real.norm_eq_abs] using av))
    _ ≤ ∑' n : ℕ, (B*q^M)*q^n := av.tsum_le_tsum dom (g.mul_left _)
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

/-- For order j at least two, the denominator of the Mellin weight absorbs
a cubic coefficient bound. The upper bound decays geometrically in n. -/
theorem weighted_kernel_bound (j n : ℕ) (hj : 2≤j) (a α : ℝ) (hα : 0<α)
    (ha : |a|≤((n:ℝ)+1)^3) :
    |a| * (∫ t in Ioi (1:ℝ), (Real.log t)^j*Real.exp (-(α*((n:ℝ)+1))*t)) ≤
      (j.factorial:ℝ)*(2/α)^(j+1)*Real.exp (-α/2)^n := by
  let m : ℝ := n+1
  have hm : 1 ≤ m := by dsimp [m]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have κ := log_kernel_integrable_bound j (mul_pos hα hm0)
  have hn3 : m^3 ≤ m^(j+1) := pow_le_pow_right₀ hm (by omega)
  have hexp : Real.exp (-(α*m)/2) ≤ Real.exp (-α/2)^n := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [m]
    nlinarith only [hα]
  calc
    _ ≤ m^(j+1)*((j.factorial:ℝ)*(2/(α*m))^(j+1)*Real.exp (-(α*m)/2)) :=
      mul_le_mul (ha.trans hn3) κ.2.2 κ.2.1 (by positivity)
    _ = (j.factorial:ℝ)*(2/α)^(j+1)*Real.exp (-(α*m)/2) := by
      rw [show 2/(α*m)=(2/α)/m by rw [div_div],div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Absolute convergence of the integrated Fourier series permits exact
term-by-term integration, and the same majorant bounds its finite tail. -/
theorem finite_Mellin_error (a : ℕ → ℝ) (α : ℝ) (hα : 0<α)
    (ha : ∀ n : ℕ, |a n|≤((n:ℝ)+1)^3) (j : ℕ) (hj : 2≤j) (M : ℕ) :
    let K (n : ℕ) := ∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(α*((n:ℝ)+1))*t)
    let moment := ∫ t in Ioi (1:ℝ), (Real.log t)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*t)
    |moment - ∑ n ∈ Finset.range M, a n*K n| ≤
      ((j.factorial:ℝ)*(2/α)^(j+1))*Real.exp (-α/2)^M/(1-Real.exp (-α/2)) := by
  intro K moment
  let q := Real.exp (-α/2)
  let B := (j.factorial:ℝ)*(2/α)^(j+1)
  let f (n : ℕ) (t : ℝ) := a n*((Real.log t)^j * Real.exp (-(α*((n:ℝ)+1))*t))
  have hq : 0≤q := (Real.exp_pos _).le
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have k (n : ℕ) := log_kernel_integrable_bound j (show 0<α*((n:ℝ)+1) by positivity)
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 1) := (k n).1.const_mul _
  have hInt (n : ℕ) : (∫ t in Ioi (1:ℝ), f n t)=a n*K n := integral_const_mul ..
  have hiAbs (n : ℕ) : (∫ t in Ioi (1:ℝ), ‖f n t‖)=|a n| * K n := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp [f]
    rw [abs_mul,abs_of_nonneg (mul_nonneg
      (pow_nonneg (Real.log_nonneg (show 1<t from ht).le) _) (Real.exp_pos _).le)]
  have dom (n : ℕ) : |a n| * K n≤B*q^n := weighted_kernel_bound j n hj (a n) α hα (ha n)
  have isumm : Summable (fun n => ∫ t in Ioi (1:ℝ), ‖f n t‖) := by
    simp_rw [hiAbs]
    exact ((summable_geometric_of_lt_one hq hq1).mul_left B).of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (k n).2.1) dom
  have heq : (∑' n, a n*K n)=moment := by
    have hh := integral_tsum_of_summable_integral_norm hi isumm
    simp_rw [hInt] at hh
    rw [hh]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (∑' n, f n t) = (Real.log t)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*t)
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f]; ring
  rw [← heq]
  exact geometric_remainder _ hq hq1 (fun n => by
    rw [abs_mul,abs_of_nonneg (k n).2.1]; exact dom n) M

/-- On a uniform grid, the upper and lower rectangles of a product of a
nonnegative increasing and a nonnegative decreasing factor have total gap
at most twice the mesh times the two endpoint suprema. -/
theorem rectangle_gap (F G : ℕ → ℝ) (h : ℝ) (hh : 0≤h) (J : ℕ)
    (hF : Monotone F) (hG : Antitone G) (F0 : 0≤F 0) (GJ : 0≤G J) (G0 : G 0≤1) :
    (∑ i ∈ Finset.range J, h*(F (i+1)*G i-F i*G (i+1))) ≤ 2*h*F J := by
  have term (i : ℕ) (hi : i ∈ Finset.range J) :
      F (i+1)*G i-F i*G (i+1) ≤ (F (i+1)-F i) + F J*((-G (i+1))-(-G i)) := by
    have hu := mul_nonneg (sub_nonneg.mpr (hF (Nat.le_succ i)))
      (sub_nonneg.mpr ((hG (Nat.zero_le i)).trans G0))
    have hv := mul_nonneg (sub_nonneg.mpr (hF (Finset.mem_range.mp hi).le))
      (sub_nonneg.mpr (hG (Nat.le_succ i)))
    linarith only [hu,hv]
  have HX := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_range_sub (fun i => -G i)] at HX
  rw [← Finset.mul_sum]
  have hFJ := F0.trans (hF (Nat.zero_le J))
  have hv := mul_nonneg hFJ (show 0≤1+G J-G 0 by linarith only [G0,GJ])
  have hc : (∑ i ∈ Finset.range J, (F (i+1)*G i-F i*G (i+1))) ≤ 2*F J := by
    linarith only [HX,F0,hv]
  calc
    _ ≤ h*(2*F J) := mul_le_mul_of_nonneg_left hc hh
    _ = _ := by ring

/-- Bound the positive tail past any T≥1, with the exponential evaluated
at T rather than at the original lower endpoint. -/
theorem log_kernel_tail (j : ℕ) {x T : ℝ} (hx : 0<x) (hT : 1≤T) :
    (∫ t in Ioi T, (Real.log t)^j*Real.exp (-x*t)) ≤
      (j.factorial:ℝ)*(2/x)^(j+1)*Real.exp (-x*T/2) := by
  have h := (log_kernel_integrable_bound j hx).1.mono_set (Ioi_subset_Ioi hT)
  have hg := (integrableOn_exp_mul_Ioi (by linarith : -x/2<0) T).const_mul
    ((j.factorial:ℝ)*(2/x)^j)
  calc
    _ ≤ ∫ t in Ioi T, (j.factorial:ℝ)*(2/x)^j * Real.exp ((-x/2)*t) :=
      setIntegral_mono_on h hg measurableSet_Ioi (fun t ht => log_kernel_pointwise j hx (hT.trans (show T<t from ht).le))
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -x/2<0),pow_succ,
        show -x/2*T = -x*T/2 by ring]
      field_simp

/-- Certified rectangle quadrature for a single Mellin weight. -/
theorem kernel_quadrature (j J : ℕ) {x h : ℝ} (hx : 0<x) (hh : 0<h) :
    let t (i : ℕ) := 1+(i:ℝ)*h
    let lower := ∑ i ∈ Finset.range J, h*((Real.log (t i))^j * Real.exp (-x*t (i+1)))
    let K := ∫ y in Ioi (1:ℝ), (Real.log y)^j * Real.exp (-x*y)
    0≤K-lower ∧ K-lower≤2*h*(Real.log (t J))^j+(j.factorial:ℝ)*(2/x)^(j+1)*Real.exp (-x*t J/2) := by
  intro t lower K
  let F (i : ℕ) := (Real.log (t i))^j
  let G (i : ℕ) := Real.exp (-x*t i)
  let f (y : ℝ) := (Real.log y)^j*Real.exp (-x*y)
  have tge (i : ℕ) : 1≤t i := by dsimp [t]; linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hh.le]
  have tinc : Monotone t := by intro i k hik; dsimp [t]; gcongr
  have Finc : Monotone F := by
    intro i k hik
    exact pow_le_pow_left₀ (Real.log_nonneg (tge i)) (Real.log_le_log (by linarith only [tge i]) (tinc hik)) _
  have Gdec : Antitone G := by
    intro i k hik
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (tinc hik) (by linarith))
  have step (i : ℕ) : t (i+1)-t i=h := by dsimp [t]; push_cast; ring
  have ord (i : ℕ) : t i ≤ t (i+1) := tinc (Nat.le_succ i)
  have hint (i : ℕ) : IntervalIntegrable f volume (t i) (t (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · apply ContinuousOn.pow
      apply Real.continuousOn_log.mono
      intro y hy
      rw [uIcc_of_le (ord i)] at hy
      exact ne_of_gt (lt_of_lt_of_le (by linarith only [tge i]) hy.1)
    · fun_prop
  have bounds (i : ℕ) :
      h*(F i*G (i+1)) ≤ ∫ y in t i..t (i+1), f y ∧
      (∫ y in t i..t (i+1), f y) ≤ h*(F (i+1)*G i) := by
    have cmp (y : ℝ) (hy : y ∈ Icc (t i) (t (i+1))) :
        F i*G (i+1)≤f y ∧ f y≤F (i+1)*G i := by
      have L := pow_le_pow_left₀ (Real.log_nonneg (tge i))
        (Real.log_le_log (by linarith only [tge i]) hy.1) j
      have U := pow_le_pow_left₀ (Real.log_nonneg ((tge i).trans hy.1))
        (Real.log_le_log (by linarith only [tge i,hy.1]) hy.2) j
      have lo := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.2 (by linarith : -x≤0))
      have up := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1 (by linarith : -x≤0))
      exact ⟨mul_le_mul L lo (Real.exp_pos _).le (pow_nonneg (Real.log_nonneg ((tge i).trans hy.1)) _),
        mul_le_mul U up (Real.exp_pos _).le (pow_nonneg (Real.log_nonneg (tge (i+1))) _)⟩
    constructor
    · have H := intervalIntegral.integral_mono_on (ord i) (intervalIntegrable_const (c:=F i*G (i+1))) (hint i)
        (fun y hy => (cmp y hy).1)
      simpa only [intervalIntegral.integral_const,step,smul_eq_mul] using H
    · have H := intervalIntegral.integral_mono_on (ord i) (hint i) (intervalIntegrable_const (c:=F (i+1)*G i))
        (fun y hy => (cmp y hy).2)
      simpa only [intervalIntegral.integral_const,step,smul_eq_mul] using H
  have hlo := Finset.sum_le_sum (s:=Finset.range J) (fun i _ => (bounds i).1)
  have hhi := Finset.sum_le_sum (s:=Finset.range J) (fun i _ => (bounds i).2)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=t) (n:=J) (fun i _ => hint i)
  have t0 : t 0=1 := by simp [t]
  rw [hsum,t0] at hlo hhi
  have hInt := (log_kernel_integrable_bound j hx).1
  have heq : (∫ y in (1:ℝ)..t J, f y)+(∫ y in Ioi (t J), f y)=K :=
    intervalIntegral.integral_interval_add_Ioi hInt (hInt.mono_set (Ioi_subset_Ioi (tge J)))
  have tail0 : 0≤∫ y in Ioi (t J), f y := setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (pow_nonneg (Real.log_nonneg ((tge J).trans (show t J<y from hy).le)) _) (Real.exp_pos _).le
  have tail := log_kernel_tail j hx (tge J)
  have width := rectangle_gap F G h hh.le J Finc Gdec (pow_nonneg (Real.log_nonneg (tge 0)) _)
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith only [tge 0])))
  simp_rw [mul_sub] at width
  rw [Finset.sum_sub_distrib] at width
  let upper := ∑ i ∈ Finset.range J, h*(F (i+1)*G i)
  change lower ≤ ∫ y in (1:ℝ)..t J, f y at hlo
  change (∫ y in (1:ℝ)..t J, f y) ≤ upper at hhi
  change upper-lower ≤ 2*h*F J at width
  change (∫ y in Ioi (t J), f y) ≤ _ at tail
  change 0≤K-lower ∧ K-lower ≤ 2*h*F J+_
  constructor <;> linarith only [hlo,hhi,heq,tail0,tail,width]

/-- A finite set of Fourier coefficients and elementary evaluations gives
a fully discrete enclosure for the half-line Mellin moment. -/
theorem discrete_moment_error (a : ℕ → ℝ) (α : ℝ) (hα : 0<α)
    (ha : ∀ n : ℕ, |a n|≤((n:ℝ)+1)^3) (j M J : ℕ) (hj : 2≤j) {h : ℝ} (hh : 0<h) :
    let t (i : ℕ) := 1+(i:ℝ)*h
    let B := (j.factorial:ℝ)*(2/α)^(j+1)
    let q := Real.exp (-α/2)
    let V (n : ℕ) := ∑ i ∈ Finset.range J, h*((Real.log (t i))^j*Real.exp (-(α*((n:ℝ)+1))*t (i+1)))
    let μ := ∫ y in Ioi (1:ℝ), (Real.log y)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*y)
    |μ-∑ n ∈ Finset.range M, a n*V n| ≤ B*q^M/(1-q) +
      (∑ n ∈ Finset.range M, |a n|) * (2*h*(Real.log (t J))^j+B*Real.exp (-α*t J/2)) := by
  intro t B q V μ
  let K (n : ℕ) := ∫ y in Ioi (1:ℝ), (Real.log y)^j * Real.exp (-(α*((n:ℝ)+1))*y)
  let δ := 2*h*(Real.log (t J))^j+B*Real.exp (-α*t J/2)
  have ht : 0 ≤ t J := by dsimp [t]; positivity
  have err (n : ℕ) : |K n-V n|≤δ := by
    have ha' : α≤α*((n:ℝ)+1) := by nlinarith only [mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) n)]
    have hx := hα.trans_le ha'
    obtain ⟨lo,hi⟩ := kernel_quadrature j J hx hh
    change 0≤K n-V n at lo
    rw [abs_of_nonneg lo]
    refine hi.trans (add_le_add le_rfl ?_)
    have hp : 2/(α*((n:ℝ)+1))≤2/α := div_le_div_of_nonneg_left (by norm_num) hα ha'
    have he : -((α*((n:ℝ)+1)))*t J/2 ≤ -α*t J/2 := by
      linarith only [mul_le_mul_of_nonneg_right ha' ht]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) (by positivity))
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by dsimp [B]; positivity)
  have e₁ := finite_Mellin_error a α hα ha j hj M
  change |μ-∑ n ∈ Finset.range M, a n*K n| ≤ B*q^M/(1-q) at e₁
  have e₂ : |(∑ n ∈ Finset.range M, a n*K n)-(∑ n ∈ Finset.range M, a n*V n)| ≤
      (∑ n ∈ Finset.range M, |a n|)*δ := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    calc
      _ ≤ ∑ n ∈ Finset.range M, |a n*K n-a n*V n| := Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := Finset.sum_le_sum fun n _ => by
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (err n) (abs_nonneg _)
  exact (abs_sub_le μ (∑ n ∈ Finset.range M, a n*K n) _).trans (add_le_add e₁ e₂)

/-- Every positive accuracy is attained with a finite coefficient cutoff and
an integer grid denominator. First choose the Fourier cutoff, then the end
of the integration interval, and finally its mesh. -/
theorem arbitrary_accuracy (a : ℕ → ℝ) (α : ℝ) (hα : 0<α) (j : ℕ) {η : ℝ} (hη : 0<η) :
    let B := (j.factorial:ℝ)*(2/α)^(j+1)
    let q := Real.exp (-α/2)
    ∃ M J D : ℕ, 0<D ∧
      let h := (D:ℝ)⁻¹
      let T := 1+(J:ℝ)*h
      B*q^M/(1-q)+(∑ n ∈ Finset.range M, |a n|)*(2*h*(Real.log T)^j+B*Real.exp (-α*T/2)) < η := by
  intro B q
  have hq : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have pick (C : ℝ) : ∃ m : ℕ, C*q^m<η/3 := by
    have H : Tendsto (fun m : ℕ => C*q^m) atTop (𝓝 0) := by simpa using hp.const_mul C
    exact (H.eventually (gt_mem_nhds (by linarith : 0<η/3))).exists
  obtain ⟨M,hM⟩ := pick (B/(1-q))
  let W := ∑ n ∈ Finset.range M, |a n|
  obtain ⟨S,hS⟩ := pick (W*B)
  let R : ℝ := 1+S
  let A := 2*W*(Real.log R)^j
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 (A/(η/3)))
  have dpos : 0<(D:ℝ) := lt_of_le_of_lt (le_max_left ..) hD
  have ds : A*(D:ℝ)⁻¹<η/3 := by
    have h := lt_of_le_of_lt (le_max_right ..) hD
    exact (div_lt_iff₀ dpos).2 (by rw [div_lt_iff₀ (by linarith : 0<η/3)] at h; linarith only [h])
  refine ⟨M,S*D,D,by exact_mod_cast dpos,?_⟩
  dsimp only
  have hR : 1+((S*D:ℕ):ℝ)*(D:ℝ)⁻¹=R := by dsimp [R]; push_cast; field_simp
  rw [hR]
  have he : Real.exp (-α*R/2) ≤ q^S := by
    dsimp [q,R]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [hα]
  have hW : 0≤W := Finset.sum_nonneg fun n _ => abs_nonneg _
  have hB : 0≤B := by dsimp [B]; positivity
  have hSb := mul_le_mul_of_nonneg_left he (mul_nonneg hW hB)
  change B*q^M/(1-q)+W*(2*(D:ℝ)⁻¹*Real.log R^j+B*Real.exp (-α*R/2)) < η
  dsimp [A] at ds
  rw [div_mul_eq_mul_div] at hM
  linarith only [ds,hM,hS,hSb]

/-- A nonzero half-line moment has a strict finite certificate for this
very error bound. -/
theorem finite_certificate_of_nonzero (a : ℕ → ℝ) (α : ℝ) (hα : 0<α)
    (ha : ∀ n : ℕ, |a n|≤((n:ℝ)+1)^3) (j : ℕ) (hj : 2≤j)
    (hne : (∫ y in Ioi (1:ℝ), (Real.log y)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*y)) ≠ 0) :
    ∃ M J D : ℕ, 0<D ∧
      let h := (D:ℝ)⁻¹
      let t (i : ℕ) := 1+(i:ℝ)*h
      let B := (j.factorial:ℝ)*(2/α)^(j+1)
      let q := Real.exp (-α/2)
      let V (n : ℕ) := ∑ i ∈ Finset.range J, h*((Real.log (t i))^j*Real.exp (-(α*((n:ℝ)+1))*t (i+1)))
      B*q^M/(1-q)+(∑ n ∈ Finset.range M, |a n|)*(2*h*(Real.log (t J))^j+B*Real.exp (-α*t J/2)) <
        |∑ n ∈ Finset.range M, a n*V n| := by
  let μ := ∫ y in Ioi (1:ℝ), (Real.log y)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*y)
  obtain ⟨M,J,D,hD,hs⟩ := arbitrary_accuracy a α hα j (η:=|μ|/2) (half_pos (abs_pos.mpr hne))
  refine ⟨M,J,D,hD,?_⟩
  have hb := discrete_moment_error a α hα ha j M J hj (h:=(D:ℝ)⁻¹) (by positivity)
  dsimp only at hb hs ⊢
  let v := ∑ n ∈ Finset.range M, a n * ∑ i ∈ Finset.range J,
    (D:ℝ)⁻¹*((Real.log (1+(i:ℝ)*(D:ℝ)⁻¹))^j * Real.exp (-(α*((n:ℝ)+1))*(1+((i+1:ℕ):ℝ)*(D:ℝ)⁻¹)))
  change |μ-v| ≤ _ at hb
  change _ < |v|
  have h := abs_sub_le μ v 0
  simp only [sub_zero] at h
  linarith only [h,hb,hs]



/-- The classical modularity input, in a normalization compatible with the
self-dual functional equation on the positive imaginary axis. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (α : ℝ) (L G : ℂ → ℂ) (P : WeakFEPair ℂ),
      0<α ∧ HasseWeil.HasAnalyticContinuation E L ∧ AnalyticAt ℂ G 1 ∧ G 1≠0 ∧
      IsStrongFEPair P ∧ P.k=2 ∧ P.g=P.f ∧ P.Λ=G*L ∧ (∀ t : ℝ, 0<t → (P.f t).im=0) ∧
      ∀ t : ℝ, 0<t → (P.f t).re =
        ∑' n : ℕ, (E.LFunction (n+1):ℝ)*Real.exp (-(α*((n:ℝ)+1))*t)

/-- After a double central zero, the arithmetic input is a strict inequality
using initial elliptic coefficients and elementary values on a rational grid. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (α : ℝ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
    let a (n : ℕ) := (E.LFunction (n+1):ℝ)
    0<α → HasseWeil.HasAnalyticContinuation E L → L 1=0 → deriv L 1=0 →
    IsStrongFEPair P → P.k=2 → P.g=P.f →
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1≠0 ∧ P.Λ=G*L) →
    (∀ t : ℝ, 0<t → (P.f t).im=0) →
    (∀ t : ℝ, 0<t → (P.f t).re=∑' n : ℕ, a n*Real.exp (-(α*((n:ℝ)+1))*t)) →
    ∃ j M J D : ℕ, 2≤j ∧ j≤Module.finrank ℤ E.Point ∧ 0<D ∧
      1+P.ε*(-1:ℂ)^j≠0 ∧
      let h := (D:ℝ)⁻¹
      let t (i : ℕ) := 1+(i:ℝ)*h
      let B := (j.factorial:ℝ)*(2/α)^(j+1)
      let q := Real.exp (-α/2)
      let V (n : ℕ) := ∑ i ∈ Finset.range J,
        h*((Real.log (t i))^j*Real.exp (-(α*((n:ℝ)+1))*t (i+1)))
      B*q^M/(1-q)+(∑ n ∈ Finset.range M, |a n|)*
        (2*h*(Real.log (t J))^j+B*Real.exp (-α*t J/2)) <
          |∑ n ∈ Finset.range M, a n*V n|

section

private theorem nonzero_derivative_of_product {L G : ℂ → ℂ} {j : ℕ}
    (hL : AnalyticAt ℂ L 1) (hG : AnalyticAt ℂ G 1)
    (h : iteratedDeriv j (G*L) 1 ≠ 0) : ∃ k ≤ j, iteratedDeriv k L 1 ≠ 0 := by
  by_contra! hall
  have ho : ((j+1:ℕ):ℕ∞) ≤ analyticOrderAt L 1 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL).2 fun k hk => hall k (by omega)
  have hp : ((j+1:ℕ):ℕ∞) ≤ analyticOrderAt (G*L) 1 := by
    rw [analyticOrderAt_mul hG hL]
    exact ho.trans (le_add_self ..)
  exact h ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hG.mul hL)).1 hp j (by omega))

end

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3 := by
  intro model certificate E _
  dsimp only
  intro vanish
  obtain ⟨α,L,G,P,hα,hL,hG,hG0,hP,hk,hSelf,hprod,hReal,hFourier⟩ := model E
  let a (n : ℕ) := (E.LFunction (n+1):ℝ)
  have hdiff : Differentiable ℂ L := fun z => (hL.1 z).differentiableAt
  have hagree : L =ᶠ[𝓝 4] LSeries (fun n : ℕ => (E.LFunction n:ℂ)) := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds (by norm_num : (3/2:ℝ)<(4:ℂ).re)] with z hz
    exact hL.2 z hz
  have lim := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.central_derivative_diagonal
    hdiff hagree (elliptic_summable_three E)
  have hz (j : ℕ) (hj : j<2) : iteratedDeriv j L 1=0 := tendsto_nhds_unique (lim j) (vanish j hj)
  obtain ⟨j,M,J,D,hj,hr,hD,hParity,hgap⟩ := certificate E α L P hα hL
    (by simpa using hz 0 (by decide)) (by simpa using hz 1 (by decide)) hP hk hSelf ⟨G,hG,hG0,hprod⟩ hReal hFourier
  have coeff (n : ℕ) : |a n|≤((n:ℝ)+1)^3 := by
    calc
      _ ≤ (((n+1:ℕ):ℝ))^2 := elliptic_coefficient_bound E (n+1)
      _ ≤ _ := by push_cast; exact pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (by decide : 2≤3)
  let μ := ∫ t in Ioi (1:ℝ), (Real.log t)^j * ∑' n : ℕ, a n * Real.exp (-(α*((n:ℝ)+1))*t)
  have hne : μ≠0 := by
    intro zero
    have bound := discrete_moment_error a α hα coeff j M J hj (h:=(D:ℝ)⁻¹) (by positivity)
    dsimp only at bound hgap
    change |μ-_| ≤ _ at bound
    rw [zero,zero_sub,abs_neg] at bound
    exact (not_lt_of_ge bound) hgap
  have tail : (∫ t in Ioi (1:ℝ), Real.log t^j • P.f t) ≠ 0 := by
    intro h
    have hi := (moment_integrable hP j).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
    have hreal : (∫ t in Ioi (1:ℝ), (Real.log t^j • P.f t).re) =
        (∫ t in Ioi (1:ℝ), Real.log t^j • P.f t).re := integral_re hi
    rw [h,Complex.zero_re] at hreal
    apply hne
    rw [← hreal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [Complex.smul_re,smul_eq_mul]
    rw [hFourier t (by linarith only [show 1<t from ht])]
  have H : iteratedDeriv j (G*L) 1≠0 := by
    rw [← hprod,central_derivative_eq_tail_logMoment hP hk hSelf j]
    exact mul_ne_zero hParity tail
  obtain ⟨k,hkj,hn⟩ := nonzero_derivative_of_product (hL.1 1) hG H
  have pos := norm_pos_iff.mpr hn
  refine ⟨‖iteratedDeriv k L 1‖/2,half_pos pos,?_⟩
  exact (((lim k).norm.eventually (lt_mem_nhds (half_lt_self pos))).mono
    fun K hK => ⟨k,hkj.trans hr,hK.le⟩).frequently

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2
