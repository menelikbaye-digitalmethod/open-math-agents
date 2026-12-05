import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3`

We reduce Hypothesis 3 of Tao's logarithmically averaged two-point Elliott conjecture reduction
(prime reciprocal density and discrete `L⁴` restriction for primes on the dyadic interval
`P_H = {p prime : δ H / 2 ≤ p ≤ δ H}`) to two independent number-theoretic statements:

1. (`H1`) **Dyadic prime reciprocal sum bounds**:
   `1 / (4 log H) ≤ ∑_{p ∈ P_H} 1 / p ≤ 2 / log H` for all sufficiently large `H`.
2. (`H2`) **Prime additive energy in dyadic intervals**:
   `#{(p₁, p₂, p₃, p₄) ∈ P_H⁴ : p₁ + p₂ = p₃ + p₄} ≤ C H³ / (log H)⁴` for all sufficiently
   large `H`.

Inside `main`, we expand the discrete `L⁴` moment via finite Fourier orthogonality on
`Finset.range H`, use the no-wraparound condition `δ ≤ 1 / 4` (`p₁ + p₂ < H`) to convert
congruence modulo `H` into exact additive equality `p₁ + p₂ = p₃ + p₄`, and bound each
reciprocal quadruple weight `(p₁ p₂ p₃ p₄)⁻¹ ≤ 16 / (δ⁴ H⁴)`.
-/

open Finset Complex
open scoped Classical BigOperators

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1

/- ### Helper lemmas -/

private lemma star_exp_neg (k p H : ℕ) :
    star (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) =
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

private lemma exp_range_sum_orthogonality {H : ℕ} (hH : 0 < H) (m : ℤ) :
    (∑ k ∈ Finset.range H,
      Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ) / (H : ℂ)))) =
    if (H : ℤ) ∣ m then (H : ℂ) else 0 := by
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  by_cases hdvd : (H : ℤ) ∣ m
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ k ∈ Finset.range H,
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (((H : ℤ) * q : ℤ) : ℂ) / (H : ℂ))) = 1 := by
      intro k _
      have hexp : -2 * Real.pi * Complex.I * ((k : ℂ) * (((H : ℤ) * q : ℤ) : ℂ) / (H : ℂ)) =
          ((-(k : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hHne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [if_neg hdvd]
    set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / (H : ℂ)))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : -((m : ℂ) / (H : ℂ)) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * Real.pi * Complex.I * (-((m : ℂ) / (H : ℂ)))
            = -2 * Real.pi * Complex.I * ((m : ℂ) / (H : ℂ)) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = 2 * Real.pi * Complex.I * (q : ℂ) := by ring
      have hmul : (m : ℂ) = (H : ℂ) * ((-q : ℤ) : ℂ) := by
        have h1' : (m : ℂ) / (H : ℂ) = -(q : ℂ) := by linear_combination -hdiv
        have h2' : (m : ℂ) = -(q : ℂ) * (H : ℂ) := (div_eq_iff hHne).mp h1'
        push_cast; rw [h2']; ring
      have hmul_int : m = (H : ℤ) * (-q) := by exact_mod_cast hmul
      exact hdvd ⟨-q, hmul_int⟩
    have hsum_eq : ∑ k ∈ Finset.range H,
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ) / (H : ℂ))) =
        ∑ k ∈ Finset.range H, ζ ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hsum_eq, geom_sum_eq hζ_ne1]
    have hζH : ζ ^ H = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (H : ℂ) * (-2 * Real.pi * Complex.I * ((m : ℂ) / (H : ℂ))) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hHne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζH, sub_self, zero_div]

private lemma no_wraparound_iff {H p₁ p₂ p₃ p₄ : ℕ} (hH : 0 < H)
    (h₁ : 4 * p₁ ≤ H) (h₂ : 4 * p₂ ≤ H) (h₃ : 4 * p₃ ≤ H) (h₄ : 4 * p₄ ≤ H) :
    (H : ℤ) ∣ (((p₁ : ℤ) + (p₂ : ℤ)) - ((p₃ : ℤ) + (p₄ : ℤ))) ↔ p₁ + p₂ = p₃ + p₄ := by
  constructor
  · rintro ⟨q, hq⟩
    have h12 : p₁ + p₂ < H := by omega
    have h34 : p₃ + p₄ < H := by omega
    have hH_pos : (0 : ℤ) < (H : ℤ) := by exact_mod_cast hH
    have hlt : (H : ℤ) * q < (H : ℤ) := by omega
    have hgt : -(H : ℤ) < (H : ℤ) * q := by omega
    have hq_lt : q < 1 := by nlinarith
    have hq_gt : -1 < q := by nlinarith
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  · intro h
    have h0 : ((p₁ : ℤ) + (p₂ : ℤ)) - ((p₃ : ℤ) + (p₄ : ℤ)) = 0 := by omega
    rw [h0]
    exact dvd_zero _

private lemma l4_parseval_identity {H : ℕ} (hH : 0 < H) (P_H : Finset ℕ)
    (hP_ub : ∀ p ∈ P_H, 4 * p ≤ H) :
    ∑ k ∈ Finset.range H,
      ‖∑ p ∈ P_H, ((1 : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))‖ ^ 4 =
    (H : ℝ) * ∑ q ∈ (P_H ×ˢ (P_H ×ˢ (P_H ×ˢ P_H))).filter
      (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2),
        ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
        (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) := by
  let Q : Finset (ℕ × ℕ × ℕ × ℕ) := P_H ×ˢ (P_H ×ˢ (P_H ×ˢ P_H))
  let w : ℕ × ℕ × ℕ × ℕ → ℝ := fun q =>
    ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ k ∈ Finset.range H,
      ((‖∑ p ∈ P_H, ((1 : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))‖ : ℂ) ^ 4) =
      ∑ q ∈ Q, (w q : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((k : ℂ) * ((((q.1 : ℤ) + (q.2.1 : ℤ)) - ((q.2.2.1 : ℤ) + (q.2.2.2 : ℤ)) : ℤ) : ℂ) / (H : ℂ))) := by
    intro k _
    let a : ℕ → ℂ := fun p =>
      ((1 : ℂ) / (p : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))
    let b : ℕ → ℂ := fun p =>
      ((1 : ℂ) / (p : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))
    have hstar : star (∑ p ∈ P_H, a p) = ∑ p ∈ P_H, b p := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [a, b]
      have hsp : star (p : ℂ) = (p : ℂ) := by rw [Complex.star_def, Complex.conj_natCast]
      rw [star_mul', star_div₀, star_one, hsp, star_exp_neg]
    have hpow4 : ((‖∑ p ∈ P_H, a p‖ : ℂ) ^ 4) =
        (∑ p ∈ P_H, a p) * (∑ p ∈ P_H, a p) * (∑ p ∈ P_H, b p) * (∑ p ∈ P_H, b p) := by
      have hsq : (‖∑ p ∈ P_H, a p‖ : ℂ) ^ 2 = (∑ p ∈ P_H, a p) * star (∑ p ∈ P_H, a p) := by
        rw [Complex.star_def, Complex.mul_conj']
      calc ((‖∑ p ∈ P_H, a p‖ : ℂ) ^ 4)
          = ((‖∑ p ∈ P_H, a p‖ : ℂ) ^ 2) ^ 2 := by ring
        _ = ((∑ p ∈ P_H, a p) * star (∑ p ∈ P_H, a p)) ^ 2 := by rw [hsq]
        _ = ((∑ p ∈ P_H, a p) * (∑ p ∈ P_H, b p)) ^ 2 := by rw [hstar]
        _ = (∑ p ∈ P_H, a p) * (∑ p ∈ P_H, a p) * (∑ p ∈ P_H, b p) * (∑ p ∈ P_H, b p) := by ring
    change ((‖∑ p ∈ P_H, a p‖ : ℂ) ^ 4) = _
    rw [hpow4]
    have hprod :
        (∑ p₁ ∈ P_H, a p₁) * (∑ p₂ ∈ P_H, a p₂) * (∑ p₃ ∈ P_H, b p₃) * (∑ p₄ ∈ P_H, b p₄) =
        ∑ p₁ ∈ P_H, ∑ p₂ ∈ P_H, ∑ p₃ ∈ P_H, ∑ p₄ ∈ P_H, a p₁ * a p₂ * b p₃ * b p₄ := by
      calc (∑ p₁ ∈ P_H, a p₁) * (∑ p₂ ∈ P_H, a p₂) * (∑ p₃ ∈ P_H, b p₃) * (∑ p₄ ∈ P_H, b p₄)
          = ∑ p₁ ∈ P_H, a p₁ * ((∑ p₂ ∈ P_H, a p₂) * (∑ p₃ ∈ P_H, b p₃) * (∑ p₄ ∈ P_H, b p₄)) := by
            rw [mul_assoc, mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₁ _ => by ring
        _ = ∑ p₁ ∈ P_H, ∑ p₂ ∈ P_H, a p₁ * a p₂ * ((∑ p₃ ∈ P_H, b p₃) * (∑ p₄ ∈ P_H, b p₄)) := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [mul_assoc (∑ p₂ ∈ P_H, a p₂), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₂ _ => by ring
        _ = ∑ p₁ ∈ P_H, ∑ p₂ ∈ P_H, ∑ p₃ ∈ P_H, a p₁ * a p₂ * b p₃ * (∑ p₄ ∈ P_H, b p₄) := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₃ _ => by ring
        _ = ∑ p₁ ∈ P_H, ∑ p₂ ∈ P_H, ∑ p₃ ∈ P_H, ∑ p₄ ∈ P_H, a p₁ * a p₂ * b p₃ * b p₄ := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
              Finset.sum_congr rfl fun p₃ _ => Finset.mul_sum _ _ _
    rw [hprod]
    dsimp only [Q]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ => ?_
    dsimp only [a, b, w]
    push_cast
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₁ : ℂ) / (H : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₂ : ℂ) / (H : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₃ : ℂ) / (H : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₄ : ℂ) / (H : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I *
          ((k : ℂ) * (((p₁ : ℂ) + (p₂ : ℂ)) - ((p₃ : ℂ) + (p₄ : ℂ))) / (H : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc ((1 : ℂ) / (p₁ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₁ : ℂ) / (H : ℂ)))) *
          ((1 : ℂ) / (p₂ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₂ : ℂ) / (H : ℂ)))) *
          ((1 : ℂ) / (p₃ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₃ : ℂ) / (H : ℂ)))) *
          ((1 : ℂ) / (p₄ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₄ : ℂ) / (H : ℂ))))
        = ((1 : ℂ) / (p₁ : ℂ) * (1 / (p₂ : ℂ)) * (1 / (p₃ : ℂ)) * (1 / (p₄ : ℂ))) *
          (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₁ : ℂ) / (H : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₂ : ℂ) / (H : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₃ : ℂ) / (H : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (p₄ : ℂ) / (H : ℂ)))) := by ring
      _ = _ := by rw [hexp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ q ∈ Q,
      ∑ k ∈ Finset.range H, (w q : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((k : ℂ) * ((((q.1 : ℤ) + (q.2.1 : ℤ)) - ((q.2.2.1 : ℤ) + (q.2.2.2 : ℤ)) : ℤ) : ℂ) / (H : ℂ))) =
      if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 then (H : ℂ) * (w q : ℂ) else 0 := by
    intro q hq
    rw [← Finset.mul_sum, exp_range_sum_orthogonality hH]
    have hq' : q.1 ∈ P_H ∧ q.2.1 ∈ P_H ∧ q.2.2.1 ∈ P_H ∧ q.2.2.2 ∈ P_H := by
      simpa only [Q, Finset.mem_product] using hq
    have hiff := no_wraparound_iff hH (hP_ub _ hq'.1) (hP_ub _ hq'.2.1) (hP_ub _ hq'.2.2.1) (hP_ub _ hq'.2.2.2)
    by_cases heq : q.1 + q.2.1 = q.2.2.1 + q.2.2.2
    · rw [if_pos (hiff.mpr heq), if_pos heq]; ring
    · rw [if_neg (fun hd => heq (hiff.mp hd)), if_neg heq]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [w]
  push_cast
  rfl

/- ### Hypotheses -/

/-- **Hypothesis 1 (Dyadic prime reciprocal sum bounds)**:
for any `δ ∈ (0, 1/4]`, there exists `H₀ ≥ 2` such that for all `H ≥ H₀`,
writing `P_H = {p prime : δ H / 2 ≤ p ≤ δ H}`, the reciprocal prime sum satisfies
`1 / (4 log H) ≤ ∑_{p ∈ P_H} 1 / p ≤ 2 / log H`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      let P_H : Finset ℕ :=
        (Finset.Icc (Nat.ceil (δ * (H : ℝ) / 2)) (Nat.floor (δ * (H : ℝ)))).filter Nat.Prime
      1 / (4 * Real.log (H : ℝ)) ≤ (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ≤ 2 / Real.log (H : ℝ)

/-- **Hypothesis 2 (Prime additive energy in dyadic intervals)**:
for any `δ ∈ (0, 1/4]`, there exist `C > 0` and `H₀ ≥ 2` such that for all `H ≥ H₀`,
writing `P_H = {p prime : δ H / 2 ≤ p ≤ δ H}`, the number of additive quadruples
`(p₁, p₂, p₃, p₄) ∈ P_H⁴` with `p₁ + p₂ = p₃ + p₄` is at most `C H³ / (log H)⁴`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∃ (C : ℝ) (H₀ : ℕ), 0 < C ∧ 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      let P_H : Finset ℕ :=
        (Finset.Icc (Nat.ceil (δ * (H : ℝ) / 2)) (Nat.floor (δ * (H : ℝ)))).filter Nat.Prime
      (((P_H ×ˢ (P_H ×ˢ (P_H ×ˢ P_H))).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℝ) ≤
        C * (H : ℝ) ^ 3 / Real.log (H : ℝ) ^ 4

/- ### Main Reduction Theorem -/

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1.H3 := by
  intro hRecip hEnergy δ hδ_pos hδ_le
  obtain ⟨H₀₁, hH₀₁_ge2, hRecip_δ⟩ := hRecip δ hδ_pos hδ_le
  obtain ⟨C, H₀₂, hC_pos, hH₀₂_ge2, hEnergy_δ⟩ := hEnergy δ hδ_pos hδ_le
  refine ⟨16 * C / δ ^ 4, max H₀₁ H₀₂, by positivity, le_trans hH₀₁_ge2 (le_max_left _ _), ?_⟩
  intro H hH
  have hH₁ : H₀₁ ≤ H := le_trans (le_max_left _ _) hH
  have hH₂ : H₀₂ ≤ H := le_trans (le_max_right _ _) hH
  have hH_ge2 : 2 ≤ H := le_trans hH₀₁_ge2 hH₁
  have hH_pos : 0 < H := by omega
  have hH_r_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hlogH_pos : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  obtain ⟨hP_lb, hP_ub⟩ := hRecip_δ H hH₁
  have hE := hEnergy_δ H hH₂
  refine ⟨hP_lb, hP_ub, ?_⟩
  let P_H : Finset ℕ :=
    (Finset.Icc (Nat.ceil (δ * (H : ℝ) / 2)) (Nat.floor (δ * (H : ℝ)))).filter Nat.Prime
  have hp_ub : ∀ p ∈ P_H, 4 * p ≤ H := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_le_dH : (p : ℝ) ≤ δ * (H : ℝ) :=
      (by exact_mod_cast hpI.2 : (p : ℝ) ≤ (Nat.floor (δ * (H : ℝ)) : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h4p : (4 * p : ℝ) ≤ (H : ℝ) := by push_cast; nlinarith
    exact_mod_cast h4p
  have hp_inv : ∀ p ∈ P_H, (1 : ℝ) / (p : ℝ) ≤ 2 / (δ * (H : ℝ)) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hlb : δ * (H : ℝ) / 2 ≤ (p : ℝ) :=
      (Nat.le_ceil (δ * (H : ℝ) / 2)).trans (by exact_mod_cast hpI.1)
    have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / (δ * (H : ℝ) / 2) :=
      one_div_le_one_div_of_le (by positivity) hlb
    have h2 : (1 : ℝ) / (δ * (H : ℝ) / 2) = 2 / (δ * (H : ℝ)) := by
      field_simp [hδ_pos.ne', hH_r_pos.ne']
    linarith
  rw [l4_parseval_identity hH_pos P_H hp_ub]
  let Q_eq : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (P_H ×ˢ (P_H ×ˢ (P_H ×ˢ P_H))).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)
  have hsum_le :
      ∑ q ∈ Q_eq, ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
        (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ)) ≤
      (Q_eq.card : ℝ) * (16 / (δ ^ 4 * (H : ℝ) ^ 4)) := by
    calc ∑ q ∈ Q_eq, ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
          (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
        ≤ ∑ _q ∈ Q_eq, (16 / (δ ^ 4 * (H : ℝ) ^ 4)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' : q.1 ∈ P_H ∧ q.2.1 ∈ P_H ∧ q.2.2.1 ∈ P_H ∧ q.2.2.2 ∈ P_H := by
            simpa only [Finset.mem_product] using (Finset.mem_filter.mp hq).1
          have h1 := hp_inv _ hq'.1
          have h2 := hp_inv _ hq'.2.1
          have h3 := hp_inv _ hq'.2.2.1
          have h4 := hp_inv _ hq'.2.2.2
          calc ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
                (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
              ≤ (2 / (δ * (H : ℝ))) * (2 / (δ * (H : ℝ))) *
                (2 / (δ * (H : ℝ))) * (2 / (δ * (H : ℝ))) := by gcongr
            _ = 16 / (δ ^ 4 * (H : ℝ) ^ 4) := by ring
      _ = (Q_eq.card : ℝ) * (16 / (δ ^ 4 * (H : ℝ) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (H : ℝ) * ∑ q ∈ Q_eq, ((1 : ℝ) / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) *
        (1 / (q.2.2.1 : ℝ)) * (1 / (q.2.2.2 : ℝ))
      ≤ (H : ℝ) * ((Q_eq.card : ℝ) * (16 / (δ ^ 4 * (H : ℝ) ^ 4))) := by gcongr
    _ ≤ (H : ℝ) * ((C * (H : ℝ) ^ 3 / Real.log (H : ℝ) ^ 4) * (16 / (δ ^ 4 * (H : ℝ) ^ 4))) := by
        gcongr
    _ = (16 * C / δ ^ 4) / Real.log (H : ℝ) ^ 4 := by
        field_simp [hH_r_pos.ne', hδ_pos.ne', hlogH_pos.ne']

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1
