import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2
import Mathlib

/-!
# Gowers U^3 generalized von Neumann and directional Fourier reduction for 4-APs in ZMod p

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1` (the `O(p / (log p)^5)` bound for
4-AP-free subsets of `ZMod p`) to:
- `H1`: Gowers's additive-energy lemma extracting `≥ η^4 p^3` additive quadruples of the
  frequency graph `{(h, ξ(h))}` from directional Fourier bias `∑_h |ĝ_h(ξ(h))|^2 ≥ η p^3`.
- `H2`: The quadratic inverse / density-increment bound from high additive energy of derivative
  frequencies of a 4-AP-free set `E ⊆ ZMod p` to `|E| ≤ C p / (log p)^5`.

Inside `main`, we prove unconditionally from scratch:
1. 3-fold Cauchy-Schwarz generalized von Neumann theorem over `ZMod p` for 4 distinct linear forms.
2. Telescoping of 4-AP counts giving `G_3(1_E - α) ≥ p^4 (α^4 / 6)^8` whenever `2 ≤ α^3 p`.
3. Discrete Fourier orthogonality, Parseval (`L^2`), and the `U^2` fourth-moment identity (`L^4`)
   on `ZMod p`, yielding a frequency map `ξ : ZMod p → ZMod p` with
   `∑_h |∑_x f(x) f(x + h) e_p(x ξ(h))|^2 ≥ p^3 (α^4 / 6)^8`.
4. Asymptotic discharge of `2 ≤ α^3 p` whenever `|E| > p / (log p)^5` for large primes `p`.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1
-- Credit: @jessecandido

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1

open Filter Real

/-- Gowers's additive-energy extraction: directional Fourier bias for the multiplicative
derivatives of a 1-bounded function implies at least `η^4 p^3` additive quadruples in the
frequency graph `{(h, ξ(h))}`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (p : ℝ) ^ 3 * η ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    (p : ℝ) ^ 3 * η ^ 4 ≤
      (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)

/-- From directional Fourier bias and high additive energy of the derivative frequency graph of a
4-AP-free set `E ⊆ ZMod p` to the `O(p / (log p)^5)` density bound. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 32 ≤
          (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

lemma cs_bounded {ι : Type*} [Fintype ι] (g A : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    (∑ i : ι, g i * A i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (A i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) g A
  have hgle : ∑ i : ι, (g i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, (g i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : |g i| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
        simpa [sq_abs] using h1
      _ = (Fintype.card ι : ℝ) := by simp
  exact hcs.trans (mul_le_mul_of_nonneg_right hgle (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma sum_sq_eq_sum_shift {p : ℕ} [NeZero p] (φ : ZMod p → ℝ) :
    (∑ d : ZMod p, φ d) ^ 2 = ∑ h : ZMod p, ∑ d : ZMod p, φ d * φ (d + h) := by
  rw [sq, Finset.sum_mul_sum]
  have h1 : ∑ d : ZMod p, ∑ d' : ZMod p, φ d * φ d' =
      ∑ d : ZMod p, ∑ h : ZMod p, φ d * φ (d + h) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun _ => rfl)).symm
  rw [h1, Finset.sum_comm]

lemma u3_gen_von_neumann {p : ℕ} [Fact p.Prime] {c0 c1 c2 c3 : ZMod p}
    (h03 : c3 - c0 ≠ 0) (h13 : c3 - c1 ≠ 0) (h23 : c3 - c2 ≠ 0)
    (f0 f1 f2 f3 : ZMod p → ℝ)
    (hf0 : ∀ x, |f0 x| ≤ 1) (hf1 : ∀ x, |f1 x| ≤ 1) (hf2 : ∀ x, |f2 x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      f0 (x + c0 * d) * f1 (x + c1 * d) * f2 (x + c2 * d) * f3 (x + c3 * d)) ^ 8 ≤
    (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f3 x * f3 (x + h₁) * f3 (x + h₂) * f3 (x + h₁ + h₂) *
        f3 (x + h₃) * f3 (x + h₁ + h₃) * f3 (x + h₂ + h₃) * f3 (x + h₁ + h₂ + h₃) := by
  let d10 : ZMod p := c1 - c0
  let d20 : ZMod p := c2 - c0
  let d30 : ZMod p := c3 - c0
  let d21 : ZMod p := c2 - c1
  let d31 : ZMod p := c3 - c1
  let d32 : ZMod p := c3 - c2
  let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f0 (x + c0 * d) * f1 (x + c1 * d) * f2 (x + c2 * d) * f3 (x + c3 * d)
  have hS_rew : S = ∑ y : ZMod p, f0 y *
      ∑ d : ZMod p, f1 (y + d10 * d) * f2 (y + d20 * d) * f3 (y + d30 * d) := by
    dsimp only [S]
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ x : ZMod p, f0 (x + c0 * d) * f1 (x + c1 * d) * f2 (x + c2 * d) * f3 (x + c3 * d)) =
        ∑ y : ZMod p, f0 y * (f1 (y + d10 * d) * f2 (y + d20 * d) * f3 (y + d30 * d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c0 * d)) _ _ (fun x => ?_)
      simp only [Equiv.coe_addRight, d10, d20, d30]
      have e1 : x + c0 * d + (c1 - c0) * d = x + c1 * d := by ring
      have e2 : x + c0 * d + (c2 - c0) * d = x + c2 * d := by ring
      have e3 : x + c0 * d + (c3 - c0) * d = x + c3 * d := by ring
      rw [e1, e2, e3]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => (Finset.mul_sum _ _ _).symm)
  have hstep1 : S ^ 2 ≤ (p : ℝ) * ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
      (f1 (y + d10 * d) * f1 (y + d10 * (d + h₁))) *
      (f2 (y + d20 * d) * f2 (y + d20 * (d + h₁))) *
      (f3 (y + d30 * d) * f3 (y + d30 * (d + h₁))) := by
    rw [hS_rew]
    have hcs := cs_bounded f0 (fun y => ∑ d : ZMod p,
      f1 (y + d10 * d) * f2 (y + d20 * d) * f3 (y + d30 * d)) hf0
    rw [ZMod.card] at hcs
    have hexp : ∑ y : ZMod p, (∑ d : ZMod p,
        f1 (y + d10 * d) * f2 (y + d20 * d) * f3 (y + d30 * d)) ^ 2 =
      ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        (f1 (y + d10 * d) * f1 (y + d10 * (d + h₁))) *
        (f2 (y + d20 * d) * f2 (y + d20 * (d + h₁))) *
        (f3 (y + d30 * d) * f3 (y + d30 * (d + h₁))) := by
      simp_rw [sum_sq_eq_sum_shift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun y _ =>
        Finset.sum_congr rfl (fun d _ => by ring)))
    rw [hexp] at hcs
    exact hcs
  let g1 : ZMod p × ZMod p → ℝ := fun q => f1 q.2 * f1 (q.2 + d10 * q.1)
  let g2 : ZMod p → ZMod p → ℝ := fun h₁ z => f2 z * f2 (z + d20 * h₁)
  let g3 : ZMod p → ZMod p → ℝ := fun h₁ z => f3 z * f3 (z + d30 * h₁)
  have hg1_bd : ∀ q, |g1 q| ≤ 1 := by
    intro q
    dsimp only [g1]
    rw [abs_mul]
    nlinarith [hf1 q.2, hf1 (q.2 + d10 * q.1), abs_nonneg (f1 q.2), abs_nonneg (f1 (q.2 + d10 * q.1))]
  have h1_rew : ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
      (f1 (y + d10 * d) * f1 (y + d10 * (d + h₁))) *
      (f2 (y + d20 * d) * f2 (y + d20 * (d + h₁))) *
      (f3 (y + d30 * d) * f3 (y + d30 * (d + h₁))) =
      ∑ q : ZMod p × ZMod p, g1 q *
        ∑ d : ZMod p, g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun h₁ _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ y : ZMod p, (f1 (y + d10 * d) * f1 (y + d10 * (d + h₁))) *
          (f2 (y + d20 * d) * f2 (y + d20 * (d + h₁))) *
          (f3 (y + d30 * d) * f3 (y + d30 * (d + h₁)))) =
        ∑ y' : ZMod p, g1 (h₁, y') * (g2 h₁ (y' + d21 * d) * g3 h₁ (y' + d31 * d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (d10 * d)) _ _ (fun y => ?_)
      simp only [Equiv.coe_addRight, g1, g2, g3, d10, d20, d30, d21, d31]
      have e1 : y + (c1 - c0) * d + (c1 - c0) * h₁ = y + (c1 - c0) * (d + h₁) := by ring
      have e2 : y + (c1 - c0) * d + (c2 - c1) * d = y + (c2 - c0) * d := by ring
      have e3 : y + (c2 - c0) * d + (c2 - c0) * h₁ = y + (c2 - c0) * (d + h₁) := by ring
      have e4 : y + (c1 - c0) * d + (c3 - c1) * d = y + (c3 - c0) * d := by ring
      have e5 : y + (c3 - c0) * d + (c3 - c0) * h₁ = y + (c3 - c0) * (d + h₁) := by ring
      rw [e1, e2, e3, e4, e5]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y' _ => (Finset.mul_sum _ _ _).symm)
  have hstep2 : S ^ 4 ≤ (p : ℝ) ^ 4 *
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y' : ZMod p, ∑ d : ZMod p,
        (g2 h₁ (y' + d21 * d) * g2 h₁ (y' + d21 * (d + h₂))) *
        (g3 h₁ (y' + d31 * d) * g3 h₁ (y' + d31 * (d + h₂))) := by
    have hsq1 : S ^ 4 ≤ ((p : ℝ) * ∑ q : ZMod p × ZMod p, g1 q *
        ∑ d : ZMod p, g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d)) ^ 2 := by
      have h1' : S ^ 2 ≤ (p : ℝ) * ∑ q : ZMod p × ZMod p, g1 q *
          ∑ d : ZMod p, g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d) := by
        simpa only [h1_rew] using hstep1
      calc
        S ^ 4 = (S ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg S) h1' 2
    have hcs := cs_bounded g1 (fun q => ∑ d : ZMod p,
      g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d)) hg1_bd
    have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      simp [ZMod.card, sq]
    rw [hcard] at hcs
    have hexp : ∑ q : ZMod p × ZMod p, (∑ d : ZMod p,
        g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d)) ^ 2 =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y' : ZMod p, ∑ d : ZMod p,
        (g2 h₁ (y' + d21 * d) * g2 h₁ (y' + d21 * (d + h₂))) *
        (g3 h₁ (y' + d31 * d) * g3 h₁ (y' + d31 * (d + h₂))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      simp_rw [sum_sq_eq_sum_shift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun y' _ =>
        Finset.sum_congr rfl (fun d _ => by ring)))
    rw [mul_pow] at hsq1
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (p : ℝ))
    rw [hexp] at hmul
    calc
      S ^ 4 ≤ (p : ℝ) ^ 2 * (∑ q : ZMod p × ZMod p, g1 q *
          ∑ d : ZMod p, g2 q.1 (q.2 + d21 * d) * g3 q.1 (q.2 + d31 * d)) ^ 2 := hsq1
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 *
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y' : ZMod p, ∑ d : ZMod p,
            (g2 h₁ (y' + d21 * d) * g2 h₁ (y' + d21 * (d + h₂))) *
            (g3 h₁ (y' + d31 * d) * g3 h₁ (y' + d31 * (d + h₂)))) := hmul
      _ = _ := by ring
  let u2 : (ZMod p × ZMod p) × ZMod p → ℝ :=
    fun t => g2 t.1.1 t.2 * g2 t.1.1 (t.2 + d21 * t.1.2)
  let u3 : ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ z => g3 h₁ z * g3 h₁ (z + d31 * h₂)
  have hu2_bd : ∀ t, |u2 t| ≤ 1 := by
    intro t
    dsimp only [u2, g2]
    have hg2 : ∀ z, |f2 z * f2 (z + d20 * t.1.1)| ≤ 1 := by
      intro z
      rw [abs_mul]
      nlinarith [hf2 z, hf2 (z + d20 * t.1.1), abs_nonneg (f2 z), abs_nonneg (f2 (z + d20 * t.1.1))]
    rw [abs_mul]
    nlinarith [hg2 t.2, hg2 (t.2 + d21 * t.1.2), abs_nonneg (f2 t.2 * f2 (t.2 + d20 * t.1.1)),
      abs_nonneg (f2 (t.2 + d21 * t.1.2) * f2 (t.2 + d21 * t.1.2 + d20 * t.1.1))]
  have h2_rew : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y' : ZMod p, ∑ d : ZMod p,
      (g2 h₁ (y' + d21 * d) * g2 h₁ (y' + d21 * (d + h₂))) *
      (g3 h₁ (y' + d31 * d) * g3 h₁ (y' + d31 * (d + h₂))) =
      ∑ t : (ZMod p × ZMod p) × ZMod p, u2 t *
        ∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ y' : ZMod p, (g2 h₁ (y' + d21 * d) * g2 h₁ (y' + d21 * (d + h₂))) *
          (g3 h₁ (y' + d31 * d) * g3 h₁ (y' + d31 * (d + h₂)))) =
        ∑ y'' : ZMod p, u2 ((h₁, h₂), y'') * u3 h₁ h₂ (y'' + d32 * d) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (d21 * d)) _ _ (fun y' => ?_)
      simp only [Equiv.coe_addRight, u2, u3, d21, d31, d32]
      have e1 : y' + (c2 - c1) * d + (c2 - c1) * h₂ = y' + (c2 - c1) * (d + h₂) := by ring
      have e2 : y' + (c2 - c1) * d + (c3 - c2) * d = y' + (c3 - c1) * d := by ring
      have e3 : y' + (c3 - c1) * d + (c3 - c1) * h₂ = y' + (c3 - c1) * (d + h₂) := by ring
      rw [e1, e2, e3]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y'' _ => (Finset.mul_sum _ _ _).symm)
  have hstep3 : S ^ 8 ≤ (p : ℝ) ^ 11 *
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y'' : ZMod p, ∑ d : ZMod p,
        u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃)) := by
    have hsq2 : S ^ 8 ≤ ((p : ℝ) ^ 4 * ∑ t : (ZMod p × ZMod p) × ZMod p, u2 t *
        ∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d)) ^ 2 := by
      have h2' : S ^ 4 ≤ (p : ℝ) ^ 4 * ∑ t : (ZMod p × ZMod p) × ZMod p, u2 t *
          ∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d) := by
        simpa only [h2_rew] using hstep2
      have hS4_nn : 0 ≤ S ^ 4 := by positivity
      calc
        S ^ 8 = (S ^ 4) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ hS4_nn h2' 2
    have hcs := cs_bounded u2 (fun t => ∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d)) hu2_bd
    have hcard : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
      simp [ZMod.card]; ring
    rw [hcard] at hcs
    have hexp : ∑ t : (ZMod p × ZMod p) × ZMod p, (∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d)) ^ 2 =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y'' : ZMod p, ∑ d : ZMod p,
        u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
      simp_rw [sum_sq_eq_sum_shift]
      rw [Finset.sum_comm]
    rw [mul_pow] at hsq2
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ 4) ^ 2)
    rw [hexp] at hmul
    calc
      S ^ 8 ≤ ((p : ℝ) ^ 4) ^ 2 * (∑ t : (ZMod p × ZMod p) × ZMod p, u2 t *
          ∑ d : ZMod p, u3 t.1.1 t.1.2 (t.2 + d32 * d)) ^ 2 := hsq2
      _ ≤ ((p : ℝ) ^ 4) ^ 2 * ((p : ℝ) ^ 3 *
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y'' : ZMod p, ∑ d : ZMod p,
            u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃))) := hmul
      _ = _ := by ring
  have hfinal_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y'' : ZMod p, ∑ d : ZMod p,
      u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃)) =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f3 x * f3 (x + h₁) * f3 (x + h₂) * f3 (x + h₁ + h₂) *
        f3 (x + h₃) * f3 (x + h₁ + h₃) * f3 (x + h₂ + h₃) * f3 (x + h₁ + h₂ + h₃) := by
    have helim : ∀ h₁ h₂ h₃ : ZMod p,
        (∑ y'' : ZMod p, ∑ d : ZMod p, u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃))) =
        (p : ℝ) * ∑ x : ZMod p, u3 h₁ h₂ x * u3 h₁ h₂ (x + d32 * h₃) := by
      intro h₁ h₂ h₃
      rw [Finset.sum_comm]
      have hconst : ∀ d : ZMod p,
          (∑ y'' : ZMod p, u3 h₁ h₂ (y'' + d32 * d) * u3 h₁ h₂ (y'' + d32 * (d + h₃))) =
          ∑ x : ZMod p, u3 h₁ h₂ x * u3 h₁ h₂ (x + d32 * h₃) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (d32 * d)) _ _ (fun y'' => ?_)
        simp only [Equiv.coe_addRight]
        have e : y'' + d32 * d + d32 * h₃ = y'' + d32 * (d + h₃) := by ring
        rw [e]
      simp_rw [hconst]
      simp [ZMod.card]
    simp_rw [helim, ← Finset.mul_sum]
    congr 1
    have hrescale :
        (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          u3 h₁ h₂ x * u3 h₁ h₂ (x + d32 * h₃)) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          f3 x * f3 (x + h₁) * f3 (x + h₂) * f3 (x + h₁ + h₂) *
          f3 (x + h₃) * f3 (x + h₁ + h₃) * f3 (x + h₂ + h₃) * f3 (x + h₁ + h₂ + h₃) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ d30 h03) _ _ (fun h₁ => ?_)
      refine Fintype.sum_equiv (Equiv.mulLeft₀ d31 h13) _ _ (fun h₂ => ?_)
      refine Fintype.sum_equiv (Equiv.mulLeft₀ d32 h23) _ _ (fun h₃ => ?_)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Equiv.mulLeft₀_apply, u3, g3]
      have e1 : x + d31 * h₂ + d30 * h₁ = x + d30 * h₁ + d31 * h₂ := by ring
      have e2 : x + d32 * h₃ + d30 * h₁ = x + d30 * h₁ + d32 * h₃ := by ring
      have e3 : x + d32 * h₃ + d31 * h₂ = x + d31 * h₂ + d32 * h₃ := by ring
      have e4 : x + d31 * h₂ + d32 * h₃ + d30 * h₁ = x + d30 * h₁ + d31 * h₂ + d32 * h₃ := by ring
      rw [e1, e2, e3, e4]
      ring
    rw [hrescale]
    conv_lhs =>
      arg 2; ext h₁
      arg 2; ext h₂
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext h₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hfinal_eq] at hstep3
  have hpow : (p : ℝ) ^ 11 * ((p : ℝ) *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f3 x * f3 (x + h₁) * f3 (x + h₂) * f3 (x + h₁ + h₂) *
        f3 (x + h₃) * f3 (x + h₁ + h₃) * f3 (x + h₂ + h₃) * f3 (x + h₁ + h₂ + h₃)) =
      (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f3 x * f3 (x + h₁) * f3 (x + h₂) * f3 (x + h₁ + h₂) *
        f3 (x + h₃) * f3 (x + h₁ + h₃) * f3 (x + h₂ + h₃) * f3 (x + h₁ + h₂ + h₃) := by ring
  linarith

lemma four_ap_free_u3_lower {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)
    (hbig : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ)) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 6) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
    have h1 : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at h1
    exact_mod_cast h1
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le
  let ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  have hind_bd : ∀ x, |ind x| ≤ 1 := by
    intro x; dsimp [ind]; split_ifs <;> norm_num
  have hα_bd : ∀ _x : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα0]; exact hα1
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = (E.card : ℝ) := by
    have hzero : ∀ x d : ZMod p, d ≠ 0 →
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = 0 := by
      intro x d hd
      by_contra hne
      dsimp [ind] at hne
      have h0 : x ∈ E := by by_contra hm; simp [hm] at hne
      have h1 : x + d ∈ E := by by_contra hm; simp [hm] at hne
      have h2 : x + 2 * d ∈ E := by by_contra hm; simp [hm] at hne
      have h3 : x + 3 * d ∈ E := by by_contra hm; simp [hm] at hne
      apply hfree
      refine ⟨x, d, hd, ?_⟩
      intro i hi
      interval_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    have hinner : ∀ x : ZMod p,
        (∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [mul_zero, add_zero]; dsimp [ind]; split_ifs <;> norm_num
      · intro d _ hd; exact hzero x d hd
      · intro h; exact absurd (Finset.mem_univ 0) h
    simp_rw [hinner]
    simp [ind]
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    dsimp [f]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, ZMod.card, α]
    field_simp [hp_pos.ne']
    ring
  let T1 : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    ind (x + (0 : ZMod p) * d) * (fun _ => α) (x + (2 : ZMod p) * d) *
      (fun _ => α) (x + (3 : ZMod p) * d) * f (x + (1 : ZMod p) * d)
  let T2 : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    ind (x + (0 : ZMod p) * d) * ind (x + (1 : ZMod p) * d) *
      (fun _ => α) (x + (3 : ZMod p) * d) * f (x + (2 : ZMod p) * d)
  let T3 : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    ind (x + (0 : ZMod p) * d) * ind (x + (1 : ZMod p) * d) *
      ind (x + (2 : ZMod p) * d) * f (x + (3 : ZMod p) * d)
  have htelesc : (E.card : ℝ) - (p : ℝ) ^ 2 * α ^ 4 = T1 + T2 + T3 := by
    have hT0 : ∑ x : ZMod p, ∑ d : ZMod p, f x * α ^ 3 = 0 := by
      simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [← Finset.mul_sum, hsum_f]
      ring
    have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 4 = (p : ℝ) ^ 2 * α ^ 4 := by
      simp [ZMod.card, sq, mul_assoc]
    rw [← hcount, ← hconst]
    have hsub :
        (∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 4) =
        (∑ x : ZMod p, ∑ d : ZMod p, f x * α ^ 3) + T1 + T2 + T3 := by
      dsimp only [T1, T2, T3]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => ?_))
      simp only [zero_mul, add_zero, one_mul]
      dsimp only [f, ind]
      ring
    linarith
  have hhalf : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ |T1| + |T2| + |T3| := by
    have hEp : (E.card : ℝ) = α * (p : ℝ) := by
      dsimp [α]; field_simp [hp_pos.ne']
    have hle_half : (E.card : ℝ) ≤ (p : ℝ) ^ 2 * α ^ 4 / 2 := by
      rw [hEp]
      have h1 : 2 * (α * (p : ℝ)) ≤ (α ^ 3 * (p : ℝ)) * (α * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hbig (mul_nonneg hα0 hp_pos.le)
      nlinarith
    have hneg : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ -(T1 + T2 + T3) := by linarith
    have habs : -(T1 + T2 + T3) ≤ |T1| + |T2| + |T3| := by
      linarith [neg_le_abs T1, neg_le_abs T2, neg_le_abs T3]
    exact hneg.trans habs
  have hne : ∀ a b : ℕ, a < 4 → b < 4 → a ≠ b → ((a : ZMod p) - (b : ZMod p)) ≠ 0 := by
    intro a b ha hb hab heq
    have heq' : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp heq
    have hv := congrArg ZMod.val heq'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hab hv
  have hT1_le : T1 ^ 8 ≤ (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
    u3_gen_von_neumann (c0 := 0) (c1 := 2) (c2 := 3) (c3 := 1)
      (by simp)
      (by simpa using hne 1 2 (by omega) (by omega) (by omega))
      (by simpa using hne 1 3 (by omega) (by omega) (by omega))
      ind (fun _ => α) (fun _ => α) f hind_bd hα_bd hα_bd
  have hT2_le : T2 ^ 8 ≤ (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
    u3_gen_von_neumann (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 2)
      (by simpa using hne 2 0 (by omega) (by omega) (by omega))
      (by simpa using hne 2 1 (by omega) (by omega) (by omega))
      (by simpa using hne 2 3 (by omega) (by omega) (by omega))
      ind ind (fun _ => α) f hind_bd hind_bd hα_bd
  have hT3_le : T3 ^ 8 ≤ (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
    u3_gen_von_neumann (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 3)
      (by simpa using hne 3 0 (by omega) (by omega) (by omega))
      (by simpa using hne 3 1 (by omega) (by omega) (by omega))
      (by simpa using hne 3 2 (by omega) (by omega) (by omega))
      ind ind ind f hind_bd hind_bd hind_bd
  have hpow_max : ((p : ℝ) ^ 2 * (α ^ 4 / 6)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    have hnn : 0 ≤ (p : ℝ) ^ 2 * (α ^ 4 / 6) := by positivity
    by_cases h1 : (p : ℝ) ^ 2 * (α ^ 4 / 6) ≤ |T1|
    · have hp1 : ((p : ℝ) ^ 2 * (α ^ 4 / 6)) ^ 8 ≤ |T1| ^ 8 := pow_le_pow_left₀ hnn h1 8
      have hev : |T1| ^ 8 = T1 ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
      linarith
    · by_cases h2 : (p : ℝ) ^ 2 * (α ^ 4 / 6) ≤ |T2|
      · have hp2 : ((p : ℝ) ^ 2 * (α ^ 4 / 6)) ^ 8 ≤ |T2| ^ 8 := pow_le_pow_left₀ hnn h2 8
        have hev : |T2| ^ 8 = T2 ^ 8 := by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
        linarith
      · have h3 : (p : ℝ) ^ 2 * (α ^ 4 / 6) ≤ |T3| := by linarith
        have hp3 : ((p : ℝ) ^ 2 * (α ^ 4 / 6)) ^ 8 ≤ |T3| ^ 8 := pow_le_pow_left₀ hnn h3 8
        have hev : |T3| ^ 8 = T3 ^ 8 := by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
        linarith
  have hmul_cancel : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 6) ^ 8) ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    have heq : ((p : ℝ) ^ 2 * (α ^ 4 / 6)) ^ 8 = (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 6) ^ 8) := by
      ring
    linarith
  exact le_of_mul_le_mul_left hmul_cancel (pow_pos hp_pos 12)

lemma char_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← Complex.exp_add]
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hcast : ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) = (p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ) := by
    rw [hval]
    exact_mod_cast hdiv.symm
  have hdiff : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)
          = 2 * Real.pi * Complex.I * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (p : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * ((p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ)) / (p : ℂ) := by
          rw [hcast]
      _ = 2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hp_ne]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma char_conj {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    rw [← char_add, add_neg_cancel, ZMod.val_zero]
    simp
  have hnorm : Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) = 1 := by
    rw [← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
        -(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) := by
      have hreal : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
          (((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hreal, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hnorm.trans h1.symm)

lemma char_orth {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((t * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
    if t = 0 then (p : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp [ZMod.val_zero, ZMod.card]
  · have hshift :
        Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) *
        ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((t * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
        ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((t * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ ξ : ZMod p,
          Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((t * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((t * (ξ + 1)).val : ℕ) : ℂ) / (p : ℂ)) := by
        intro ξ
        rw [← char_add]
        congr 5
        ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hne1 : Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
        have h1 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        exact mul_ne_zero h1 Complex.I_ne_zero
      have hratio : ((t.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          2 * Real.pi * Complex.I * (((t.val : ℕ) : ℂ) / (p : ℂ))
              = 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hreal : (t.val : ℝ) / (p : ℝ) = (n : ℝ) := by
        have hcast : (((t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
          push_cast
          exact hratio
        exact Complex.ofReal_injective hcast
      have htn : (t.val : ℝ) = (n : ℝ) * (p : ℝ) := (div_eq_iff hp_pos.ne').mp hreal
      have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun hz => ht ((ZMod.val_eq_zero t).mp hz))
      have ht_lt : t.val < p := ZMod.val_lt t
      have h0lt : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (t.val : ℝ) by exact_mod_cast ht_pos]
      have hlt1 : (n : ℝ) < 1 := by nlinarith [show (t.val : ℝ) < (p : ℝ) by exact_mod_cast ht_lt]
      have hn_pos : 1 ≤ n := by
        have : (0 : ℤ) < n := by exact_mod_cast h0lt
        omega
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hmul0 : (Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) - 1) *
        ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((t * ξ).val : ℕ) : ℂ) / (p : ℂ)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  let e : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  let gh : ZMod p → ℂ := fun ξ => ∑ x : ZMod p, (g x : ℂ) * e (x * ξ)
  have hgh_conj : ∀ ξ, starRingEnd ℂ (gh ξ) = ∑ x : ZMod p, (g x : ℂ) * e (-(x * ξ)) := by
    intro ξ
    dsimp only [gh]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_mul, Complex.conj_ofReal, char_conj]
  have hnorm_sq : ∀ ξ, ((‖gh ξ‖ ^ 2 : ℝ) : ℂ) = gh ξ * starRingEnd ℂ (gh ξ) := by
    intro ξ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hL2_C : ∑ ξ : ZMod p, ((‖gh ξ‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) * ∑ x : ZMod p, ((g x ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm_sq, hgh_conj]
    have hexp : ∀ ξ : ZMod p,
        gh ξ * ∑ y : ZMod p, (g y : ℂ) * e (-(y * ξ)) =
        ∑ x : ZMod p, ∑ y : ZMod p, ((g x * g y : ℝ) : ℂ) * e ((x - y) * ξ) := by
      intro ξ
      dsimp only [gh]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      have h1 : e (x * ξ) * e (-(y * ξ)) = e ((x - y) * ξ) := by
        rw [← char_add]
        congr 1; ring
      push_cast
      calc
        (g x : ℂ) * e (x * ξ) * ((g y : ℂ) * e (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (e (x * ξ) * e (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * e ((x - y) * ξ) := by rw [h1]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    have hinner : ∀ x y : ZMod p,
        ∑ ξ : ZMod p, ((g x * g y : ℝ) : ℂ) * e ((x - y) * ξ) =
        ((g x * g y : ℝ) : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
      intro x y
      rw [← Finset.mul_sum]
      exact congrArg (((g x * g y : ℝ) : ℂ) * ·) (char_orth (x - y))
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single x]
    · simp [sq, mul_comm]
    · intro y _ hy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hL2 : ∑ ξ : ZMod p, ‖gh ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hL2_C
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re, Complex.mul_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    rw [hre]
    have hgle : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          have h1 : |g x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
          simpa [sq_abs] using h1
        _ = (p : ℝ) := by simp [ZMod.card]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  have hL4_C : ∑ ξ : ZMod p, ((‖gh ξ‖ ^ 4 : ℝ) : ℂ) =
      (p : ℂ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ((g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) : ℝ) : ℂ) := by
    have h4 : ∀ ξ : ZMod p, ((‖gh ξ‖ ^ 4 : ℝ) : ℂ) =
        ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
          ((g a * g b * g c * g d : ℝ) : ℂ) * e ((a + d - b - c) * ξ) := by
      intro ξ
      have hsq : ((‖gh ξ‖ ^ 4 : ℝ) : ℂ) =
          (gh ξ * starRingEnd ℂ (gh ξ)) * (gh ξ * starRingEnd ℂ (gh ξ)) := by
        rw [← hnorm_sq, ← Complex.ofReal_mul]
        congr 1; ring
      rw [hsq, hgh_conj]
      dsimp only [gh]
      rw [Finset.sum_mul_sum]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      have hchar : e (a * ξ) * e (-(b * ξ)) * (e (d * ξ) * e (-(c * ξ))) =
          e ((a + d - b - c) * ξ) := by
        rw [← char_add, ← char_add, ← char_add]
        congr 1; ring
      push_cast
      calc
        (g a : ℂ) * e (a * ξ) * ((g b : ℂ) * e (-(b * ξ))) *
            ((g d : ℂ) * e (d * ξ) * ((g c : ℂ) * e (-(c * ξ))))
            = (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ) *
              (e (a * ξ) * e (-(b * ξ)) * (e (d * ξ) * e (-(c * ξ)))) := by ring
        _ = (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ) * e ((a + d - b - c) * ξ) := by
            rw [hchar]
    simp_rw [h4]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
    have hinner : ∀ a b c d : ZMod p,
        ∑ ξ : ZMod p, ((g a * g b * g c * g d : ℝ) : ℂ) * e ((a + d - b - c) * ξ) =
        ((g a * g b * g c * g d : ℝ) : ℂ) * (if a + d - b - c = 0 then (p : ℂ) else 0) := by
      intro a b c d
      rw [← Finset.mul_sum]
      exact congrArg (((g a * g b * g c * g d : ℝ) : ℂ) * ·) (char_orth (a + d - b - c))
    simp_rw [hinner]
    have hcoll : ∀ a b c : ZMod p,
        (∑ d : ZMod p, ((g a * g b * g c * g d : ℝ) : ℂ) * (if a + d - b - c = 0 then (p : ℂ) else 0)) =
        (p : ℂ) * ((g a * g b * g c * g (b + c - a) : ℝ) : ℂ) := by
      intro a b c
      rw [Finset.sum_eq_single (b + c - a)]
      · simp [mul_comm]
      · intro d _ hd
        have hne : a + d - b - c ≠ 0 := by
          intro hz
          apply hd
          linear_combination hz
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcoll, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₂ => ?_)).symm
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₃ => ?_)
    simp only [Equiv.coe_addLeft]
    have e : x + h₂ + (x + h₃) - x = x + h₂ + h₃ := by ring
    rw [e]
  have hL4 : ∑ ξ : ZMod p, ‖gh ξ‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
    have hre := congrArg Complex.re hL4_C
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re, Complex.mul_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    exact hre
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖gh ξ‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbound : (p : ℝ) * ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) ≤
      (p : ℝ) * ((p : ℝ) * ‖gh ξ₀‖ ^ 2) := by
    rw [← hL4]
    calc
      ∑ ξ : ZMod p, ‖gh ξ‖ ^ 4
          = ∑ ξ : ZMod p, ‖gh ξ‖ ^ 2 * ‖gh ξ‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun ξ _ => by ring)
      _ ≤ ∑ ξ : ZMod p, ‖gh ξ₀‖ ^ 2 * ‖gh ξ‖ ^ 2 :=
            Finset.sum_le_sum (fun ξ _ =>
              mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _))
      _ = ‖gh ξ₀‖ ^ 2 * ∑ ξ : ZMod p, ‖gh ξ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖gh ξ₀‖ ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
      _ = (p : ℝ) * ((p : ℝ) * ‖gh ξ₀‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hbound hp_pos

lemma u3_le_directional_fourier {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hfor : ∀ h : ZMod p, ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        (f x * f (x + h)) * (f (x + h₂) * f (x + h₂ + h)) *
        (f (x + h₃) * f (x + h₃ + h)) * (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h
    apply u2_le_max_fourier (fun x => f x * f (x + h))
    intro x
    rw [abs_mul]
    nlinarith [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
  choose ξ hξ using hfor
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  have hswap :
      (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) *
        (f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h₁)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))))
    have e1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
    have e2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
    have e3 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
    rw [e1, e2, e3]
    ring
  rw [hswap]
  exact Finset.sum_le_sum (fun h₁ _ => hξ h₁)

lemma eventually_log_pow_15_le :
    ∀ᶠ p : ℕ in atTop, 2 * Real.log (p : ℝ) ^ 15 ≤ (p : ℝ) := by
  have hlim' : Tendsto (fun x : ℝ => Real.log x ^ 15 / x) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (15 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [Real.rpow_one]
  have hev : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ^ 15 / (p : ℝ) < (1 / 2 : ℝ) :=
    (hlim'.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with p hp hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 := (div_lt_iff₀ hp_pos).mp hp
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.H1 := by
  intro hEnergy hInv
  obtain ⟨C, hC, hev⟩ := hInv
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  filter_upwards [hev, eventually_log_pow_15_le, eventually_ge_atTop (5 : ℕ)] with p hpInv hpLog hp5
  intro hpPrime E hfree
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  by_cases hsmall : (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ 5
  · calc
      (E.card : ℝ) ≤ 1 * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by simpa using hsmall
      _ ≤ max C 1 * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
        gcongr
        exact le_max_right C 1
  · have hgt : (p : ℝ) / Real.log (p : ℝ) ^ 5 < (E.card : ℝ) := lt_of_not_ge hsmall
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hα_gt : 1 / Real.log (p : ℝ) ^ 5 < α := by
      dsimp [α]
      rw [div_lt_div_iff₀ (pow_pos hlogp_pos 5) hp_pos]
      have hmul := mul_lt_mul_of_pos_right hgt (pow_pos hlogp_pos 5)
      rw [div_mul_cancel₀ _ (pow_pos hlogp_pos 5).ne'] at hmul
      linarith
    have hbig : 2 ≤ α ^ 3 * (p : ℝ) := by
      have hcube : (1 / Real.log (p : ℝ) ^ 5) ^ 3 ≤ α ^ 3 :=
        pow_le_pow_left₀ (by positivity) hα_gt.le 3
      have hpow15 : (1 / Real.log (p : ℝ) ^ 5) ^ 3 * (p : ℝ) = (p : ℝ) / Real.log (p : ℝ) ^ 15 := by
        ring
      have hge2 : 2 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 15 :=
        (le_div_iff₀ (pow_pos hlogp_pos 15)).mpr hpLog
      nlinarith [mul_le_mul_of_nonneg_right hcube hp_pos.le]
    have hu3 := four_ap_free_u3_lower hp5 E hfree hbig
    have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
      have h1 : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at h1
      exact_mod_cast h1
    have hα0 : 0 ≤ α := by dsimp [α]; positivity
    have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le
    have hf_bd : ∀ x, |f x| ≤ 1 := by
      intro x
      dsimp [f]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [zero_sub, abs_neg, abs_of_nonneg hα0]; exact hα1
    obtain ⟨ξ, hξ⟩ := u3_le_directional_fourier f hf_bd
    have hbias : (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8 ≤
        ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      have h1 : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8) ≤
          (p : ℝ) * ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
        have hpow : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8) = (p : ℝ) ^ 4 * (α ^ 4 / 6) ^ 8 := by ring
        linarith [hu3.trans hξ]
      exact le_of_mul_le_mul_left h1 hp_pos
    have hen := hEnergy p f ((α ^ 4 / 6) ^ 8) ξ hf_bd (by positivity) hbias
    have hpow32 : ((α ^ 4 / 6) ^ 8) ^ 4 = (α ^ 4 / 6) ^ 32 := by ring
    rw [hpow32] at hen
    have hbound := hpInv E hfree ⟨ξ, hbias, hen⟩
    calc
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := hbound
      _ ≤ max C 1 * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
        gcongr
        exact le_max_left C 1

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1
