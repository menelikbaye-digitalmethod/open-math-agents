import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1
-- Credit: @Narden91

/-!
# Unconditional Gowers U^3 control + Sanders-Green-Tao local quadratic-phase reduction for cyclic 4-AP-free sets

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H1` (the stretched-exponential
upper bound for 4-AP-free subsets of prime cyclic groups `ZMod p`) to two hypotheses:

1. `H1`: Quasipolynomial Gowers `U^3` inverse theorem on prime cyclic groups (Sanders 2012,
   Green-Tao 2008/2017): every 1-bounded function `f : ZMod p → ℝ` with `‖f‖_{U^3} ≥ δ` and
   `C₁ (log (3 / δ)) ^ K ≤ log p` exhibits quasipolynomial `L^1`-averaged correlation with local
   quadratic phases along a nonzero-step arithmetic progression of length
   `exp (log p / (C₁ (log (3 / δ)) ^ K)) ≤ L ≤ p`.
2. `H2`: Stretched-exponential 4-AP existence from quasipolynomial `L^1`-averaged local
   quadratic-phase correlation along a long progression in `ZMod p`.

Inside `section Helpers` and `main`, we prove unconditionally:
- The 2-step Cauchy-Schwarz `U^2` generalized von Neumann inequality for 3-APs on `ZMod p`.
- Gowers norm monotonicity `(U^2(f)^4)^2 ≤ p^2 * U^3(f)^8` and non-negativity of `U^3(f)^8`.
- The 3-step Cauchy-Schwarz `U^3` generalized von Neumann inequality for 4-APs on `ZMod p`
  (`p ≥ 5`), proved cleanly by reducing one step to the `U^2` generalized von Neumann bound.
- Exact 4-AP counting and 4-term multilinearity telescoping for `f = 1_A - α`, showing
  unconditionally that every 4-AP-free `A ⊆ ZMod p` (`p ≥ 5`) with `2 ≤ α ^ 3 * p` satisfies
  `p ^ 4 * (α ^ 4 / 4) ^ 8 ≤ U^3(f)^8`.
- Asymptotic verification of `2 ≤ α ^ 3 * p` and `C₁ * (log (12 / α ^ 4)) ^ K ≤ log p` at
  stretched-exponential density, plus small-prime absorption into the leading constant `C`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2

open Filter Finset Real

/-- Quasipolynomial Gowers `U^3` inverse theorem on prime cyclic groups (Sanders 2012,
Green-Tao 2008/2017): any 1-bounded real function on `ZMod p` with `U^3` norm at least `δ`
exhibits quasipolynomial `L^1`-averaged correlation with local quadratic phases along a
nonzero-step progression of length `exp (log p / (C₁ (log (3 / δ)) ^ K)) ≤ L ≤ p`. -/
def H1 : Prop :=
  ∃ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ ∧ 1 ≤ K ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        C₁ * log (3 / δ) ^ K ≤ log (p : ℝ) →
        (p : ℝ) ^ 4 * δ ^ 8 ≤
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
        ∃ (L : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ),
          q ≠ 0 ∧ exp (log (p : ℝ) / (C₁ * log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
          (p : ℝ) * (L : ℝ) * exp (-C₁ * log (3 / δ) ^ K) ≤
            ∑ a : ZMod p,
              ‖∑ j ∈ range L, (f (a + (j : ZMod p) * q) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖

/-- Stretched-exponential 4-AP existence in `ZMod p` from quasipolynomial `L^1`-averaged local
quadratic-phase correlation along a long arithmetic progression. -/
def H2 : Prop :=
  ∀ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ → 1 ≤ K →
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ (K : ℝ) * ε < 1 ∧
      ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
        let α : ℝ := (A.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
        let δ : ℝ := α ^ 4 / 4
        (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (A.card : ℝ) →
        (∃ (L : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ),
          q ≠ 0 ∧ exp (log (p : ℝ) / (C₁ * log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
          (p : ℝ) * (L : ℝ) * exp (-C₁ * log (3 / δ) ^ K) ≤
            ∑ a : ZMod p,
              ‖∑ j ∈ range L, (f (a + (j : ZMod p) * q) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A

section Helpers

private lemma zmod_natCast_ne_zero {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hnp, ZMod.val_zero] at hv
  omega

private lemma sum_sq_le_card_zmod {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
  calc
    ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      have hx := hg x
      nlinarith [sq_abs (g x), abs_nonneg (g x)]
    _ = (p : ℝ) := by simp

private lemma sum_pow_four_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (a i) ^ 4 := by
  have h1 : (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcs
  have h2 : (∑ i ∈ s, (a i) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((a i) ^ 2) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ 2)
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcs
  have hsq : ((∑ i ∈ s, a i) ^ 2) ^ 2 ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : (∑ i ∈ s, a i) ^ 4 = ((∑ i ∈ s, a i) ^ 2) ^ 2 := by ring
  have hpow4 : ∑ i ∈ s, ((a i) ^ 2) ^ 2 = ∑ i ∈ s, (a i) ^ 4 :=
    sum_congr rfl fun i _ => by ring
  rw [hpow4] at h2
  calc
    (∑ i ∈ s, a i) ^ 4 = ((∑ i ∈ s, a i) ^ 2) ^ 2 := h4
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) ^ 2 := hsq
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, (a i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, (a i) ^ 4 := by ring

/-- 2-step Cauchy-Schwarz generalized von Neumann inequality for 3-APs on `ZMod p` (`p ≥ 5`). -/
private lemma u2_gvn {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (g₀ g₁ g₂ : ZMod p → ℝ)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 4 ≤
      (p : ℝ) ^ 5 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g₂ x * g₂ (x + h₁) * g₂ (x + h₂) * g₂ (x + h₁ + h₂) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) (n := 2) (by omega) (by omega)
  have hstep1 :
      (∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2 ≤
        (p : ℝ) * ∑ z : ZMod p × ZMod p,
          (g₁ z.2 * g₁ (z.2 + z.1)) *
            ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1) := by
    have hrew :
        ∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) =
          ∑ x : ZMod p, g₀ x * ∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => by ring
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) g₀
      (fun x => ∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d))
    have hsq0 : ∑ x : ZMod p, g₀ x ^ 2 ≤ (p : ℝ) := sum_sq_le_card_zmod g₀ hg₀
    have hle1 :
        (∑ x : ZMod p, g₀ x * ∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2 ≤
          (p : ℝ) * ∑ x : ZMod p, (∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hsq0 (sum_nonneg fun _ _ => sq_nonneg _))
    have hexp :
        ∑ x : ZMod p, (∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2 =
          ∑ z : ZMod p × ZMod p,
            (g₁ z.2 * g₁ (z.2 + z.1)) *
              ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1) := by
      have hsq_in : ∀ x : ZMod p,
          (∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2 =
            ∑ d : ZMod p, ∑ h₁ : ZMod p,
              g₁ (x + d) * g₁ (x + d + h₁) *
                (g₂ (x + (2 : ZMod p) * d) * g₂ (x + (2 : ZMod p) * d + (2 : ZMod p) * h₁)) := by
        intro x
        rw [sq, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h₁ => ?_).symm
        have hL : (Equiv.addLeft d) h₁ = d + h₁ := rfl
        rw [hL]
        have h1 : x + (d + h₁) = x + d + h₁ := by ring
        have h2 : x + (2 : ZMod p) * (d + h₁) = x + (2 : ZMod p) * d + (2 : ZMod p) * h₁ := by ring
        rw [h1, h2]
        ring
      simp_rw [hsq_in]
      rw [Finset.sum_comm]
      have hshift_x : ∀ d : ZMod p,
          ∑ x : ZMod p, ∑ h₁ : ZMod p,
            g₁ (x + d) * g₁ (x + d + h₁) *
              (g₂ (x + (2 : ZMod p) * d) * g₂ (x + (2 : ZMod p) * d + (2 : ZMod p) * h₁)) =
          ∑ y : ZMod p, ∑ h₁ : ZMod p,
            g₁ y * g₁ (y + h₁) * (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
        refine sum_congr rfl fun h₁ _ => ?_
        have hR : (Equiv.addRight d) x = x + d := rfl
        rw [hR]
        have h1 : x + (2 : ZMod p) * d = (x + d) + d := by ring
        rw [h1]
      simp_rw [hshift_x]
      rw [Finset.sum_comm]
      have hswap2 : ∀ y : ZMod p,
          ∑ d : ZMod p, ∑ h₁ : ZMod p,
            g₁ y * g₁ (y + h₁) * (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) =
          ∑ h₁ : ZMod p, (g₁ y * g₁ (y + h₁)) *
            ∑ d : ZMod p, g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁) := by
        intro y
        rw [Finset.sum_comm]
        refine sum_congr rfl fun h₁ _ => (mul_sum _ _ _).symm
      simp_rw [hswap2]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    rwa [hexp] at hle1
  have hstep2 :
      (∑ z : ZMod p × ZMod p,
        (g₁ z.2 * g₁ (z.2 + z.1)) *
          ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 ≤
        (p : ℝ) ^ 3 * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
      (fun z => g₁ z.2 * g₁ (z.2 + z.1))
      (fun z => ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1))
    have hsq1 : ∑ z : ZMod p × ZMod p, (g₁ z.2 * g₁ (z.2 + z.1)) ^ 2 ≤ (p : ℝ) ^ 2 := by
      calc
        ∑ z : ZMod p × ZMod p, (g₁ z.2 * g₁ (z.2 + z.1)) ^ 2
            ≤ ∑ _z : ZMod p × ZMod p, (1 : ℝ) := by
              refine sum_le_sum fun z _ => ?_
              have ha := hg₁ z.2
              have hb := hg₁ (z.2 + z.1)
              have hab : |g₁ z.2 * g₁ (z.2 + z.1)| ≤ 1 := by
                rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
              nlinarith [sq_abs (g₁ z.2 * g₁ (z.2 + z.1)), abs_nonneg (g₁ z.2 * g₁ (z.2 + z.1))]
        _ = (p : ℝ) ^ 2 := by simp [sq]
    have hle2 :
        (∑ z : ZMod p × ZMod p,
          (g₁ z.2 * g₁ (z.2 + z.1)) *
            ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 ≤
          (p : ℝ) ^ 2 * ∑ z : ZMod p × ZMod p,
            (∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hsq1 (sum_nonneg fun _ _ => sq_nonneg _))
    have hexp2 :
        ∑ z : ZMod p × ZMod p,
          (∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 =
          (p : ℝ) * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ h₁ y : ZMod p,
          (∑ d : ZMod p, g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) ^ 2 =
            ∑ w : ZMod p, ∑ h₂ : ZMod p,
              g₂ w * g₂ (w + (2 : ZMod p) * h₁) * g₂ (w + h₂) * g₂ (w + (2 : ZMod p) * h₁ + h₂) := by
        intro h₁ y
        rw [sq, sum_mul]
        have hstep_d : ∀ d : ZMod p,
            g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁) *
              ∑ d' : ZMod p, g₂ (y + d') * g₂ (y + d' + (2 : ZMod p) * h₁) =
            ∑ h₂ : ZMod p,
              g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁) *
                g₂ (y + d + h₂) * g₂ (y + d + (2 : ZMod p) * h₁ + h₂) := by
          intro d
          rw [mul_sum]
          refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h₂ => ?_).symm
          have hL : (Equiv.addLeft d) h₂ = d + h₂ := rfl
          rw [hL]
          have e1 : y + (d + h₂) = y + d + h₂ := by ring
          have e2 : y + (d + h₂) + (2 : ZMod p) * h₁ = y + d + (2 : ZMod p) * h₁ + h₂ := by ring
          rw [e2, e1]
          ring
        simp_rw [hstep_d]
        exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [← mul_sum]
      congr 1
      have hscale :
          ∑ h₁ : ZMod p, ∑ w : ZMod p, ∑ h₂ : ZMod p,
            g₂ w * g₂ (w + (2 : ZMod p) * h₁) * g₂ (w + h₂) * g₂ (w + (2 : ZMod p) * h₁ + h₂) =
          ∑ u₁ : ZMod p, ∑ w : ZMod p, ∑ h₂ : ZMod p,
            g₂ w * g₂ (w + u₁) * g₂ (w + h₂) * g₂ (w + u₁ + h₂) :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2ne) _ _ fun _ => rfl
      rw [hscale, Finset.sum_comm]
    rw [hexp2] at hle2
    calc
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂)) := hle2
      _ = (p : ℝ) ^ 3 * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂) := by ring
  have hsq := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
  have h4 :
      (∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 4 =
        ((∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2) ^ 2 := by
    ring
  calc
    (∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 4
        = ((∑ x : ZMod p, ∑ d : ZMod p, g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d)) ^ 2) ^ 2 := h4
    _ ≤ ((p : ℝ) * ∑ z : ZMod p × ZMod p,
          (g₁ z.2 * g₁ (z.2 + z.1)) *
            ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 := hsq
    _ = (p : ℝ) ^ 2 * (∑ z : ZMod p × ZMod p,
          (g₁ z.2 * g₁ (z.2 + z.1)) *
            ∑ d : ZMod p, g₂ (z.2 + d) * g₂ (z.2 + d + (2 : ZMod p) * z.1)) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 3 * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂)) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ = (p : ℝ) ^ 5 * ∑ w : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g₂ w * g₂ (w + h₁) * g₂ (w + h₂) * g₂ (w + h₁ + h₂) := by ring

/-- Gowers norm monotonicity `(U^2(f)^4)^2 ≤ p^2 * U^3(f)^8` on `ZMod p`. -/
private lemma u2_sq_le_u3 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ^ 2 ≤
    (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  let S : ZMod p × ZMod p → ℝ := fun z =>
    ∑ x : ZMod p, f x * f (x + z.1) * f (x + z.2) * f (x + z.1 + z.2)
  have hLHS :
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) =
      ∑ z : ZMod p × ZMod p, S z := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ h₁ : ZMod p,
        ∑ h₂ : ZMod p, ∑ x : ZMod p, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) =
        ∑ x : ZMod p, ∑ h₂ : ZMod p, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) :=
      fun _ => Finset.sum_comm
    dsimp [S]
    simp_rw [h1]
    exact Finset.sum_comm
  have hRHS :
      ∑ z : ZMod p × ZMod p, (S z) ^ 2 =
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    rw [Fintype.sum_prod_type]
    have hsqS : ∀ h₁ h₂ : ZMod p,
        (S (h₁, h₂)) ^ 2 =
          ∑ x : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
      intro h₁ h₂
      dsimp [S]
      rw [sq, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun h₃ => ?_).symm
      have hL : (Equiv.addLeft x) h₃ = x + h₃ := rfl
      rw [hL]
      have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have e3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
      rw [e3, e1, e2]
      ring
    simp_rw [hsqS]
    have hswap1 : ∀ h₁ : ZMod p,
        ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    exact Finset.sum_comm
  rw [hLHS, ← hRHS]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
    (fun _ => (1 : ℝ)) S
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_mul, sq] using hcs

/-- 3-step Cauchy-Schwarz generalized von Neumann inequality for 4-APs on `ZMod p` (`p ≥ 5`),
proved by reducing one step to `u2_gvn`. -/
private lemma u3_gvn {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (g₀ g₁ g₂ g₃ : ZMod p → ℝ)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 8 ≤
    (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g₃ x * g₃ (x + h₁) * g₃ (x + h₂) * g₃ (x + h₁ + h₂) *
      g₃ (x + h₃) * g₃ (x + h₁ + h₃) * g₃ (x + h₂ + h₃) * g₃ (x + h₁ + h₂ + h₃) := by
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) (n := 3) (by omega) (by omega)
  let T : ZMod p → ℝ := fun h₁ =>
    ∑ y : ZMod p, ∑ d : ZMod p,
      (g₁ y * g₁ (y + h₁)) *
      (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) *
      (g₃ (y + (2 : ZMod p) * d) * g₃ (y + (2 : ZMod p) * d + (3 : ZMod p) * h₁))
  have hstep1 :
      (∑ x : ZMod p, ∑ d : ZMod p,
        g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 2 ≤
      (p : ℝ) * ∑ h₁ : ZMod p, T h₁ := by
    have hrew :
        ∑ x : ZMod p, ∑ d : ZMod p,
          g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d) =
        ∑ x : ZMod p, g₀ x *
          ∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => by ring
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) g₀
      (fun x => ∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d))
    have hsq0 : ∑ x : ZMod p, g₀ x ^ 2 ≤ (p : ℝ) := sum_sq_le_card_zmod g₀ hg₀
    have hle1 := hcs.trans (mul_le_mul_of_nonneg_right hsq0 (sum_nonneg fun _ _ => sq_nonneg _))
    have hexp :
        ∑ x : ZMod p,
          (∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 2 =
        ∑ h₁ : ZMod p, T h₁ := by
      have hsq_in : ∀ x : ZMod p,
          (∑ d : ZMod p, g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 2 =
          ∑ d : ZMod p, ∑ h₁ : ZMod p,
            (g₁ (x + d) * g₁ (x + d + h₁)) *
            (g₂ (x + (2 : ZMod p) * d) * g₂ (x + (2 : ZMod p) * d + (2 : ZMod p) * h₁)) *
            (g₃ (x + (3 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d + (3 : ZMod p) * h₁)) := by
        intro x
        rw [sq, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h₁ => ?_).symm
        have hL : (Equiv.addLeft d) h₁ = d + h₁ := rfl
        rw [hL]
        have e1 : x + (d + h₁) = x + d + h₁ := by ring
        have e2 : x + (2 : ZMod p) * (d + h₁) = x + (2 : ZMod p) * d + (2 : ZMod p) * h₁ := by ring
        have e3 : x + (3 : ZMod p) * (d + h₁) = x + (3 : ZMod p) * d + (3 : ZMod p) * h₁ := by ring
        rw [e1, e2, e3]
        ring
      simp_rw [hsq_in]
      rw [Finset.sum_comm]
      have hshift_x : ∀ d : ZMod p,
          ∑ x : ZMod p, ∑ h₁ : ZMod p,
            (g₁ (x + d) * g₁ (x + d + h₁)) *
            (g₂ (x + (2 : ZMod p) * d) * g₂ (x + (2 : ZMod p) * d + (2 : ZMod p) * h₁)) *
            (g₃ (x + (3 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d + (3 : ZMod p) * h₁)) =
          ∑ y : ZMod p, ∑ h₁ : ZMod p,
            (g₁ y * g₁ (y + h₁)) *
            (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) *
            (g₃ (y + (2 : ZMod p) * d) * g₃ (y + (2 : ZMod p) * d + (3 : ZMod p) * h₁)) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
        refine sum_congr rfl fun h₁ _ => ?_
        have hR : (Equiv.addRight d) x = x + d := rfl
        rw [hR]
        have e2 : x + (2 : ZMod p) * d = (x + d) + d := by ring
        have e3 : x + (3 : ZMod p) * d = (x + d) + (2 : ZMod p) * d := by ring
        rw [e2, e3]
      simp_rw [hshift_x]
      rw [Finset.sum_comm]
      have hswap : ∀ y : ZMod p,
          ∑ d : ZMod p, ∑ h₁ : ZMod p,
            (g₁ y * g₁ (y + h₁)) *
            (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) *
            (g₃ (y + (2 : ZMod p) * d) * g₃ (y + (2 : ZMod p) * d + (3 : ZMod p) * h₁)) =
          ∑ h₁ : ZMod p, ∑ d : ZMod p,
            (g₁ y * g₁ (y + h₁)) *
            (g₂ (y + d) * g₂ (y + d + (2 : ZMod p) * h₁)) *
            (g₃ (y + (2 : ZMod p) * d) * g₃ (y + (2 : ZMod p) * d + (3 : ZMod p) * h₁)) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
    rwa [hexp] at hle1
  have hT4 : ∀ h₁ : ZMod p,
      (T h₁) ^ 4 ≤ (p : ℝ) ^ 5 *
        ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (g₃ x * g₃ (x + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂) * g₃ (x + h₂ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₃) * g₃ (x + h₃ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂ + h₃) * g₃ (x + h₂ + h₃ + (3 : ZMod p) * h₁)) := by
    intro h₁
    apply u2_gvn hp5
      (fun y => g₁ y * g₁ (y + h₁))
      (fun y => g₂ y * g₂ (y + (2 : ZMod p) * h₁))
      (fun y => g₃ y * g₃ (y + (3 : ZMod p) * h₁))
    · intro y; rw [abs_mul]; exact mul_le_one₀ (hg₁ y) (abs_nonneg _) (hg₁ _)
    · intro y; rw [abs_mul]; exact mul_le_one₀ (hg₂ y) (abs_nonneg _) (hg₂ _)
  have hpow4 := pow_le_pow_left₀ (sq_nonneg _) hstep1 4
  have h8 :
      (∑ x : ZMod p, ∑ d : ZMod p,
        g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 8 =
      ((∑ x : ZMod p, ∑ d : ZMod p,
        g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 2) ^ 4 := by
    ring
  have hholder := sum_pow_four_le (univ : Finset (ZMod p)) T
  simp only [card_univ, ZMod.card] at hholder
  have hreidx :
      ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        (g₃ x * g₃ (x + (3 : ZMod p) * h₁)) *
        (g₃ (x + h₂) * g₃ (x + h₂ + (3 : ZMod p) * h₁)) *
        (g₃ (x + h₃) * g₃ (x + h₃ + (3 : ZMod p) * h₁)) *
        (g₃ (x + h₂ + h₃) * g₃ (x + h₂ + h₃ + (3 : ZMod p) * h₁)) =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g₃ x * g₃ (x + h₁) * g₃ (x + h₂) * g₃ (x + h₁ + h₂) *
        g₃ (x + h₃) * g₃ (x + h₁ + h₃) * g₃ (x + h₂ + h₃) * g₃ (x + h₁ + h₂ + h₃) := by
    have hscale :
        ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (g₃ x * g₃ (x + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂) * g₃ (x + h₂ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₃) * g₃ (x + h₃ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂ + h₃) * g₃ (x + h₂ + h₃ + (3 : ZMod p) * h₁)) =
        ∑ u₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          g₃ x * g₃ (x + u₁) * g₃ (x + h₂) * g₃ (x + u₁ + h₂) *
          g₃ (x + h₃) * g₃ (x + u₁ + h₃) * g₃ (x + h₂ + h₃) * g₃ (x + u₁ + h₂ + h₃) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (3 : ZMod p) h3ne) _ _ fun h₁ => ?_
      refine sum_congr rfl fun x _ => sum_congr rfl fun h₂ _ => sum_congr rfl fun h₃ _ => ?_
      simp only [Equiv.mulLeft₀_apply]
      have e1 : x + h₂ + (3 : ZMod p) * h₁ = x + (3 : ZMod p) * h₁ + h₂ := by ring
      have e2 : x + h₃ + (3 : ZMod p) * h₁ = x + (3 : ZMod p) * h₁ + h₃ := by ring
      have e3 : x + h₂ + h₃ + (3 : ZMod p) * h₁ = x + (3 : ZMod p) * h₁ + h₂ + h₃ := by ring
      rw [e1, e2, e3]
      ring
    rw [hscale, Finset.sum_comm]
  calc
    (∑ x : ZMod p, ∑ d : ZMod p,
        g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 8
        = ((∑ x : ZMod p, ∑ d : ZMod p,
            g₀ x * g₁ (x + d) * g₂ (x + (2 : ZMod p) * d) * g₃ (x + (3 : ZMod p) * d)) ^ 2) ^ 4 := h8
    _ ≤ ((p : ℝ) * ∑ h₁ : ZMod p, T h₁) ^ 4 := hpow4
    _ = (p : ℝ) ^ 4 * (∑ h₁ : ZMod p, T h₁) ^ 4 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * ∑ h₁ : ZMod p, (T h₁) ^ 4) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * ∑ h₁ : ZMod p, (p : ℝ) ^ 5 *
          ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            (g₃ x * g₃ (x + (3 : ZMod p) * h₁)) *
            (g₃ (x + h₂) * g₃ (x + h₂ + (3 : ZMod p) * h₁)) *
            (g₃ (x + h₃) * g₃ (x + h₃ + (3 : ZMod p) * h₁)) *
            (g₃ (x + h₂ + h₃) * g₃ (x + h₂ + h₃ + (3 : ZMod p) * h₁))) := by
        gcongr with h₁ _
        exact hT4 h₁
    _ = (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (g₃ x * g₃ (x + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂) * g₃ (x + h₂ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₃) * g₃ (x + h₃ + (3 : ZMod p) * h₁)) *
          (g₃ (x + h₂ + h₃) * g₃ (x + h₂ + h₃ + (3 : ZMod p) * h₁)) := by
        rw [← mul_sum]; ring
    _ = _ := by rw [hreidx]

/-- Unconditional Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` (`p ≥ 5`)
satisfying `2 ≤ α ^ 3 * p`. -/
private lemma u3_lower_of_apFree {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (A : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A)
    (hdense : 2 ≤ ((A.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ)) :
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 4) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let α : ℝ := (A.card : ℝ) / (p : ℝ)
  let ind : ZMod p → ℝ := fun x => if x ∈ A then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => ind x - α
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hp_pos]
    have : A.card ≤ p := by
      calc A.card ≤ (univ : Finset (ZMod p)).card := card_le_univ A
        _ = p := by simp
    exact_mod_cast this
  have hind_bd : ∀ x, |ind x| ≤ 1 := by
    intro x; dsimp [ind]; split_ifs <;> norm_num
  have hsum_ind : ∑ x : ZMod p, ind x = α * (p : ℝ) := by
    have h1 : ∑ x : ZMod p, ind x = (A.card : ℝ) := by
      simp [ind]
    rw [h1]
    dsimp [α]
    field_simp [hp_pos.ne']
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    dsimp [f]
    rw [sum_sub_distrib, hsum_ind]
    simp [mul_comm]
  have hcount :
      ∑ x : ZMod p, ∑ d : ZMod p,
        ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * ind (x + (3 : ZMod p) * d) =
      α * (p : ℝ) := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p,
          ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * ind (x + (3 : ZMod p) * d) =
        ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [mul_zero, add_zero]
        dsimp [ind]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ A := by by_contra h; simp [ind, h] at hne
        have h1 : x + d ∈ A := by by_contra h; simp [ind, h] at hne
        have h2 : x + (2 : ZMod p) * d ∈ A := by by_contra h; simp [ind, h] at hne
        have h3 : x + (3 : ZMod p) * d ∈ A := by by_contra h; simp [ind, h] at hne
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h; exact (h (mem_univ 0)).elim
    simp_rw [hinner]
    exact hsum_ind
  let L3 : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * f (x + (2 : ZMod p) * d)
  let L4 : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * f (x + (3 : ZMod p) * d)
  have htelesc : α * (p : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = α * L3 + L4 := by
    have hconst : ∑ x : ZMod p, ∑ _d : ZMod p, α ^ 4 = α ^ 4 * (p : ℝ) ^ 2 := by
      simp [sq]; ring
    rw [← hcount, ← hconst]
    have hpt : ∀ x d : ZMod p,
        ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * ind (x + (3 : ZMod p) * d) - α ^ 4 =
        f x * α ^ 3 + ind x * f (x + d) * α ^ 2 +
        α * (ind x * ind (x + d) * f (x + (2 : ZMod p) * d)) +
        ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * f (x + (3 : ZMod p) * d) := by
      intro x d; dsimp [f]; ring
    have hsub :
        (∑ x : ZMod p, ∑ d : ZMod p,
          ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * ind (x + (3 : ZMod p) * d)) -
        (∑ x : ZMod p, ∑ _d : ZMod p, α ^ 4) =
        ∑ x : ZMod p, ∑ d : ZMod p,
          (ind x * ind (x + d) * ind (x + (2 : ZMod p) * d) * ind (x + (3 : ZMod p) * d) - α ^ 4) := by
      simp_rw [← sum_sub_distrib]
    rw [hsub]
    simp_rw [hpt, sum_add_distrib]
    have hz1 : ∑ x : ZMod p, ∑ _d : ZMod p, f x * α ^ 3 = 0 := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have : ∑ x : ZMod p, (p : ℝ) * (f x * α ^ 3) = ((p : ℝ) * α ^ 3) * ∑ x : ZMod p, f x := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      rw [this, hsum_f, mul_zero]
    have hz2 : ∑ x : ZMod p, ∑ d : ZMod p, ind x * f (x + d) * α ^ 2 = 0 := by
      have hin : ∀ x : ZMod p, ∑ d : ZMod p, ind x * f (x + d) * α ^ 2 = 0 := by
        intro x
        have h1 : ∑ d : ZMod p, ind x * f (x + d) * α ^ 2 =
            (ind x * α ^ 2) * ∑ d : ZMod p, f (x + d) := by
          rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
        rw [h1]
        have h2 : ∑ d : ZMod p, f (x + d) = ∑ y : ZMod p, f y :=
          Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
        rw [h2, hsum_f, mul_zero]
      simp [hin]
    have hL3_eq : ∑ x : ZMod p, ∑ d : ZMod p, α * (ind x * ind (x + d) * f (x + (2 : ZMod p) * d)) =
        α * L3 := by
      dsimp [L3]; simp_rw [← mul_sum]
    rw [hz1, hz2, zero_add, zero_add, hL3_eq]
  have hhalf : α ^ 4 * (p : ℝ) ^ 2 / 2 ≤ |α * L3| + |L4| := by
    have hαp : 2 * (α * (p : ℝ)) ≤ α ^ 4 * (p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hdense (mul_nonneg hα0 hp_pos.le)
      linarith [show α ^ 3 * (p : ℝ) * (α * (p : ℝ)) = α ^ 4 * (p : ℝ) ^ 2 by ring]
    have hneg : α ^ 4 * (p : ℝ) ^ 2 / 2 ≤ -(α * L3 + L4) := by linarith
    have habs : -(α * L3 + L4) ≤ |α * L3 + L4| := neg_le_abs _
    exact (hneg.trans habs).trans (abs_add_le _ _)
  let U3 : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hmain12 : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 4) ^ 8) ≤ (p : ℝ) ^ 12 * U3 := by
    have hpow_eq : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 4) ^ 8) = (α ^ 4 * (p : ℝ) ^ 2 / 4) ^ 8 := by
      ring
    rw [hpow_eq]
    by_cases hcase : |α * L3| ≤ |L4|
    · have h4 : α ^ 4 * (p : ℝ) ^ 2 / 4 ≤ |L4| := by linarith
      have h8 := pow_le_pow_left₀ (by positivity) h4 8
      have hL4_abs : |L4| ^ 8 = L4 ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [hL4_abs] at h8
      exact h8.trans (u3_gvn hp5 ind ind ind f hind_bd hind_bd hind_bd)
    · have h4 : α ^ 4 * (p : ℝ) ^ 2 / 4 ≤ |α * L3| := by linarith
      have h4' : α ^ 4 * (p : ℝ) ^ 2 / 4 ≤ |L3| := by
        rw [abs_mul, abs_of_nonneg hα0] at h4
        exact h4.trans (mul_le_of_le_one_left (abs_nonneg _) hα1)
      have h8 := pow_le_pow_left₀ (by positivity) h4' 8
      have hL3_abs : |L3| ^ 8 = (L3 ^ 4) ^ 2 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
      rw [hL3_abs] at h8
      have hu2 := u2_gvn hp5 ind ind f hind_bd hind_bd
      have hu2_sq := pow_le_pow_left₀ (by positivity) hu2 2
      have hmono := u2_sq_le_u3 f
      calc
        (α ^ 4 * (p : ℝ) ^ 2 / 4) ^ 8 ≤ (L3 ^ 4) ^ 2 := h8
        _ ≤ ((p : ℝ) ^ 5 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ^ 2 := hu2_sq
        _ = (p : ℝ) ^ 10 * (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 10 * ((p : ℝ) ^ 2 * U3) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (p : ℝ) ^ 12 * U3 := by ring
  exact le_of_mul_le_mul_left hmain12 (by positivity)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H1 := by
  intro hinv hcorr
  obtain ⟨C₁, K, hC₁, hK1, hU3_inv⟩ := hinv
  obtain ⟨c, ε, hc, hε0, hKε, hP_ev⟩ := hcorr C₁ K hC₁ hK1
  have hε1 : ε < 1 := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    nlinarith
  have hlog_tend : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall3c : ∀ᶠ t : ℝ in atTop, 3 * c * t ^ (-(1 - ε)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun t : ℝ => 3 * c * t ^ (-(1 - ε))) atTop (nhds (3 * c * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul (3 * c)
    rw [mul_zero] at hlim
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  let M₀ : ℝ := C₁ * (log 12 + 4 * c) ^ K
  have hsmallK : ∀ᶠ t : ℝ in atTop, M₀ * t ^ (-(1 - (K : ℝ) * ε)) ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ => M₀ * t ^ (-(1 - (K : ℝ) * ε))) atTop (nhds (M₀ * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul M₀
    rw [mul_zero] at hlim
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
  have hev : ∀ᶠ p : ℕ in atTop,
      5 ≤ p ∧ 1 ≤ log (p : ℝ) ∧ 2 * log 2 ≤ log (p : ℝ) ∧
        3 * c * (log (p : ℝ)) ^ (-(1 - ε)) ≤ 1 / 2 ∧
        M₀ * (log (p : ℝ)) ^ (-(1 - (K : ℝ) * ε)) ≤ 1 ∧
        (∀ [Fact p.Prime] (A : Finset (ZMod p)),
          let α : ℝ := (A.card : ℝ) / (p : ℝ)
          let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
          let δ : ℝ := α ^ 4 / 4
          (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (A.card : ℝ) →
          (∃ (L : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ),
            q ≠ 0 ∧ exp (log (p : ℝ) / (C₁ * log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
            (p : ℝ) * (L : ℝ) * exp (-C₁ * log (3 / δ) ^ K) ≤
              ∑ a : ZMod p,
                ‖∑ j ∈ range L, (f (a + (j : ZMod p) * q) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖) →
          ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A) := by
    filter_upwards [eventually_ge_atTop 5, hlog_tend.eventually_ge_atTop 1,
      hlog_tend.eventually_ge_atTop (2 * log 2), hlog_tend.eventually hsmall3c,
      hlog_tend.eventually hsmallK, hP_ev] with p h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  let C : ℝ := max 1 (exp (c * log ((max P₀ 2 : ℕ) : ℝ) ^ ε))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, c, ε, hC_pos, hc, hε0, ?_⟩
  intro p hp A hAfree
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < log (p : ℝ) := log_pos (by linarith)
  by_cases hlt : p < P₀
  · have hp_le_P0 : (p : ℝ) ≤ ((max P₀ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show p ≤ max P₀ 2 by omega)
    have hlog_le : log (p : ℝ) ≤ log ((max P₀ 2 : ℕ) : ℝ) := log_le_log hp_pos hp_le_P0
    have hpow_le : log (p : ℝ) ^ ε ≤ log ((max P₀ 2 : ℕ) : ℝ) ^ ε :=
      rpow_le_rpow hlogp_pos.le hlog_le hε0.le
    have hexp_le : exp (c * log (p : ℝ) ^ ε) ≤ C :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hc.le)).trans (le_max_right _ _)
    have hCexp : 1 ≤ C * exp (-c * log (p : ℝ) ^ ε) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le (exp_pos (-c * log (p : ℝ) ^ ε)).le
      have hprod : exp (c * log (p : ℝ) ^ ε) * exp (-c * log (p : ℝ) ^ ε) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      linarith
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have : A.card ≤ p := by
        calc A.card ≤ (univ : Finset (ZMod p)).card := card_le_univ A
          _ = p := by simp
      exact_mod_cast this
    calc
      (A.card : ℝ) ≤ (p : ℝ) := hA_le_p
      _ = (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) * (C * exp (-c * log (p : ℝ) ^ ε)) := mul_le_mul_of_nonneg_left hCexp hp_pos.le
      _ = C * (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) := by ring
  · have hpP0 : P₀ ≤ p := not_lt.mp hlt
    obtain ⟨hp5, hlog1, hlog2, h3c_sm, hK_sm, hcorr_p⟩ := hP₀ p hpP0
    by_contra hgt
    have hAgtC : C * (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (A.card : ℝ) := lt_of_not_ge hgt
    have hAgt : (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (A.card : ℝ) := by
      have h1 : (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) ≤
          C * (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) := by
        have : 0 ≤ (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) := by positivity
        nlinarith
      linarith
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    let δ : ℝ := α ^ 4 / 4
    have hα_gt : exp (-c * log (p : ℝ) ^ ε) < α := by
      dsimp [α]; rw [lt_div_iff₀ hp_pos]; linarith
    have hα_pos : 0 < α := (exp_pos _).trans hα_gt
    have hα_le1 : α ≤ 1 := by
      dsimp [α]; rw [div_le_one hp_pos]
      have : A.card ≤ p := by
        calc A.card ≤ (univ : Finset (ZMod p)).card := card_le_univ A
          _ = p := by simp
      exact_mod_cast this
    have hdense : 2 ≤ α ^ 3 * (p : ℝ) := by
      have h3c : 3 * c * log (p : ℝ) ^ ε ≤ log (p : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left h3c_sm hlogp_pos.le
        have hlhs : log (p : ℝ) * (3 * c * log (p : ℝ) ^ (-(1 - ε))) = 3 * c * log (p : ℝ) ^ ε := by
          have hexp : log (p : ℝ) * log (p : ℝ) ^ (-(1 - ε)) = log (p : ℝ) ^ ε := by
            rw [show log (p : ℝ) * log (p : ℝ) ^ (-(1 - ε)) =
                log (p : ℝ) ^ (1 : ℝ) * log (p : ℝ) ^ (-(1 - ε)) by rw [rpow_one],
              ← rpow_add hlogp_pos]
            congr 1; ring
          calc
            log (p : ℝ) * (3 * c * log (p : ℝ) ^ (-(1 - ε)))
                = 3 * c * (log (p : ℝ) * log (p : ℝ) ^ (-(1 - ε))) := by ring
            _ = 3 * c * log (p : ℝ) ^ ε := by rw [hexp]
        linarith
      have hexp_le : 2 * exp (3 * c * log (p : ℝ) ^ ε) ≤ (p : ℝ) := by
        have h1 : log (2 * exp (3 * c * log (p : ℝ) ^ ε)) ≤ log (p : ℝ) := by
          rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
          linarith
        exact (log_le_log_iff (by positivity) hp_pos).mp h1
      have hα3 : exp (-(3 * c * log (p : ℝ) ^ ε)) ≤ α ^ 3 := by
        have h := pow_le_pow_left₀ (exp_pos _).le hα_gt.le 3
        rw [← Real.exp_nat_mul] at h
        have heq : (3 : ℕ) * (-c * log (p : ℝ) ^ ε) = -(3 * c * log (p : ℝ) ^ ε) := by
          push_cast; ring
        rwa [heq] at h
      have hprod : exp (-(3 * c * log (p : ℝ) ^ ε)) * (2 * exp (3 * c * log (p : ℝ) ^ ε)) = 2 := by
        calc
          exp (-(3 * c * log (p : ℝ) ^ ε)) * (2 * exp (3 * c * log (p : ℝ) ^ ε))
              = 2 * (exp (-(3 * c * log (p : ℝ) ^ ε)) * exp (3 * c * log (p : ℝ) ^ ε)) := by ring
          _ = 2 * exp (-(3 * c * log (p : ℝ) ^ ε) + 3 * c * log (p : ℝ) ^ ε) := by rw [← exp_add]
          _ = 2 := by rw [neg_add_cancel, exp_zero, mul_one]
      have hmul := mul_le_mul hα3 hexp_le (by positivity) (by positivity)
      linarith
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by
      dsimp [δ]
      have : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
      linarith
    have hlog3δ : C₁ * log (3 / δ) ^ K ≤ log (p : ℝ) := by
      have hα4 : exp (-(4 * c * log (p : ℝ) ^ ε)) ≤ α ^ 4 := by
        have h := pow_le_pow_left₀ (exp_pos _).le hα_gt.le 4
        rw [← Real.exp_nat_mul] at h
        have heq : (4 : ℕ) * (-c * log (p : ℝ) ^ ε) = -(4 * c * log (p : ℝ) ^ ε) := by
          push_cast; ring
        rwa [heq] at h
      have h3δ_le : 3 / δ ≤ 12 * exp (4 * c * log (p : ℝ) ^ ε) := by
        dsimp [δ]
        have h1 : 3 / (α ^ 4 / 4) = 12 / α ^ 4 := by ring
        rw [h1, div_le_iff₀ (pow_pos hα_pos 4)]
        have hprod : exp (4 * c * log (p : ℝ) ^ ε) * exp (-(4 * c * log (p : ℝ) ^ ε)) = 1 := by
          rw [← exp_add, add_neg_cancel, exp_zero]
        have hmul := mul_le_mul_of_nonneg_left hα4 (show (0 : ℝ) ≤ 12 * exp (4 * c * log (p : ℝ) ^ ε) by positivity)
        calc
          (12 : ℝ) = 12 * (exp (4 * c * log (p : ℝ) ^ ε) * exp (-(4 * c * log (p : ℝ) ^ ε))) := by rw [hprod, mul_one]
          _ = 12 * exp (4 * c * log (p : ℝ) ^ ε) * exp (-(4 * c * log (p : ℝ) ^ ε)) := by ring
          _ ≤ 12 * exp (4 * c * log (p : ℝ) ^ ε) * α ^ 4 := hmul
      have hlog_le : log (3 / δ) ≤ (log 12 + 4 * c) * log (p : ℝ) ^ ε := by
        have h1 : log (3 / δ) ≤ log (12 * exp (4 * c * log (p : ℝ) ^ ε)) :=
          log_le_log (by positivity) h3δ_le
        rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h1
        have hpow1 : (1 : ℝ) ≤ log (p : ℝ) ^ ε := Real.one_le_rpow hlog1 hε0.le
        have hlog12_nn : 0 ≤ log 12 := log_nonneg (by norm_num)
        nlinarith
      have hlog3δ_nn : 0 ≤ log (3 / δ) := by
        apply log_nonneg; rw [one_le_div hδ_pos]; linarith
      have hpowK : log (3 / δ) ^ K ≤ (log 12 + 4 * c) ^ K * log (p : ℝ) ^ ((K : ℝ) * ε) := by
        calc
          log (3 / δ) ^ K ≤ ((log 12 + 4 * c) * log (p : ℝ) ^ ε) ^ K :=
            pow_le_pow_left₀ hlog3δ_nn hlog_le K
          _ = (log 12 + 4 * c) ^ K * (log (p : ℝ) ^ ε) ^ K := mul_pow _ _ K
          _ = (log 12 + 4 * c) ^ K * log (p : ℝ) ^ ((K : ℝ) * ε) := by
            rw [← Real.rpow_natCast (log (p : ℝ) ^ ε) K, ← Real.rpow_mul hlogp_pos.le,
              mul_comm ε (K : ℝ)]
      have hmul_K : C₁ * log (3 / δ) ^ K ≤ M₀ * log (p : ℝ) ^ ((K : ℝ) * ε) := by
        dsimp [M₀]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpowK (by linarith)
      have hM_le : M₀ * log (p : ℝ) ^ ((K : ℝ) * ε) ≤ log (p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hK_sm hlogp_pos.le
        have hlhs : log (p : ℝ) * (M₀ * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε))) =
            M₀ * log (p : ℝ) ^ ((K : ℝ) * ε) := by
          have hexp : log (p : ℝ) * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε)) =
              log (p : ℝ) ^ ((K : ℝ) * ε) := by
            rw [show log (p : ℝ) * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε)) =
                log (p : ℝ) ^ (1 : ℝ) * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε)) by rw [rpow_one],
              ← rpow_add hlogp_pos]
            congr 1; ring
          calc
            log (p : ℝ) * (M₀ * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε)))
                = M₀ * (log (p : ℝ) * log (p : ℝ) ^ (-(1 - (K : ℝ) * ε))) := by ring
            _ = M₀ * log (p : ℝ) ^ ((K : ℝ) * ε) := by rw [hexp]
        linarith
      exact hmul_K.trans hM_le
    have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
      intro x; dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hU3 := u3_lower_of_apFree hp5 A hAfree hdense
    have hquad := hU3_inv p f hf_bd δ hδ_pos hδ_le1 hlog3δ hU3
    exact hAfree (hcorr_p A hAgt hquad)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
