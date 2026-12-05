import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2

/-!
Splitting the logarithmic slope statement for the two-torsion family into its
independent inputs.

The count whose growth is compared with the analytic order is the product of
the point quotient count and the Sha torsion count. Each factor has an
eventual geometric law of its own: the point factor once the first two-descent
quotient is finite, the Sha factor once the first Sha layer is finite. The
analytic order enters only through the continuation, and the one genuinely
open input is the identification of the eventual growth exponent with that
order. Everything else is a known theorem: the meromorphic continuation of
the L-series (modularity), the finiteness of the first two-descent quotient
(weak Mordell-Weil) and the finiteness of the first Sha layer (two-descent).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R1

open Filter
open scoped Topology

/-- The L-series of every curve of the family has a meromorphic continuation
whose order at one is a natural number. -/
def H1 : Prop := ∀ a b : ℤ, b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d

/-- The first two-descent quotient of the rational points is finite. -/
def H2 : Prop := ∀ a b : ℤ, b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  Finite (W.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range)

/-- The first Sha layer is finite. -/
def H3 : Prop := ∀ a b : ℤ, b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

/-- Whenever the descent count eventually grows by a power of two, that power
is the analytic order: the eventual growth exponent of the count of the
two-power descent layers equals the order of the continuation at one. -/
def H4 : Prop := ∀ a b : ℤ, b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ (L : ℂ → ℂ) (d e N : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      (∀ n : ℕ, N ≤ n → X W n ≠ 0 ∧ X W (n + 1) = 2 ^ e * X W n) → e = d

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H2 := by
  intro h1 h2 h3 h4 a b hb hd W X
  obtain ⟨L, d, hL, hord⟩ := h1 a b hb hd
  have hfin2 : Finite (W.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range) :=
    h2 a b hb hd
  obtain ⟨e1, N1, hQ⟩ :=
    OMA.BSDLayerArithmetic.quotient_two_pow_growth (A := W.Point) hfin2
  have hfin3 : Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0} := h3 a b hb hd
  obtain ⟨e2, N2, hSh⟩ :=
    OMA.BSDLayerArithmetic.torsion_two_pow_growth (B := W.tateShafarevich) hfin3
  have hQ' (n : ℕ) (hn : max N1 N2 ≤ n) :
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) ≠ 0 ∧
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^(n+1)) : W.Point →+ W.Point).range) =
          2 ^ e1 * Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) :=
    hQ n ((le_max_left _ _).trans hn)
  have hSh' (n : ℕ) (hn : max N1 N2 ≤ n) :
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : W.tateShafarevich // (2^(n+1) : ℕ) • x = 0} =
          2 ^ e2 * Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0} :=
    hSh n ((le_max_right _ _).trans hn)
  have hXgrow : ∀ n : ℕ, max N1 N2 ≤ n → X W n ≠ 0 ∧ X W (n + 1) = 2 ^ (e1 + e2) * X W n := by
    intro n hn
    constructor
    · exact Nat.mul_ne_zero (hQ' n hn).1 (hSh' n hn).1
    · have hq := (hQ' n hn).2
      have hs := (hSh' n hn).2
      change Nat.card (W.Point ⧸
          (nsmulAddMonoidHom (2^(n+1)) : W.Point →+ W.Point).range) *
          Nat.card {x : W.tateShafarevich // (2^(n+1) : ℕ) • x = 0} =
        2 ^ (e1 + e2) * (Nat.card (W.Point ⧸
          (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
          Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0})
      rw [hq, hs, pow_add]
      ring
  have hsum : e1 + e2 = d := h4 a b hb hd L d (e1 + e2) (max N1 N2) hL hord hXgrow
  have hB : (0:ℝ) < (2:ℝ)^d := by positivity
  obtain ⟨c, hc, hcl⟩ := OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence hB
    (X := fun n ↦ (X W n : ℝ)) ⟨max N1 N2, fun n hn ↦ by
      have := (hXgrow n hn)
      constructor
      · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this.1)
      · rw [this.2, hsum]
        push_cast
        ring⟩
  have hslope : Tendsto (fun n : ℕ ↦ Real.log (X W n) / n) atTop (𝓝 (Real.log ((2:ℝ)^d))) :=
    OMA.BSDAsymptotic.real_log_slope_of_normalized (X := fun n ↦ X W n) hB hc hcl
  refine ⟨L, d, id, hL, hord, tendsto_id, ?_⟩
  simpa only [Real.log_pow, id] using hslope

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R1
