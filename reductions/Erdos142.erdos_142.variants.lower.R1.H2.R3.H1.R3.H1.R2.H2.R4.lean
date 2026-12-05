import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2.H2
-- Credit: @drdedge

/-! Fiber pigeonhole extraction (`L^1` sum to single shift `a₀` and scalar quadratic phase `θ₀, φ₀`)
and subprogression `4`-AP pullback (`r 4 L`) for local quadratic-phase correlation. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R4

open Erdos142 Filter Finset Real

def H1 : Prop :=
  ∀ (p L : ℕ) [Fact p.Prime], L ≤ p →
    ∀ (A : Finset (ZMod p)) (a₀ q : ZMod p), q ≠ 0 →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A) →
    ((Finset.range L).filter (fun j : ℕ => a₀ + (j : ZMod p) * q ∈ A)).card ≤ Erdos142.r 4 L ∧
    (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < 4 →
      b + i * e ∈ (Finset.range L).filter (fun j : ℕ => a₀ + (j : ZMod p) * q ∈ A))

def H2 : Prop :=
  ∀ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ → 1 ≤ K →
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ (K : ℝ) * ε < 1 ∧
      ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
        let α : ℝ := (A.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
        let δ : ℝ := α ^ 4 / 4
        (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (A.card : ℝ) →
        (∃ (L : ℕ) (a₀ q : ZMod p) (θ₀ φ₀ : ℝ),
          q ≠ 0 ∧ Real.exp (Real.log (p : ℝ) / (C₁ * Real.log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
          ((Finset.range L).filter (fun j : ℕ => a₀ + (j : ZMod p) * q ∈ A)).card ≤ Erdos142.r 4 L ∧
          (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < 4 →
            b + i * e ∈ (Finset.range L).filter (fun j : ℕ => a₀ + (j : ZMod p) * q ∈ A)) ∧
          (L : ℝ) * Real.exp (-C₁ * Real.log (3 / δ) ^ K) ≤
            ‖∑ j ∈ Finset.range L, (f (a₀ + (j : ZMod p) * q) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                (((θ₀ * ((j : ℝ) ^ 2) + φ₀ * (j : ℝ)) : ℝ) : ℂ))‖) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2.H2 := by
  intro h1 h2 C₁ K hC₁ hK
  obtain ⟨c, ε, hc, hε, hKε, hev⟩ := h2 C₁ K hC₁ hK
  refine ⟨c, ε, hc, hε, hKε, ?_⟩
  filter_upwards [hev] with p hp_core
  intro _ A α f δ hdense hsum
  by_contra hnoAP
  rcases hsum with ⟨L, q, θ, φ, hq, hL_lo, hL_hi, havg⟩
  let B : ℝ := (L : ℝ) * Real.exp (-C₁ * Real.log (3 / δ) ^ K)
  have hpig : ∃ a₀ : ZMod p, B ≤
      ‖∑ j ∈ Finset.range L, (f (a₀ + (j : ZMod p) * q) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((θ a₀ * ((j : ℝ) ^ 2) + φ a₀ * (j : ℝ)) : ℝ) : ℂ))‖ := by
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        (∑ a : ZMod p,
          ‖∑ j ∈ Finset.range L, (f (a + (j : ZMod p) * q) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖) <
        ∑ _ : ZMod p, B :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hlt a)
    have hconst : (∑ _ : ZMod p, B) = (p : ℝ) * B := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcontra : (p : ℝ) * B < (p : ℝ) * B := by
      calc (p : ℝ) * B ≤ ∑ a : ZMod p,
            ‖∑ j ∈ Finset.range L, (f (a + (j : ZMod p) * q) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖ := by
            simpa only [B, ← mul_assoc] using havg
        _ < ∑ _ : ZMod p, B := hsum_lt
        _ = (p : ℝ) * B := hconst
    exact (lt_irrefl _ hcontra)
  rcases hpig with ⟨a₀, hfib⟩
  have hpull := h1 p L hL_hi A a₀ q hq hnoAP
  have hex := hp_core A hdense ⟨L, a₀, q, θ a₀, φ a₀, hq, hL_lo, hL_hi, hpull.1, hpull.2, hfib⟩
  exact hnoAP hex

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R4
