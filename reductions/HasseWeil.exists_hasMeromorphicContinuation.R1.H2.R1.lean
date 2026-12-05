import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1

-- Credit: @Oceanswave

/-!
# Hecke half-plane functional-equation gluing for Hasse-Weil meromorphic continuation

Reduces `OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1.H2` (meromorphic continuation of
`E.LSeries` to all of `ℂ` for every elliptic curve `E` over a `Type 0` number field `K`) to
constructing a completed `L`-function `Λ` holomorphic only on the right half-plane `Re s > 1/2`
and satisfying the functional equation `Λ (2 - s) = w * Λ s` (`w ^ 2 = 1`) on the critical strip
`1/2 < Re s < 3/2`.

* `H1` (Hecke gluing and `1 / Γ` lifting): any function `Λ` holomorphic on `Re s > 1/2` with
  involution symmetry `Λ (2 - s) = w * Λ s` (`w ^ 2 = 1`) on `1/2 < Re s < 3/2` extends to an
  entire function `Λ̃`, so `L s = c ^ s * (Γ s)⁻¹ ^ d * Λ̃ s` is entire (hence meromorphic on `ℂ`).
* `H2`: existence of such a half-plane completed `L`-function `Λ` matching
  `c ^ (-s) * Γ(s) ^ [K : ℚ] * E.LSeries s` on `Re s > 2`.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1

def H1 : Prop :=
  ∀ (c : ℝ) (d : ℕ) (w : ℂ) (Λ : ℂ → ℂ),
    0 < c → w ^ 2 = 1 →
    DifferentiableOn ℂ Λ {s : ℂ | (1 / 2 : ℝ) < s.re} →
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ (2 - s) = w * Λ s) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∀ s : ℂ, 2 < s.re → L s = (c : ℂ) ^ s * (Complex.Gamma s)⁻¹ ^ d * Λ s

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (c : ℝ) (w : ℂ) (Λ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ (2 - s) = w * Λ s) ∧
      ∀ s : ℂ, 2 < s.re →
        Λ s = (c : ℂ) ^ (-s) * Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1.H2 := by
  intro h1 h2 K _ _ E _
  obtain ⟨c, w, Λ, hc, hw, hdiff, hfe, heq⟩ := h2 K E
  obtain ⟨L, hmer, hL⟩ := h1 c (Module.finrank ℚ K) w Λ hc hw hdiff hfe
  refine ⟨L, hmer, fun s hs => ?_⟩
  rw [hL s hs, heq s hs]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcpow : (c : ℂ) ^ s * (c : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hc0, add_neg_cancel, Complex.cpow_zero]
  have hgam0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hgam : (Complex.Gamma s)⁻¹ ^ Module.finrank ℚ K *
      Complex.Gamma s ^ Module.finrank ℚ K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hgam0, one_pow]
  calc (c : ℂ) ^ s * (Complex.Gamma s)⁻¹ ^ Module.finrank ℚ K *
        ((c : ℂ) ^ (-s) * Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s)
      = ((c : ℂ) ^ s * (c : ℂ) ^ (-s)) *
        ((Complex.Gamma s)⁻¹ ^ Module.finrank ℚ K *
          Complex.Gamma s ^ Module.finrank ℚ K) * E.LSeries s := by ring
    _ = E.LSeries s := by rw [hcpow, hgam, one_mul, one_mul]

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1
