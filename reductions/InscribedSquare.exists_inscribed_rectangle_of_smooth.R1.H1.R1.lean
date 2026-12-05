import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1
import Mathlib

-- Reduction InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1 of InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1
-- Credit: @Narden91

/-!
# Greene-Lobb Symplectic Folding and Shevchishin-Nemirovski Obstruction Reduction

This reduction proves `OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1.H1`
(existence of a non-diagonal rotated-chord intersection `e(γ a) + e(γ c) = e(γ b) + e(γ d)`,
`e(γ b) - e(γ d) = ζ * (e(γ a) - e(γ c))`, `e(γ a) - e(γ c) ≠ 0` for every smooth Jordan curve
`γ : Circle → ℝ²` and unit complex number `ζ ≠ ±1`) following Greene and Lobb
(*The Rectangular Peg Problem*, Ann. of Math. 194 (2021), 509-517, `arXiv:2005.09193`).

Identifying `ℝ² ≃ₗᵢ[ℝ] ℂ` via `e := Complex.orthonormalBasisOneI.repr.symm`, the midpoint and
half-chord map `Φ_γ(a, c) = ((e(γ a) + e(γ c)) / 2, (e(γ a) - e(γ c)) / 2)` maps the open
configuration space `(Circle × Circle) \ Δ` into `ℂ × (ℂ \ {0})`. Composing with the
exact symplectic 2-to-1 folding map `Ψ(u, v) = (u, v^2 / (√2 * ‖v‖))` descends to the smooth
Lagrangian Möbius band `M_γ ⊂ ℂ × (ℂ \ {0})`, intertwining the rotation `(u, v) ↦ (u, ζ * v)`
with `(u, z) ↦ (u, ζ^2 * z)`.

Inside `main`, we prove unconditionally:
1. **Standard symplectic structure of `ℂ × ℂ`:** preservation of the canonical symplectic form
   `ω((u₁, v₁), (u₂, v₂)) = Im(conj u₁ * u₂ + conj v₁ * v₂)` under unit rotations `R_ζ` and
   half-scaling under `T(u, v) = ((u + v) / 2, (u - v) / 2)`.
2. **Exact symmetry and equivariance of `Ψ`:** `Ψ(u, -v) = Ψ(u, v)` and
   `Ψ(u, ζ * v) = (u, ζ^2 * (Ψ(u, v)).2)` whenever `‖ζ‖ = 1`.
3. **Non-triviality of `w = ζ^2`:** `‖ζ‖ = 1 ∧ 1 - ζ ≠ 0 ∧ 1 + ζ ≠ 0` implies `‖ζ^2‖ = 1 ∧ ζ^2 ≠ 1`.
4. **Exact 2-to-1 unfolding (`unfold_folded_intersection`):** any intersection
   `Ψ(Φ_γ(b, d)) = R_{ζ^2}(Ψ(Φ_γ(a, c)))` with `a ≠ c` and `b ≠ d` forces `‖v₂‖ = ‖v₁‖` and
   `v₂ = ± ζ * v₁`, yielding the desired rotated chord either as `(a, b, c, d)` or `(a, d, c, b)`.

This separates Greene-Lobb's proof into its two exact symplectic-topological pillars:
* `H1` (Greene-Lobb 2020, Prop. 2.1 / Thm. 1.2): if the folded Möbius band `M_γ` is disjoint
  from its `w`-rotation `R_w(M_γ)` (`‖w‖ = 1, w ≠ 1`), then symplectic surgery produces a smooth
  Lagrangian embedding `F : ℝ × ℝ → ℂ × ℂ` of the Klein bottle `ℝ² / ⟨(x, y) ↦ (x + 1, -y), (x, y) ↦ (x, y + 1)⟩`.
* `H2` (Shevchishin 2009 / Nemirovski 2009): no smooth Lagrangian embedding of the Klein bottle
  into `(ℂ × ℂ, ω)` exists.
-/

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1

open Topology ContDiff Manifold
open scoped EuclideanGeometry

/-- Greene-Lobb symplectic surgery (arXiv:2005.09193): if the folded Möbius band
`Ψ(Φ_γ(a, c)) = ((z a + z c)/2, ((z a - z c)/2)^2 / (√2 ‖(z a - z c)/2‖))` (`a ≠ c`) is disjoint
from its `w`-rotation (`‖w‖ = 1`, `w ≠ 1`), then there exists a smooth Lagrangian embedding of the
Klein bottle into `ℂ × ℂ`, presented via its universal cover `F : ℝ × ℝ → ℂ × ℂ`. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 →
      let e := Complex.orthonormalBasisOneI.repr.symm
      (∀ a b c d : Circle, a ≠ c → b ≠ d →
        ¬ ((e (γ a) + e (γ c)) / 2 = (e (γ b) + e (γ d)) / 2 ∧
          ((e (γ b) - e (γ d)) / 2) ^ 2 / ((Real.sqrt 2 : ℂ) * (‖(e (γ b) - e (γ d)) / 2‖ : ℂ)) =
            w * (((e (γ a) - e (γ c)) / 2) ^ 2 /
              ((Real.sqrt 2 : ℂ) * (‖(e (γ a) - e (γ c)) / 2‖ : ℂ))))) →
      ∃ F : ℝ × ℝ → ℂ × ℂ,
        ContDiff ℝ ∞ F ∧
        (∀ x y : ℝ, F (x + 1, -y) = F (x, y) ∧ F (x, y + 1) = F (x, y)) ∧
        (∀ p : ℝ × ℝ, LinearIndependent ℝ ![fderiv ℝ F p (1, 0), fderiv ℝ F p (0, 1)]) ∧
        (∀ p q : ℝ × ℝ, F p = F q →
          ∃ m n : ℤ, q.1 = p.1 + (m : ℝ) ∧ q.2 = (if Even m then p.2 else -p.2) + (n : ℝ)) ∧
        (∀ p : ℝ × ℝ,
          let dx := fderiv ℝ F p (1, 0)
          let dy := fderiv ℝ F p (0, 1)
          (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0)

/-- Shevchishin-Nemirovski obstruction (2009): the Klein bottle admits no smooth Lagrangian
embedding into `(ℂ × ℂ, ω)`. -/
def H2 : Prop :=
  ¬ ∃ F : ℝ × ℝ → ℂ × ℂ,
      ContDiff ℝ ∞ F ∧
      (∀ x y : ℝ, F (x + 1, -y) = F (x, y) ∧ F (x, y + 1) = F (x, y)) ∧
      (∀ p : ℝ × ℝ, LinearIndependent ℝ ![fderiv ℝ F p (1, 0), fderiv ℝ F p (0, 1)]) ∧
      (∀ p q : ℝ × ℝ, F p = F q →
        ∃ m n : ℤ, q.1 = p.1 + (m : ℝ) ∧ q.2 = (if Even m then p.2 else -p.2) + (n : ℝ)) ∧
      (∀ p : ℝ × ℝ,
        let dx := fderiv ℝ F p (1, 0)
        let dy := fderiv ℝ F p (0, 1)
        (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0)

section Proof

private lemma symplectic_rot_invariant {ζ : ℂ} (hζ : ‖ζ‖ = 1) (p q : ℂ × ℂ) :
    (starRingEnd ℂ p.1 * q.1 + starRingEnd ℂ (ζ * p.2) * (ζ * q.2)).im =
      (starRingEnd ℂ p.1 * q.1 + starRingEnd ℂ p.2 * q.2).im := by
  have hnorm : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hprod : starRingEnd ℂ (ζ * p.2) * (ζ * q.2) = starRingEnd ℂ p.2 * q.2 := by
    rw [map_mul]
    calc
      starRingEnd ℂ ζ * starRingEnd ℂ p.2 * (ζ * q.2)
          = (starRingEnd ℂ ζ * ζ) * (starRingEnd ℂ p.2 * q.2) := by ring
      _ = 1 * (starRingEnd ℂ p.2 * q.2) := by rw [hnorm]
      _ = starRingEnd ℂ p.2 * q.2 := one_mul _
  rw [hprod]

private lemma symplectic_midpoint_half_chord (p q : ℂ × ℂ) :
    (starRingEnd ℂ ((p.1 + p.2) / 2) * ((q.1 + q.2) / 2) +
      starRingEnd ℂ ((p.1 - p.2) / 2) * ((q.1 - q.2) / 2)).im =
      (1 / 2 : ℝ) * (starRingEnd ℂ p.1 * q.1 + starRingEnd ℂ p.2 * q.2).im := by
  have halg :
      starRingEnd ℂ ((p.1 + p.2) / 2) * ((q.1 + q.2) / 2) +
          starRingEnd ℂ ((p.1 - p.2) / 2) * ((q.1 - q.2) / 2) =
        ((1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ p.1 * q.1 + starRingEnd ℂ p.2 * q.2) := by
    simp only [map_div₀, map_add, map_sub, map_ofNat]
    push_cast
    ring
  rw [halg, Complex.im_ofReal_mul]

private lemma fold_neg (v : ℂ) :
    (-v) ^ 2 / ((Real.sqrt 2 : ℂ) * (‖-v‖ : ℂ)) =
      v ^ 2 / ((Real.sqrt 2 : ℂ) * (‖v‖ : ℂ)) := by
  rw [neg_sq, norm_neg]

private lemma fold_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) (v : ℂ) :
    (ζ * v) ^ 2 / ((Real.sqrt 2 : ℂ) * (‖ζ * v‖ : ℂ)) =
      ζ ^ 2 * (v ^ 2 / ((Real.sqrt 2 : ℂ) * (‖v‖ : ℂ))) := by
  rw [mul_pow, norm_mul, hζ, one_mul]
  ring

private lemma sq_ne_one_of_ne_pm_one {ζ : ℂ} (hMinus : 1 - ζ ≠ 0) (hPlus : 1 + ζ ≠ 0) :
    ζ ^ 2 ≠ 1 := by
  intro h
  have hfac : (1 - ζ) * (1 + ζ) = 0 := by
    calc (1 - ζ) * (1 + ζ) = 1 - ζ ^ 2 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hMinus h1
  · exact hPlus h2

private lemma unfold_folded_intersection {ζ v₁ v₂ : ℂ}
    (hζ : ‖ζ‖ = 1) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hfold : v₂ ^ 2 / ((Real.sqrt 2 : ℂ) * (‖v₂‖ : ℂ)) =
      ζ ^ 2 * (v₁ ^ 2 / ((Real.sqrt 2 : ℂ) * (‖v₁‖ : ℂ)))) :
    v₂ = ζ * v₁ ∨ v₂ = -(ζ * v₁) := by
  have hnv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  have hnv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_eq : ‖v₂‖ = ‖v₁‖ := by
    have hnorm := congrArg norm hfold
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hnv₁, abs_of_pos hnv₂, abs_of_pos hsq2_pos,
      hζ, one_pow, one_mul] at hnorm
    have hL : ‖v₂‖ ^ 2 / (Real.sqrt 2 * ‖v₂‖) = ‖v₂‖ / Real.sqrt 2 := by
      field_simp [hsq2_pos.ne', hnv₂.ne']
    have hR : ‖v₁‖ ^ 2 / (Real.sqrt 2 * ‖v₁‖) = ‖v₁‖ / Real.sqrt 2 := by
      field_simp [hsq2_pos.ne', hnv₁.ne']
    rw [hL, hR] at hnorm
    exact (div_left_inj' hsq2_pos.ne').mp hnorm
  have hden_ne : ((Real.sqrt 2 : ℂ) * (‖v₁‖ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsq2_pos.ne')
      (Complex.ofReal_ne_zero.mpr hnv₁.ne')
  have hsq : v₂ ^ 2 = (ζ * v₁) ^ 2 := by
    rw [hnorm_eq] at hfold
    have hmul := congrArg (fun z : ℂ => z * ((Real.sqrt 2 : ℂ) * (‖v₁‖ : ℂ))) hfold
    rw [div_mul_cancel₀ _ hden_ne, mul_assoc, div_mul_cancel₀ _ hden_ne, ← mul_pow] at hmul
    exact hmul
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end Proof

theorem main : H1 → H2 → OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1.H1 := by
  intro hsurgery hobstruct γ hγ ζ hNorm hMinus hPlus
  set e := Complex.orthonormalBasisOneI.repr.symm
  have hwNorm : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hNorm, one_pow]
  have hwNe : ζ ^ 2 ≠ 1 := sq_ne_one_of_ne_pm_one hMinus hPlus
  have hinter : ∃ a b c d : Circle, a ≠ c ∧ b ≠ d ∧
      (e (γ a) + e (γ c)) / 2 = (e (γ b) + e (γ d)) / 2 ∧
      ((e (γ b) - e (γ d)) / 2) ^ 2 / ((Real.sqrt 2 : ℂ) * (‖(e (γ b) - e (γ d)) / 2‖ : ℂ)) =
        ζ ^ 2 * (((e (γ a) - e (γ c)) / 2) ^ 2 /
          ((Real.sqrt 2 : ℂ) * (‖(e (γ a) - e (γ c)) / 2‖ : ℂ))) := by
    by_contra hdisj
    push Not at hdisj
    exact hobstruct (hsurgery γ hγ (ζ ^ 2) hwNorm hwNe fun a b c d hac hbd ⟨hmid, hfold⟩ =>
      hdisj a b c d hac hbd hmid hfold)
  obtain ⟨a, b, c, d, hac, hbd, hmid, hfold⟩ := hinter
  have hγ_inj : Function.Injective γ := hγ.isEmbedding.injective
  have hv₁ : (e (γ a) - e (γ c)) / 2 ≠ 0 := by
    intro h
    have hsub : e (γ a) - e (γ c) = 0 := by
      have := congrArg (· * (2 : ℂ)) h
      simpa using this
    exact hac (hγ_inj (e.injective (sub_eq_zero.mp hsub)))
  have hv₂ : (e (γ b) - e (γ d)) / 2 ≠ 0 := by
    intro h
    have hsub : e (γ b) - e (γ d) = 0 := by
      have := congrArg (· * (2 : ℂ)) h
      simpa using this
    exact hbd (hγ_inj (e.injective (sub_eq_zero.mp hsub)))
  have hmid2 : e (γ a) + e (γ c) = e (γ b) + e (γ d) := by
    have := congrArg (· * (2 : ℂ)) hmid
    simpa using this
  have hdiag : e (γ a) - e (γ c) ≠ 0 := by
    intro h
    exact hv₁ (by rw [h, zero_div])
  rcases unfold_folded_intersection hNorm hv₁ hv₂ hfold with hpos | hneg
  · refine ⟨a, b, c, d, hmid2, ?_, hdiag⟩
    have := congrArg (· * (2 : ℂ)) hpos
    rw [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_div_assoc',
      div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at this
    exact this
  · refine ⟨a, d, c, b, by rw [hmid2, add_comm], ?_, hdiag⟩
    have h1 := congrArg (· * (2 : ℂ)) hneg
    rw [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), neg_mul, mul_div_assoc',
      div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h1
    linear_combination -h1

end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1
