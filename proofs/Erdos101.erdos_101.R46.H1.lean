import OMAReductions.R_Erdos101_erdos_101_R46
import Mathlib

-- Step Erdos101.erdos_101.R46.H1: the collinear Ptolemy (Cayley) syzygy for four points of a
-- line, and the product of the Menelaus relations of two transversals.
-- Credit: @faddat

/-!
Four points of a line are `a + x_i (b - a)`; with `u = (x0 - x1)(x2 - x3)`, `v = (x0 - x2)(x1 - x3)`
and Euler's identity `(x0 - x3)(x1 - x2) = v - u`, the syzygy is `(u^2 + v^2 - (v - u)^2)^2 = 4 u^2 v^2`
times `|b - a|^8`, a ring identity. For a transversal meeting the side lines at parameters `r, s, t`,
the collinearity determinant equals `Δ (r s t + (1 - r)(1 - s)(1 - t))` (Menelaus), and `Δ ≠ 0`.
-/

namespace OMA.R46H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cz {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [lm]
  ring

lemma dist_line (a b : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ((AffineMap.lineMap a b x) 0 - (AffineMap.lineMap a b y) 0) ^ 2 +
      ((AffineMap.lineMap a b x) 1 - (AffineMap.lineMap a b y) 1) ^ 2 =
      (x - y) ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp only [lm]
  ring

lemma menelaus (a0 a1 b0 b1 c0 c1 r s t : ℝ)
    (hΔ : (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) ≠ 0)
    (h : ((c0 + s * (a0 - c0)) - (b0 + r * (c0 - b0))) * ((a1 + t * (b1 - a1)) - (b1 + r * (c1 - b1))) -
      ((c1 + s * (a1 - c1)) - (b1 + r * (c1 - b1))) * ((a0 + t * (b0 - a0)) - (b0 + r * (c0 - b0)))
      = 0) :
    r * s * t = -((1 - r) * (1 - s) * (1 - t)) := by
  have k : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
      (r * s * t + (1 - r) * (1 - s) * (1 - t)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp k with k | k
  · exact absurd k hΔ
  · linarith

end OMA.R46H1Proof

open OMA.R46H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R46.H1 := by
  intro S B hB
  refine ⟨?_, ?_⟩
  · intro L hL p₀ p₁ p₂ p₃ h0 h1 h2 h3
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hB L hL
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h0 h1 h2 h3
    obtain ⟨x0, rfl⟩ := h0
    obtain ⟨x1, rfl⟩ := h1
    obtain ⟨x2, rfl⟩ := h2
    obtain ⟨x3, rfl⟩ := h3
    simp only [dist_line]
    generalize (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = D
    ring
  · intro A B₀ C hΔ L₁ hL₁ L₂ hL₂ r₁ s₁ t₁ r₂ s₂ t₂ hD1 hE1 hF1 hD2 hE2 hF2
    have m1 := cz (hB _ hL₁) hD1 hE1 hF1
    have m2 := cz (hB _ hL₂) hD2 hE2 hF2
    simp only [lm] at m1 m2
    have e1 := menelaus _ _ _ _ _ _ r₁ s₁ t₁ hΔ m1
    have e2 := menelaus _ _ _ _ _ _ r₂ s₂ t₂ hΔ m2
    linear_combination (r₂ * s₂ * t₂) * e1 - ((1 - r₁) * (1 - s₁) * (1 - t₁)) * e2
