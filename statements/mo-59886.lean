import Mathlib

/-!
# Talagrand's concentration inequality under limited independence

Source: https://mathoverflow.net/questions/59886
-- Credit: @max-otc

The question asks whether Talagrand's concentration inequality survives when the uniform
measure on the hypercube is replaced by a `k`-wise independent distribution. The claim
tested is that `k`-wise independence suffices: for every `1`-Lipschitz convex
`F : ℝⁿ → ℝ` and `X` drawn from a `k`-wise independent distribution on `{0,1}ⁿ`,
`Pr[|F(X) - M(F)| > t] ≤ 2 e^{-t²}`, where `M(F)` is a median of `F(X)`.

Conventions:
* the hypercube is `{0,1}ⁿ`, modelled as `Fin n → Bool` and embedded in
  `EuclideanSpace ℝ (Fin n)` (Euclidean norm, so Lipschitz is for the `ℓ²` metric);
* a distribution is a weight function `w` with `w ≥ 0` and total mass `1`;
* `k`-wise independence: for every index set `S` with `|S| ≤ k` and every pattern `b`,
  `Pr[X_i = b_i ∀ i ∈ S] = ∏_{i ∈ S} Pr[X_i = b_i]`;
* `k ≥ 2`, following the comment that `k`-wise independence implicitly assumes `k > 1`;
* `M` is any median: `Pr[F(X) ≤ M] ≥ 1/2` and `Pr[F(X) ≥ M] ≥ 1/2`.
-/

namespace OMA.S_mo_59886

/-- Embed a point of `{0,1}ⁿ` (as `Fin n → Bool`) into Euclidean space. -/
noncomputable def pt {n : ℕ} (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else 0)

open Classical in
theorem main : ∀ (n k : ℕ), 2 ≤ k →
    ∀ (w : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
      (∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ k →
        ∑ x, (if ∀ i ∈ S, x i = b i then w x else 0) =
          ∏ i ∈ S, ∑ x, (if x i = b i then w x else 0)) →
      ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ),
        ConvexOn ℝ Set.univ F → LipschitzWith 1 F →
        ∀ (M : ℝ),
          (1 / 2 : ℝ) ≤ ∑ x, (if F (pt x) ≤ M then w x else 0) →
          (1 / 2 : ℝ) ≤ ∑ x, (if M ≤ F (pt x) then w x else 0) →
          ∀ t : ℝ, 0 ≤ t →
            ∑ x, (if t < |F (pt x) - M| then w x else 0) ≤ 2 * Real.exp (-(t ^ 2)) := by
  sorry

end OMA.S_mo_59886
