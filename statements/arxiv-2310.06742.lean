import Mathlib

/-!
# Optimal one-stage decoding distortion

Liam Cregg, Fady Alajaji, and Serdar Yuksel, *Sliding Window Codes: Near-Optimality
and Q-Learning for Zero-Delay Coding*, Lemma 2.9, equation (II.16).
https://arxiv.org/abs/2310.06742

At a fixed stage, the predictor and the channel preceded by the chosen
quantizer give the joint probabilities of source symbols and received symbols.
The least expected distortion is the sum over received symbols of the minimum
joint-weighted distortion for each symbol.
-/

namespace OMA.S_arxiv_2310_06742

open scoped BigOperators

theorem main : ∀ {X M Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (π : X → ℝ) (Q : X → M) (W : M → Y → ℝ) (d : X → A → ℝ)
    (_hπ : ∀ x, 0 ≤ π x) (_hπsum : ∑ x, π x = 1)
    (_hW : ∀ m y, 0 ≤ W m y) (_hWsum : ∀ m, ∑ y, W m y = 1)
    (_hd : ∀ x a, 0 ≤ d x a),
    IsLeast (Set.range (fun g : Y → A => ∑ y, ∑ x, d x (g y) * W (Q x) y * π x))
      (∑ y, Finset.univ.inf' Finset.univ_nonempty
        (fun a => ∑ x, d x a * W (Q x) y * π x)) := by
  sorry

end OMA.S_arxiv_2310_06742
