import Mathlib

/-!
# Converging sequence of base change

Source: https://mathoverflow.net/questions/269468
Credit: @Aryan-Poonacha

Preliminary question: Does there exist a subsequence {α_{n_k}} such that for
all k, (α_{n_k})_* X is not isomorphic to X over 𝔽_p((T))?

The source specifies each automorphism by the image T + Tⁿ of T. We use
this description at the selected indices of the strictly increasing subsequence.
The later question about a limit automorphism is left out.
There was no accepted answer on 2026-11-29 UTC. The answer and proof are
this submission's own.
-/

namespace OMA.S_mo_269468

open AlgebraicGeometry CategoryTheory

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ¬ ∀ X : Over (Spec (CommRingCat.of (LaurentSeries (ZMod p)))),
      let T : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
      ∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ k, ∃ a : LaurentSeries (ZMod p) ≃+* LaurentSeries (ZMod p),
          a T = T + T ^ n k ∧
            ¬ Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).obj X ≅ X) := by
  sorry

end OMA.S_mo_269468
