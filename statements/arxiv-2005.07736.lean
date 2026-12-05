import Mathlib

/-!
# Powers of the monodromy matrices are trivial modulo p

Source: https://arxiv.org/abs/2005.07736, Lemma 5.1 (Homology supported in Lagrangian
submanifolds in mirror quintic threefolds)

The paper gives two explicit integer 4x4 monodromy matrices `M₀` and `M₁` (quintic case).
Lemma 5.1 says: reduced mod p, `M₀ ^ p` is the identity for every prime `p ≠ 2, 3`;
`M₀ ^ 4` is the identity mod 2; `M₀ ^ 9` is the identity mod 3; and `M₁ ^ p` is the identity mod
`p` for every prime `p`. Congruences are stated by mapping entries to `ZMod`.
-/

namespace OMA.S_arxiv_2005_07736

/-- The monodromy matrix `M₀` of the paper. -/
def M0 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 0, 1, 0, 0; 5, 5, 1, 0; 0, -5, -1, 1]

/-- The monodromy matrix `M₁` of the paper. -/
def M1 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]

theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (M0 ^ p).map (Int.cast : ℤ → ZMod p) = 1) ∧
    (M0 ^ 4).map (Int.cast : ℤ → ZMod 2) = 1 ∧
    (M0 ^ 9).map (Int.cast : ℤ → ZMod 3) = 1 ∧
    (∀ p : ℕ, p.Prime → (M1 ^ p).map (Int.cast : ℤ → ZMod p) = 1) := by
  sorry

end OMA.S_arxiv_2005_07736
