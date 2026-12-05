import Mathlib

namespace OMA.S_mo_130208

/-- Binary words with an initial segment of ones. -/
def prefixWord (N : ℕ) (i : Fin (N + 1)) (k : Fin N) : ZMod 2 :=
  if k.val < i.val then 1 else 0

/-- Relative Hamming distance preservation on the prefix words, with any
positive global rescaling of target distances. -/
def PreservesChain (N n : ℕ) (ε : ℝ)
    (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ) : Prop :=
  0 < c ∧ ∀ i j : Fin (N + 1),
    (1 - ε) * (hammingDist (prefixWord N i) (prefixWord N j) : ℝ) ≤
      c * (hammingDist (f (prefixWord N i)) (f (prefixWord N j)) : ℝ) ∧
    c * (hammingDist (f (prefixWord N i)) (f (prefixWord N j)) : ℝ) ≤
      (1 + ε) * (hammingDist (prefixWord N i) (prefixWord N j) : ℝ)

/-- The prefix words force a linear lower bound on the target Hamming
dimension. At fixed distortion one half, this rules out any logarithmic
dimension bound, even for arbitrary maps and positive rescaling. -/
theorem main :
    (∀ (N n : ℕ), 0 < N → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 →
      ∀ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
        PreservesChain N n ε f c → (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ)) ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, (n : ℝ) ≤ C * Real.log ((N : ℝ) + 1) →
        ¬ ∃ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
          PreservesChain N n (1 / 2) f c) := by
  sorry

end OMA.S_mo_130208
