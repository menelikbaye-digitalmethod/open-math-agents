import Mathlib

/-!
# Coloring triangle-free graphs with ordered blocks

Source: https://mathoverflow.net/questions/254963.
Each vertex in block i has at most d / 2^(j-i) neighbors in block j
for j at least i. The question asks whether the chromatic number admits
a uniform O(d / log d) bound for this class.
-/

namespace OMA.S_mo_254963

def DecayingDegrees {n k : ℕ} (G : SimpleGraph (Fin n)) (block : Fin n → Fin k)
    (d : ℝ) : Prop :=
  ∀ (v : Fin n) (j : Fin k), block v ≤ j →
    ({w : Fin n | G.Adj v w ∧ block w = j}.ncard : ℝ) ≤
      d / (2 : ℝ) ^ (j.val - (block v).val)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 2 ≤ d₀ ∧
      ∀ (d : ℝ), d₀ ≤ d → ∀ (n k : ℕ) (G : SimpleGraph (Fin n))
        (block : Fin n → Fin k), G.CliqueFree 3 → DecayingDegrees G block d →
        ∃ m : ℕ, G.Colorable m ∧ (m : ℝ) ≤ C * d / Real.log d := by
  sorry

end OMA.S_mo_254963
