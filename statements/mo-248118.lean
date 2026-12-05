import Mathlib

/-!
# Smoothing bounded independence by padding and shuffling

Source: https://mathoverflow.net/questions/248118
Credit: @jacklarmer

The question asks whether some parameters make the shuffled distribution close to uniform.
Its final paragraph proposes the regime of an (n−1)-wise uniform block, polynomially many
total coordinates, an alphabet of exponential size, and negligible total variation distance.
We express this regime by the existence of a fixed polynomial padding exponent. The distance
must eventually beat every inverse power of n for every fixed exponential alphabet bound.
-/

namespace OMA.S_mo_248118

open scoped BigOperators

/-- The first block has likelihood ratio `L` relative to the uniform law on words.
Summing its density along one coordinate yields the alphabet size exactly when the
remaining coordinates have their uniform product law. -/
def uniformDeletions {n a : ℕ} (L : (Fin n → Fin a) → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → Fin a),
    ∑ y : Fin a, L (Function.update x i y) = Fintype.card (Fin a)

/-- Place the ordered block in uniformly chosen distinct positions among `m` coordinates.
The others are independent uniforms. Relative to the uniform law, the resulting density
at `x` is the average of `L (x ∘ e)` over the placements `e`. -/
noncomputable def shuffledTV {n a : ℕ} (L : (Fin n → Fin a) → ℝ) (m : ℕ) : ℝ :=
  (𝔼 x : Fin m → Fin a, |(𝔼 e : Fin n ↪ Fin m, L (x ∘ e)) - 1|) / 2

theorem main : ∃ d : ℕ, 2 ≤ d ∧ ∀ C r : ℕ, ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ a : ℕ, 1 ≤ a → a ≤ C ^ n →
    ∀ L : (Fin n → Fin a) → ℝ, (∀ x, 0 ≤ L x) → uniformDeletions L →
    shuffledTV L (n ^ d) ≤ 1 / (n : ℝ) ^ r := by
  sorry

end OMA.S_mo_248118
