import Mathlib

/-!
# Quantum-capacity threshold of the qubit depolarizing channel

Source: https://doi.org/10.5281/zenodo.23484691
Channel and capacity conventions: https://arxiv.org/abs/2608.15870
Credit: @neoKMS0

Determine the supremum of the parameters with positive unassisted quantum
capacity. The probability `p` is per Pauli error, so the total error probability
is `3 * p` and the coefficient of the identity error is `1 - 3 * p`.
The source reports bounds `32483 / 500000 ≤ pStar ≤ 1 / 12` and gives no exact
candidate. An answer to `main` must supply the value of `pStar` explicitly.
-/

namespace OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold

open Filter
open scoped BigOperators ComplexOrder Matrix Topology

abbrev QubitBasis (n : ℕ) := Fin n → Fin 2
abbrev ErrorString (n : ℕ) := Fin n → Fin 4

/-- The identity and the three Pauli matrices, in the order `I, X, Y, Z`. -/
noncomputable def pauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- Probability of a single Pauli error. -/
noncomputable def errorWeight (p : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then 1 - 3 * p else p

/-- Kraus operator for a particular tensor product of Pauli errors. -/
noncomputable def kraus (p : ℝ) {n : ℕ} (e : ErrorString n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  fun x y => ∏ i : Fin n, (Real.sqrt (errorWeight p (e i)) : ℂ) * pauli (e i) (x i) (y i)

/-- Output of `n` independent uses of the depolarizing channel. -/
noncomputable def channelOutput (p : ℝ) {n : ℕ}
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ∑ e : ErrorString n, kraus p e * ρ * (kraus p e).conjTranspose

/-- Environment output of the same Kraus dilation. -/
noncomputable def environmentOutput (p : ℝ) {n : ℕ}
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Matrix (ErrorString n) (ErrorString n) ℂ :=
  fun e f => (kraus p e * ρ * (kraus p f).conjTranspose).trace

/-- Von Neumann entropy in bits, summing eigenvalues with multiplicity.
Both outputs used below are Hermitian for density operators and valid `p`. -/
noncomputable def entropy {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ := by
  classical
  exact if h : A.IsHermitian then (∑ i : ι, Real.negMulLog (h.eigenvalues i)) / Real.log 2 else 0

/-- Coherent information, computed using the output and complementary output. -/
noncomputable def coherentInformation (p : ℝ) {n : ℕ}
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  entropy (channelOutput p ρ) - entropy (environmentOutput p ρ)

/-- The optimized coherent information per channel use at block length `n`.
The supremum is a maximum by compactness and continuity on density operators. -/
noncomputable def capacityRate (p : ℝ) (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ v = coherentInformation p ρ} / n

/-- Parameters in the CPTP range for which the regularized coherent information is positive. -/
def positiveCapacityNoise : Set ℝ :=
  {p | p ∈ Set.Icc 0 (1 / 3) ∧ ∃ Q : ℝ, 0 < Q ∧ Tendsto (capacityRate p) atTop (𝓝 Q)}

/-- The exact per-Pauli noise threshold for strictly positive quantum capacity. -/
theorem main : ∃ pStar : ℝ, IsLUB positiveCapacityNoise pStar := by
  sorry

end OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold
