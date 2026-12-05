import Mathlib

/-!
# MathOverflow 299077: Orthogonality of Clifford algebra's Fueter polynomial in Gaussian measure

Source: https://mathoverflow.net/questions/299077
Credit: @YevhenDiachenko0

The post quotes the claim (from the paper Two integral operators in Clifford analysis) that the
Fueter polynomials are orthogonal:
  ⟨V_α, V_α'⟩ = ∫_{ℝ^{n+1}} (conj(V_α) V_α')_0 e^{-n|x|²} dx = 0   for α ≠ α',
where V_α is the CK-extension of x^α/α! (multi-index notation), and doubts it.

Conventions (standard in Clifford analysis):
* Clifford algebra ℝ_{0,n}: Mathlib's `CliffordAlgebra` of the form v ↦ -(v₁² + ⋯ + vₙ²), so the
  generators e_i satisfy e_i² = -1 and e_i e_j = -e_j e_i for i ≠ j. Indices are 0-based in Lean:
  `e i` for `i : Fin n` is e_{i+1}.
* Points of ℝ^{n+1} are `x : Fin (n+1) → ℝ` with x_0 = `x 0` and x_{i+1} = `x i.succ`;
  |x|² = Σ x_k² (all n+1 coordinates). The measure is Lebesgue measure.
* conj is Clifford conjugation (reversion composed with the grade involution), so conj(e_i) = -e_i
  and conj(ab) = conj(b) conj(a). The scalar part (·)_0 is the degree-0 component under Mathlib's
  canonical linear isomorphism `CliffordAlgebra.equivExterior` with the exterior algebra.
* Fueter variables z_i = x_i - x_0 e_i. The CK-extension of x^α/α! is the Fueter polynomial
  V_α = (1/|α|!) Σ z_{l_1} ⋯ z_{l_k}, the sum over the distinct rearrangements (l_1, …, l_k) of
  the word with α_1 letters 1, α_2 letters 2, …, k = |α| (ordered product). It is left monogenic
  for ∂_{x_0} + Σ e_i ∂_{x_i} and equals x^α/α! on x_0 = 0, so it is the CK-extension.
-/

open MeasureTheory

namespace OMA.S_mo_299077

/-- The quadratic form `v ↦ -(v₁² + ⋯ + vₙ²)` on `ℝⁿ`; its Clifford algebra is `ℝ_{0,n}`. -/
noncomputable def Q (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝ))

/-- The real Clifford algebra `ℝ_{0,n}`. -/
abbrev Cl (n : ℕ) := CliffordAlgebra (Q n)

/-- The generator `e_{i+1}` (0-based index `i`). -/
noncomputable def e {n : ℕ} (i : Fin n) : Cl n := CliffordAlgebra.ι (Q n) (Pi.single i 1)

/-- Clifford conjugation: reversion composed with the grade involution. -/
noncomputable def conj {n : ℕ} (a : Cl n) : Cl n :=
  CliffordAlgebra.reverse (CliffordAlgebra.involute a)

/-- The scalar part `(a)_0`: the degree-0 component of `a` under the canonical linear
isomorphism of the Clifford algebra with the exterior algebra. -/
noncomputable def scalarPart {n : ℕ} (a : Cl n) : ℝ :=
  ExteriorAlgebra.algebraMapInv (CliffordAlgebra.equivExterior (Q n) a)

/-- The Fueter variable `z_{i+1} = x_{i+1} - x_0 e_{i+1}` at `x = (x_0, x_1, …, x_n)`. -/
noncomputable def z {n : ℕ} (i : Fin n) (x : Fin (n + 1) → ℝ) : Cl n :=
  algebraMap ℝ (Cl n) (x i.succ) - x 0 • e i

/-- The word with `α i` copies of the letter `i`, in increasing order. -/
def letters {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (α i) i)

/-- The Fueter polynomial `V_α` (the CK-extension of `x^α / α!`): `1/|α|!` times the sum, over
the distinct rearrangements `p` of the word `letters α`, of the ordered products of the
`z_{p_j}`. -/
noncomputable def V {n : ℕ} (α : Fin n → ℕ) (x : Fin (n + 1) → ℝ) : Cl n :=
  ((1 : ℝ) / ((letters α).length.factorial : ℝ)) •
    ((letters α).permutations.dedup.map (fun p => (p.map (fun i => z i x)).prod)).sum

/-- The quoted orthogonality claim: `⟨V_α, V_β⟩ = 0` for all `n` and all multi-indices
`α ≠ β` in `ℕⁿ`. -/
theorem main : ∀ n : ℕ, ∀ α β : Fin n → ℕ, α ≠ β →
    ∫ x : Fin (n + 1) → ℝ, scalarPart (conj (V α x) * V β x) *
      Real.exp (-(n : ℝ) * ∑ i, x i ^ 2) = 0 := by
  sorry

end OMA.S_mo_299077
