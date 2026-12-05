import Mathlib
/-! # From rational to integral generators of Néron–Severi group
https://mathoverflow.net/questions/458246

Use the Riemann-form description on a period lattice: NS consists of integral
alternating matrices invariant under the real complex structure J. Flatten
matrices as integer vectors. The last criterion uses Smith coordinates for
the column lattice of the proposed classes (zero diagonal entries allowed).
-/
namespace OMA.S_mo_458246
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def IsNS {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (E : Mat n) : Prop :=
  E.transpose = -E ∧ J.transpose * E.map (Int.cast : ℤ → ℝ) * J = E.map (Int.cast : ℤ → ℝ)
/-- Rational spanning is expressed by clearing a common denominator. In Smith
coordinates integral generation amounts to every nonzero diagonal being a unit. -/
theorem main : ∀ {n m : ℕ} (J : Matrix (Fin n) (Fin n) ℝ), J * J = -1 →
  ∀ (v : Fin m → Mat n), (∀ i, IsNS J (v i)) →
  let L := Submodule.span ℤ (Set.range v)
  (∀ E, IsNS J E → ∃ k : ℤ, k ≠ 0 ∧ k • E ∈ L) →
  ( (∀ E, IsNS J E ↔ E ∈ L) ↔
    ∀ (E : Mat n) (k : ℤ), k ≠ 0 → k • E ∈ L → E ∈ L ) ∧
  (∀ (B : Mat n ≃ₗ[ℤ] (Fin (n*n) → ℤ)) (d : Fin (n*n) → ℤ),
    (∀ E, E ∈ L ↔ ∀ i, d i ∣ B E i) →
    ((∀ E, IsNS J E ↔ E ∈ L) ↔ ∀ i, d i ≠ 0 → IsUnit (d i))) := by sorry
end OMA.S_mo_458246
