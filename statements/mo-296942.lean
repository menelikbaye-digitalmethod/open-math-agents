import Mathlib
/-! # Completion of coalgebras
https://mathoverflow.net/questions/296942

Necessary one-object restriction of a functorial topological completion: in the divided-power basis of the symmetric coalgebra on one degree-zero rational generator, every coalgebra endomorphism must extend continuously to the word-length product. Columns are images of basis vectors; the antidiagonal identity expresses preservation of the coproduct. This object is also the coCom bar coalgebra of an abelian shifted Lie algebra. -/
namespace OMA.S_mo_296942
abbrev Seq := ℕ → ℚ
def basis (n : ℕ) : Seq := fun i => if i = n then 1 else 0
structure Endo (a : ℕ → ℕ → ℚ) : Prop where
  finiteCol : ∀ n, (Function.support (fun i => a i n)).Finite
  counit : ∀ n, a 0 n = if n = 0 then 1 else 0
  coaug : ∀ i, a i 0 = if i = 0 then 1 else 0
  comul : ∀ i j n, a (i+j) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * a j p.2
/-- Continuity at zero in the word-length filtration, and agreement on the dense direct sum. -/
theorem main : ∀ a, Endo a → ∃ F : Seq →ₗ[ℚ] Seq, (∀ i n, F (basis n) i = a i n) ∧ ∀ k, ∃ N, ∀ x : Seq, (∀ i < N, x i = 0) → ∀ i < k, F x i = 0 := by sorry
end OMA.S_mo_296942
