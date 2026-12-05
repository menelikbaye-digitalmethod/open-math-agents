import Mathlib

/-!
# When is G->G/H a trivial bundle

Source: https://mathoverflow.net/questions/314038
Credit: @yhay81

For connected Lie groups `H ⊆ G` the question asks for a non-tautological characterization of
when the principal `H`-bundle `G → G/H` is trivial. It notes that a complementary subgroup of
`H` makes the bundle trivial, and says that the converse guess is false, with this example:
`G` is the group of real upper unitriangular `3 × 3` matrices and `H` is its subgroup of
matrices whose only nonzero off-diagonal entry is the top right corner. The quotient is `ℝ²`,
one can write down a section explicitly, but there is no complementary subgroup.

Stated here: that example, inside `SL(3, ℝ)`.
* The bundle is trivial: there is a continuous map `s : ℝ × ℝ → G` such that every `g ∈ G` is
  `s p * h` with `h ∈ H` for exactly one `p` (an explicit global section of `G → G/H`, written
  in the coordinates `G/H ≅ ℝ²`).
* `H` has no complement: there is no subgroup `K` of `G` with `K ∩ H = {1}` and `G = K H`.
  This is stated for every abstract subgroup `K`, not only for closed connected ones.

Not stated here: the request for a general characterization, and the question about compact
`G`.
-/

namespace OMA.S_mo_314038

/-- The upper unitriangular matrices (the Heisenberg group `G`). -/
def InG (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Prop :=
  A 0 0 = 1 ∧ A 1 1 = 1 ∧ A 2 2 = 1 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0

/-- The subgroup `H` of `G`: only the top right entry may be nonzero off the diagonal. -/
def InH (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Prop :=
  InG A ∧ A 0 1 = 0 ∧ A 1 2 = 0

/-- `G → G/H` has a continuous global section, but `H` has no complementary subgroup in `G`. -/
theorem main :
    (∃ s : ℝ × ℝ → Matrix.SpecialLinearGroup (Fin 3) ℝ,
        Continuous (fun p => (s p : Matrix (Fin 3) (Fin 3) ℝ)) ∧ (∀ p, InG (s p)) ∧
        ∀ g, InG g → ∃! p : ℝ × ℝ, ∃ h, InH h ∧ g = s p * h) ∧
      ¬ ∃ K : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℝ),
        (∀ k ∈ K, InG k) ∧ (∀ k ∈ K, InH k → k = 1) ∧
          ∀ g, InG g → ∃ k ∈ K, ∃ h, InH h ∧ g = k * h := by
  sorry

end OMA.S_mo_314038
