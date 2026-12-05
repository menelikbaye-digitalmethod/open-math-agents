import Mathlib

/-!
# Multiplicativity of weighted absolute eigenvalues in a matrix semigroup

Source: https://mathoverflow.net/questions/244854
Credit: @davidNbreslauer

Ian Morris orders the complex eigenvalues of each real matrix by decreasing
modulus, counting algebraic multiplicity. The two indices used below are
zero-based. The dimension is at least two, so both entries exist.
-/

namespace OMA.S_mo_244854

noncomputable def eigenvalueModulus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : ℕ) : ℝ :=
  let roots := (A.map Complex.ofReal).charpoly.roots
  ((roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)).getD i 0

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (S : Subsemigroup (Matrix (Fin d) (Fin d) ℝ)),
    (∀ A ∈ S, A.det ≠ 0) → ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
    (∀ A ∈ S, ∀ B ∈ S,
      eigenvalueModulus (A * B) 0 * eigenvalueModulus (A * B) 1 ^ t =
        (eigenvalueModulus A 0 * eigenvalueModulus A 1 ^ t) *
        (eigenvalueModulus B 0 * eigenvalueModulus B 1 ^ t)) →
    ∀ A ∈ S, ∀ B ∈ S, ∀ i < 2,
      eigenvalueModulus (A * B) i = eigenvalueModulus A i * eigenvalueModulus B i := by
  sorry

end OMA.S_mo_244854
