import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Why the hyperoctahedral group is a "reductive" group?

Source: https://mathoverflow.net/questions/299939
Credit: @yhay81

The question observes that the hyperoctahedral group (the Weyl group of `Sp_{2n}` and of
`SO_{2n+1}`) is the group of `n × n` signed permutation matrices, and says that, viewing `O_n`
as a reductive group scheme over `ℤ`, `O_n(ℤ)` is also the group of signed permutation
matrices. It asks for a conceptual explanation of this coincidence.

The fact about `O_n(ℤ)` is stated here: an integer `n × n` matrix `A` satisfies `A Aᵀ = 1`
exactly when it is a signed permutation matrix, i.e. there are a permutation `σ` of
`{0, ..., n-1}` and signs `ε i ∈ {1, -1}` with `A i j = ε i` for `j = σ i` and `A i j = 0`
otherwise.

Not stated here: the conceptual explanation asked for, the description of the hyperoctahedral
group as a Weyl group, and the related remarks in the comments (Weyl groups of type `E_n`,
`𝔽_1`-points).
-/

namespace OMA.S_mo_299939

/-- `O_n(ℤ)` is the group of signed permutation matrices. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A * A.transpose = 1 ↔
        ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ i j, A i j = if j = σ i then ε i else 0 := by
  sorry

end OMA.S_mo_299939
