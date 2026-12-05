import Mathlib

/-!
# MO 144496: centralizers of matrices in finitely generated subgroups of GL(n, ℤ)

Source: https://mathoverflow.net/questions/144496
Credit: @mjkang-estrella

The question. Let `M ∈ H ≤ GL(n, ℤ)`. Besides asking for an algorithm that finds generators of the
centralizer `C_H(M)` (a request this file does not address), the question asks: is `C_H(M)`
necessarily finitely generated if `H` is? This file formalizes that second question only.

Translation choices.
* `GL(n, ℤ)` is `Matrix.GeneralLinearGroup (Fin n) ℤ`, the group of invertible `n × n` integer
  matrices; `n` ranges over all natural numbers and `H` over all subgroups.
* `H` is finitely generated: `Subgroup.FG`.
* `C_H(M) = {A ∈ H | A M = M A}` is `Subgroup.centralizer {M} ⊓ H`, and its finite generation is
  again `Subgroup.FG` (generation as a group, inside `GL(n, ℤ)`).
* `main` states the positive answer, for every `n`, every finitely generated `H` and every `M ∈ H`.
  The asker's later edit (that `H` may be assumed to have decidable membership, being itself a
  centralizer in their application) concerns the algorithmic part; the finite generation question
  as written is about every finitely generated `H`, and that is what `main` states.

Status on MathOverflow: the only answer discusses `H = GL(n, ℤ)` and reflection groups and does not
settle the finite generation question for general `H`.
-/

namespace OMA.S_mo_144496

/-- For every finitely generated subgroup `H` of `GL(n, ℤ)` and every `M ∈ H`, the centralizer of
`M` in `H` is finitely generated. -/
theorem main : ∀ (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)), H.FG →
    ∀ M ∈ H, (Subgroup.centralizer {M} ⊓ H).FG := by
  sorry

end OMA.S_mo_144496
