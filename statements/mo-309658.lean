import Mathlib

/-!
# Is there a transitive Lie group action on the space of matrices with rank bigger than k?

Source: https://mathoverflow.net/questions/309658
Credit: @bry789123-star

The post notes that `GL × GL` acts on the space `H_{>k}` of real `d × d` matrices of rank
bigger than `k` by `(A, B) · C = A C B⁻¹`, and that the orbits correspond to the different
ranks: two matrices of `H_{>k}` lie in the same orbit if and only if they have the same rank.
That is what is stated here. The post's actual question (whether `H_{>k}` admits a transitive
action of some finite-dimensional Lie group) is not what is stated.
-/

namespace OMA.S_mo_309658

theorem main : ∀ (d k : ℕ) (C C' : Matrix (Fin d) (Fin d) ℝ), k < C.rank → k < C'.rank →
    ((∃ A B : Matrix.GeneralLinearGroup (Fin d) ℝ,
        C' = (A : Matrix (Fin d) (Fin d) ℝ) * C * ((B⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ)) ↔
      C.rank = C'.rank) := by
  sorry

end OMA.S_mo_309658
