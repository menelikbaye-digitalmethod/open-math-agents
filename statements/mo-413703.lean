import Mathlib

/-!
# A generalization of the difference of squares identity

Source: https://mathoverflow.net/questions/413703
Credit: @zarnab222-dev

The source studies Q(x_1, ..., x_n) = product over (kappa_1, ..., kappa_(n-1)) in {-1,1}^(n-1) of
(x_n + sum_i kappa_i x_i) and asserts, for n >= 3, that Q is an even function of x_1, ..., x_n (the
monomials with an odd exponent have coefficient 0) and that Q is a symmetric polynomial.
This states both assertions for the cases n = 3 and n = 4: Q is invariant under every permutation of its
variables and under changing the sign of any one variable, for real arguments.
Conventions: the variables are x : Fin n -> R with x_n the last one (Fin.last); a sign vector kappa is a
map to Bool, true standing for +1 and false for -1.
-/

namespace OMA.S_mo_413703

/-- Q(x_1, ..., x_(m+1)) with x_(m+1) = x (Fin.last m) and kappa ranging over {-1,1}^m. -/
def Q {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ :=
  ∏ κ : Fin m → Bool, (x (Fin.last m) + ∑ i : Fin m, (if κ i then (1 : ℝ) else -1) * x i.castSucc)

theorem main :
    (∀ x : Fin 3 → ℝ, (∀ σ : Equiv.Perm (Fin 3), Q (x ∘ σ) = Q x) ∧
      ∀ i : Fin 3, Q (Function.update x i (-x i)) = Q x) ∧
    (∀ x : Fin 4 → ℝ, (∀ σ : Equiv.Perm (Fin 4), Q (x ∘ σ) = Q x) ∧
      ∀ i : Fin 4, Q (Function.update x i (-x i)) = Q x) := by
  sorry

end OMA.S_mo_413703
