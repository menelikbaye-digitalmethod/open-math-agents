import Mathlib

/-!
# Hilbert series of the weight 0 sub-algebra of the algebra of functions on GL(N)

Source: https://mathoverflow.net/questions/231681
Credit: @marcusbuffett

For the polynomial algebra in the question, the coefficient of degree `d`
is the number of `N`-by-`N` matrices with entries in `{0, …, d}`,
total sum `d`, and equal outgoing and incoming sums at each index.
In particular this finite formula works for every `N > 3`.
-/

open scoped BigOperators

namespace OMA.S_mo_231681

def BalancedDegree (n d : ℕ) (a : Fin n × Fin n → ℕ) : Prop :=
  (∑ i, a i) = d ∧ ∀ i, (∑ j, a (i, j)) = ∑ j, a (j, i)

noncomputable def WeightZeroComponent (k : Type*) [Field k] (n d : ℕ) :
    Submodule k (MvPolynomial (Fin n × Fin n) k) :=
  MvPolynomial.restrictSupport k
    {a | BalancedDegree n d (fun i => a i)}

theorem main : ∀ (k : Type*) [Field k] (n d : ℕ),
    Module.finrank k (WeightZeroComponent k n d) =
      Nat.card {a : Fin n × Fin n → Fin (d + 1) //
        BalancedDegree n d (fun i => (a i).val)} := by
  sorry

end OMA.S_mo_231681
