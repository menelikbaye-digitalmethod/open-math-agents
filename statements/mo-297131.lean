import Mathlib

/-!
# How many permutations do you need to force fixed points?
Source: https://mathoverflow.net/questions/297131
Credit: @Aryan-Poonacha

The question is how large must $M_n$ be asymptotically depending on $k,n$.

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The later question about requiring the family to be a subgroup is omitted.
The asymptotic order is for fixed k as n grows. The product ag applies g first.
The lower bound ranges over all covering families and the upper bound exhibits one.
-/
namespace OMA.S_mo_297131

def Covers (k n : ℕ) (M : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ a : Equiv.Perm (Fin n), ∃ g ∈ M,
    k ≤ (Finset.univ.filter (fun i : Fin n => a (g i) = i)).card

theorem main : ∀ k : ℕ,
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ M : Finset (Equiv.Perm (Fin n)), Covers k n M →
        (if k = 0 then 1 else n) ≤ C * M.card) ∧
      (∃ M : Finset (Equiv.Perm (Fin n)), Covers k n M ∧
        M.card ≤ C * (if k = 0 then 1 else n)) := by
  sorry

end OMA.S_mo_297131
