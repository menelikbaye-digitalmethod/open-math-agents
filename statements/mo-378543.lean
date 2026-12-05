import Mathlib

/-!
# Waring's problem with pairwise coprime summands

Source: https://mathoverflow.net/questions/378543
Credit: @datdzrgb
-/

namespace OMA.S_mo_378543

def representable (n N : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 2 ^ n ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i) ∧ Pairwise (fun i j => (a i).Coprime (a j)) ∧
      (∑ i, a i ^ n) = N

theorem main :
    {n : ℕ | 0 < n ∧ {N : ℕ | 0 < N ∧ ¬ representable n N}.Infinite}.Infinite := by
  sorry

end OMA.S_mo_378543
